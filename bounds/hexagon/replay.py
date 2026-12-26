"""Cross-check Lean's subdivision plan using the direct integer coefficients."""

from fractions import Fraction
from pathlib import Path
from typing import Iterator

from certificate import SCALE, initial, split


def visit(
    plan: Iterator[str], d: list[int], q: list[int], w: int, depth: int
) -> tuple[int, int]:
    axis = next(plan, "")
    if axis == "6":
        w2 = w * w
        if len(d) != 4096 or any(
            a * w2 < max(0, b) ** 3 for a, b in zip(d, q, strict=True)
        ):
            raise ValueError(f"unverified leaf at depth {depth}")
        return 1, depth
    if not axis or axis not in "012345":
        raise ValueError("invalid or truncated plan")
    stride = 4 ** (5 - int(axis))
    d0, d1 = split(d, stride)
    q0, q1 = split(q, stride)
    ln, ld = visit(plan, d0, q0, w * 8, depth + 1)
    rn, rd = visit(plan, d1, q1, w * 8, depth + 1)
    return ln + rn, max(ld, rd)


if __name__ == "__main__":
    plan = iter(Path(__file__).with_name("plan.txt").read_text().strip())
    leaves, depth = visit(plan, *initial(Fraction(1052, 1000)), SCALE, 0)
    if next(plan, None) is not None:
        raise ValueError("trailing data")
    print(f"{leaves} leaves, {leaves * 4096} coefficient tests, maximum depth {depth}")
