"""Independent integer check of D >= max(Q, 0)^3 on [-1, 1]^6.

Run from the repository root with just crosscheck.
NumPy organizes the coefficient arrays. All arithmetic uses Python integers.
The false claim with alpha = 1.100 must fail at a specific corner before
the actual certificate with alpha = 1.052 can pass.
"""

from itertools import product
from math import gcd

import numpy as np

# Coefficients in order 1, x, i, o, x², xi, xo, i², io, o², scaled by 100000.
T = (10350, 21316, 28356, 428, 1024, -11825, 3360, -16593, 1345, 7690)
R = (11602, 1054, 1276, 12843, -7741, -1304, -557, 1, -46, -10675)
S = (-16902, 12380, 26205, 5231, 10357, 2039, 5231, -7352, 0, 0)
DIM = 6
SCALE = 4 * 100**3
CORNER = (-1, 1, -1, -1, 1, -1)


def quadratic(row: tuple[int, ...], x: int, i: int, o: int) -> int:
    a, b, c, d, e, f, g, h, j, k = row
    return (
        a + x * (b + e * x + f * i + g * o) + i * (c + h * i + j * o) + o * (d + k * o)
    )


def evaluate(point: tuple[int, ...], alpha_milli: int) -> tuple[int, int]:
    """Evaluate SCALE times (D, Q) at an integer point."""
    x, i, o, y, j, q = point
    # Sum the four neighbour directions. Each probability has denominator
    # two and the incoming direction at X has path weight A = 2.
    total = 0
    for wx, u in ((2 * (1 - x), i), (1 + x, o)):
        for wy, v in ((1 - y, j), (1 + y, q)):
            total += wx * wy * (100 + 19 * (u + v) - 56 * u * v)
    d_scaled = (100 - 19 * x) * (100 - 19 * y) * total
    q_scaled = (
        200 * alpha_milli
        + (1 - x) * quadratic(T, x, i, o)
        - (1 + y) * quadratic(T, y, j, q)
        + 2 * (y - o) * quadratic(R, x, i, o)
        + 2 * (x - j) * quadratic(S, y, j, q)
    )
    return d_scaled, (SCALE // 200_000) * q_scaled


def coefficients(alpha_milli: int) -> tuple[np.ndarray, int]:
    """Interpolate tensor Bernstein coefficients, each with denominator w."""
    grid = product((-1, 0, 1, 2), repeat=DIM)
    values = [evaluate(z, alpha_milli) for z in grid]
    t = np.array(values, dtype=object).reshape((4,) * DIM + (2,))
    w = SCALE
    # D and Q are separately cubic or lower. For samples a,b,c,d at
    # -1,0,1,2, the inner controls on [-1,1] are a+2p'(-1)/3 and
    # c-2p'(1)/3. The sample at 2 only serves to interpolate the cubic.
    for axis in range(DIM):
        a, b, c, d = np.moveaxis(t, axis, 0)
        t = np.stack(
            (9 * a, -2 * a + 18 * b - 9 * c + 2 * d, -a + 6 * b + 6 * c - 2 * d, 9 * c),
            axis=axis,
        )
        w *= 9
    common = gcd(w, *t.flat)
    return t // common, w // common


class FalseAtCorner(Exception):
    """The polynomials violate the bound at CORNER."""


def verify(t: np.ndarray, w: int, depth: int = 0) -> tuple[int, int]:
    """Return node count and maximum depth only after checking every leaf."""
    d, q = t[..., 0], t[..., 1]
    # The Bernstein weights are nonnegative and sum to one. Jensen for
    # s -> max(s,0)^3 transfers the coefficient inequalities to the box.
    passed = d * (w * w) >= np.maximum(q, 0) ** 3
    if passed.all():
        return 1, depth
    if depth == 0 and not passed[tuple(0 if v == -1 else 3 for v in CORNER)]:
        raise FalseAtCorner
    if depth >= 32:
        raise RuntimeError("unresolved box at depth 32")

    # Curvature chooses the axis only. Midpoint de Casteljau subdivision
    # covers both halves exactly, with a common denominator of 8w.
    axis = max(range(DIM), key=lambda k: abs(np.diff(t, 2, axis=k)).max())
    a, b, c, d = np.moveaxis(t, axis, 0)
    mid = a + 3 * (b + c) + d
    left = np.stack((8 * a, 4 * (a + b), 2 * (a + 2 * b + c), mid), axis=axis)
    right = np.stack((mid, 2 * (b + 2 * c + d), 4 * (c + d), 8 * d), axis=axis)
    nl, dl = verify(left, 8 * w, depth + 1)
    nr, dr = verify(right, 8 * w, depth + 1)
    return 1 + nl + nr, max(dl, dr)


def main() -> None:
    try:
        verify(*coefficients(1100))
    except FalseAtCorner:
        print(f"Control rejected alpha = 1.100 at {CORNER}", flush=True)
    else:
        raise RuntimeError("the false control passed")
    t, w = coefficients(1052)
    nodes, depth = verify(t, w)
    print(f"Verified alpha = 1.052, denominator {w}, nodes {nodes}, depth {depth}")


if __name__ == "__main__":
    main()
