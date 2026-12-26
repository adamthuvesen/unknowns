"""Write small Lean proofs for the subdivision tree. Lean checks the tree and every leaf."""

from __future__ import annotations

import sys
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Tree:
    term: str
    leaves: int
    split: tuple[str, Tree, Tree] | None = None


def read_tree(digits: Iterator[str]) -> Tree:
    c = next(digits, "")
    if c == "6":
        return Tree(".stop", 1)
    if not c or c not in "012345":
        raise ValueError("invalid or truncated plan")
    axis = "xioyjq"[int(c)]
    left, right = read_tree(digits), read_tree(digits)
    term = f"(.split .{axis} {left.term} {right.term})"
    return Tree(term, left.leaves + right.leaves, (axis, left, right))


def emit(tree: Tree, box: str, batches: list[list[str]]) -> str:
    # Each kernel reduction retains its intermediate expressions until it finishes.
    if tree.leaves <= 8:
        if len(batches[-1]) >= 24:
            batches.append([])
        name = f"part{len(batches)}_{len(batches[-1])}"
        batches[-1].append(
            f"theorem {name} : Checked {box} := ⟨{tree.term}, by decide +kernel⟩"
        )
        return name
    assert tree.split is not None
    axis, left, right = tree.split
    low = emit(left, f"(child {box} .{axis} false)", batches)
    high = emit(right, f"(child {box} .{axis} true)", batches)
    return f"(fork {box} .{axis} {low} {high})"


def generate(output: Path) -> None:
    digits = iter(Path(__file__).with_name("plan.txt").read_text().strip())
    tree = read_tree(digits)
    if next(digits, None) is not None:
        raise ValueError("trailing data")
    batches: list[list[str]] = [[]]
    proof = emit(tree, "start", batches)
    header = """namespace Hexagon.Grid.Factor
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
"""
    imports = []
    for index, parts in enumerate(batches, 1):
        name = f"Batch{index}"
        imports.append(f"import hexagon.{name}")
        content = ["import hexagon.Factor", header, *parts, "end Hexagon.Grid.Factor"]
        (output / f"{name}.lean").write_text("\n".join(content) + "\n")
    content = [
        *imports,
        header,
        f"theorem verified : Checked start := {proof}",
        "end Hexagon.Grid.Factor",
        "#print axioms Hexagon.Grid.Factor.verified",
    ]
    (output / "Verified.lean").write_text("\n".join(content) + "\n")


if __name__ == "__main__":
    try:
        generate(Path(sys.argv[1]))
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(str(error))
