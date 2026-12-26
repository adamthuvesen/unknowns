# How many edges force a six-cycle?

A simple graph on $n$ vertices with no six-cycle has at most

$$
0.598822\,n^{4/3} + 4800n
$$

edges. This improves the leading coefficient $0.614314\ldots$ of [Das, Islam, Mohapatra and Sen](https://arxiv.org/abs/2609.10003). The linear term makes the bound loose for small graphs. The [Füredi–Naor–Verstraëte construction](https://mathweb.ucsd.edu/~jverstra/final-hexagons.pdf) reaches about $0.533870$ for infinitely many graph sizes. The exact coefficient remains open.

In a graph without a six-cycle, any two three-edge paths with the same endpoints share an internal vertex. We give extra weight to paths with no partner. The last step is a polynomial inequality in six variables.

[Proof](weighted.pdf) · [TeX](weighted.tex) · [Lean theorem](Hexagon.lean)

## Checking the inequality

[Lean](Sound.lean) proves that the subdivision covers the whole cube. Its kernel checks 8,966,144 integer comparisons across 2,189 boxes. The [Python replay](replay.py) checks the same boxes using only the standard library.

After [setup](../../README.md#verify), run `just hexagon` for Lean, `just check` for the replay, or `just crosscheck` to include two independent subdivisions.
