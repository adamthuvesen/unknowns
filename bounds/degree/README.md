# A smaller coefficient for graphs without a six-cycle

A simple graph on $n$ vertices with no six-cycle has at most

$$
0.59\,n^{4/3} + 21000n
$$

edges. This improves the leading coefficient 0.598822 of our [earlier bound](../hexagon/). The new step keeps the vertex degrees in the local inequality instead of removing them with Hölder's inequality. The linear term makes the bound loose for small graphs.

[Proof](degree.pdf) · [TeX](degree.tex) · [Lean theorem](Bound.lean)

## Checking the inequality

The proof rests on one inequality between the two ends of an edge. Its multipliers are given on 60 cells of the imbalance and the degree. For each of the 3,600 pairs of cells, the Lean kernel tests 36 integer matrices of size five. [Lean](Local.lean) proves that these tests imply the inequality on the whole pair, and that the [cells cover](Cover.lean) every case. The [table](Table.lean) came from a floating-point search, which is not trusted. [Controls](Controls.lean) confirm that altered tables and a lower coefficient fail the test.

## Where this method stops

[wall.py](wall.py) checks a pattern of four vertex classes that satisfies every weighted path count used here, with coefficient 0.58364. No proof that uses the orientation only through this count can go below that number. We do not know whether real graphs have this pattern. The best known construction reaches about 0.533870.

After [setup](../../README.md#verify), run `just degree` for both checks.
