# A smaller coefficient for graphs without a six-cycle

A simple graph on $n$ vertices with no six-cycle has at most

$$
0.59\,n^{4/3} + 21000n
$$

edges. This improves the leading coefficient 0.598822 of our [Lean-verified bound](../hexagon/). The new step keeps the vertex degrees in the local inequality instead of removing them with Hölder's inequality.

**Status:** this result is not yet formalized in Lean. It relies on the written proof, on facts about orientations proved in the earlier paper, and on an exact computer check of one polynomial inequality.

## Checking the inequality

[check.py](check.py) uses only the Python standard library. It rebuilds the inequality in rational arithmetic, confirms that the boxes in the certificate cover every case, and tests each box with integers. It shares no code with the floating-point search that found the certificate.

## Where this method stops

[wall.py](wall.py) checks a pattern of four vertex classes that satisfies every weighted path count used here, with coefficient 0.58364. No proof that uses the orientation only through this count can go below that number. We do not know whether real graphs have this pattern. The best known construction reaches about 0.533870.

[Proof](degree.pdf) · [TeX](degree.tex)

Run `just degree` for both checks.
