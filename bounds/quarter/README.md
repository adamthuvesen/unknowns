# The sharp bound for five-element sets without a 3-crown

A 3-crown consists of three pairwise disjoint sets and a fourth meeting all three. Suppose $m$ five-element sets on $n$ points avoid a 3-crown, and any two sets share at most one point. If $s$ points belong to at least ten sets each, then

$$
4m \le 5(n-s).
$$

This proves [Adak and Verma's Conjecture 9](https://arxiv.org/html/2607.16854v3#S2) for $r=5$. The factor 5/4 cannot be lowered, by the construction in their Theorem 8. Take four disjoint affine planes of order four and extend each line by a point for its direction, using the same five direction points for all planes. This gives 80 sets on 69 points, five of them in 16 sets each, and $4\cdot 80=5(69-5)$.

The degrees seven and eight need a certificate that a computer found: integer tables for a [kernel](Kernel.lean) in three words. The tables come from a rounded numerical solution of a semidefinite program. The proof does not rely on the solver. Lean checks [every admissible pattern](Check.lean) against the integers for [seven](Seven.lean) and [eight](Eight.lean) lines. The [proof of 13/10](../five/) is shorter and needs no such certificate.

[Proof](quarter.pdf) · [TeX](quarter.tex) · [Lean theorem](Quarter.lean) · [Example](Sharp.lean)

After [setup](../../README.md#verify), run `just quarter`. The two tables need about 4 GB of memory.
