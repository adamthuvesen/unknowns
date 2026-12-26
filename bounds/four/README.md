# Four-element sets without a 3-crown

A 3-crown consists of three pairwise disjoint sets and a fourth meeting all three. Suppose $m$ four-element sets on $n$ points avoid a 3-crown, and any two sets share at most one point. If $s$ points belong to at least eight sets each, then

$$
3m \le 4(n-s).
$$

This proves [Adak and Verma’s Conjecture 9](https://arxiv.org/html/2607.16854v3#S2) for $r=4$. [Zhang and Wang, Theorem 1.2](https://arxiv.org/pdf/2202.08764v2#page=4), give the upper bound $14(n-s)/9$.

Equality has a geometric description. Take disjoint affine planes of order three and extend each line by a point representing its direction. Each plane uses four distinct direction points. Each direction point must be shared by at least three planes. Three planes sharing the same four points give 36 sets on 31 points.

[Proof](four.pdf) · [TeX](four.tex) · [Lean bound](Four.lean) · [Example](Sharp.lean) · [Equality classification](Equality.lean)

After [setup](../../README.md#verify), run `just four`.
