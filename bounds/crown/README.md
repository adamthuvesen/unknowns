# The 3-crown bound for large sets

Suppose $m$ sets of size $r$ on $n$ points meet pairwise in at most one point. No set meets three pairwise disjoint sets. If $s$ points belong to at least $2r$ sets each, then

$$
m \le (1+o(1))(n-s) \qquad (r\to\infty).
$$

The estimate holds uniformly in $n$. [Ramani, Corollary 10.1](https://arxiv.org/html/2608.01568v2#S10), bounds the limiting ratio of sets to points strictly below two for large $r$. The [affine-plane construction of Adak and Verma](https://arxiv.org/html/2607.16854v3#S2) shows that the leading constant one is sharp.

The proof groups sets into families in which most pairs intersect. Counting pairs of points across these families gives the bound. The [explicit threshold](FiniteBound.lean) is too large to give useful estimates for small $r$.

The exact bound $m\le r(n-s)/(r-1)$ remains open in general. We prove it for [four-element](../four/) and [five-element](../quarter/) sets.

[Proof](crown.pdf) · [TeX](crown.tex) · [Lean theorem](Limit.lean)

After [setup](../../README.md#verify), run `just crown`.
