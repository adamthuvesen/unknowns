# A uniform bound for 3-crowns

Suppose $m$ sets of size $r\ge3$ on $n$ points meet pairwise in at most one point. No set meets three disjoint sets. If $s$ points belong to at least $2r$ sets each, then

$$2m\le3(n-s).$$

Equality occurs [for triples](https://doi.org/10.37236/10775). We prove the bound for $r\ge5$ by counting disjoint pairs twice. Lean also checks the case of triples and uses our [sharper bound for four-element sets](../four/).

[Adak and Verma, Conjecture 9](https://arxiv.org/html/2607.16854v3#S2), ask for $m\le r(n-s)/(r-1)$. Our [asymptotic bound](../crown/) is stronger than the uniform estimate for sufficiently large $r$.

[Proof](uniform.pdf) · [TeX](uniform.tex) · [Lean theorem](AllRanks.lean)

After [setup](../../README.md#verify), run `just uniform`.
