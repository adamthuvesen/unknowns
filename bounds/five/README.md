# Five-element sets without a 3-crown

A 3-crown consists of three pairwise disjoint sets and a fourth meeting all three. Suppose $m$ five-element sets on $n$ points avoid a 3-crown, and any two sets share at most one point. If $s$ points belong to at least ten sets each, then

$$
10m \le 13(n-s).
$$

This lowers the factor 3/2 of our [uniform bound](../uniform/) to 1.3 for sets of size five. [Adak and Verma’s Conjecture 9](https://arxiv.org/html/2607.16854v3#S2) asks for 5/4, which would be sharp. That case remains open. We prove it [under a condition](../quarter/) on points in seven or eight sets.

[Proof](five.pdf) · [TeX](five.tex) · [Lean theorem](Five.lean)

## Where this method stops

The proof moves weight between sets at points of degree seven, eight and nine. It uses one rule about pairs of sets near such a point. The finite check has little room left, so these weights will not reach 5/4. The [counting lemma](Moment.lean) accepts any pair weight that is nonpositive on disjoint pairs, so a stronger local rule can replace the current one.

After [setup](../../README.md#verify), run `just five`.
