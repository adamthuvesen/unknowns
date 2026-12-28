# Towards 5/4 for 3-crowns in five-element sets

The bound $4m \le 5(n-s)$ for five-element sets without a 3-crown is open. Here $m$ sets lie on $n$ points, any two sets share at most one point, and $s$ points belong to at least ten sets each. This folder proves the bound under an extra condition. Our best bound without a condition is [13/10](../five/).

Write $d(x)$ for the number of sets that contain $x$. The neighbors of $x$ are the points that share a set with $x$.

**Theorem 1.** The bound $4m \le 5(n-s)$ holds if every point $x$ satisfies both inequalities below. Both sums run over the neighbors $y$ of $x$.

- If $d(x)=7$, then $\sum_y (\min(d(y),9)-5) \le 32$.
- If $d(x)=8$, then $\sum_y (\min(d(y),9)-5) \le 29$.

**Theorem 2.** If no point belongs to exactly seven or exactly eight sets, then $4m \le 5(n-s)$.

We do not know whether the two inequalities always hold.

[Lean theorems](Quarter.lean)

## Proof outline

1. **[Reduction](Reduction.lean).** Points in seven, eight or nine sets pass weight to the other points of their sets. A finite check over the five degrees in a set shows that every set covers what its points ask. This leaves one inequality at each point in seven, eight or nine sets.
2. **[Points in nine sets](Nine.lean).** Such a point has at most 12 neighbors that belong to six or more sets. A set $f$ that avoids $x$ and meets one of the nine sets at $x$ has a disjoint partner through any other rich point there. The absence of a 3-crown then fixes which of the nine sets the partner meets. [Frame](Frame.lean) and [Twelve](Twelve.lean) turn this into the count of 12.

After [setup](../../README.md#verify), run `just quarter`.
