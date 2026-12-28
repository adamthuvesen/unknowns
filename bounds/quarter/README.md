# The sharp bound for five-element sets without a 3-crown

A 3-crown consists of three pairwise disjoint sets and a fourth meeting all three. Suppose $m$ five-element sets on $n$ points avoid a 3-crown, and any two sets share at most one point. If $s$ points belong to at least ten sets each, then

$$
4m \le 5(n-s).
$$

This proves [Adak and Verma's Conjecture 9](https://arxiv.org/html/2607.16854v3#S2) for $r=5$. The factor 5/4 cannot be lowered. Take four disjoint affine planes of order four and extend each line by a point for its direction, using the same five direction points for all planes. This gives 80 sets on 69 points, five of them in 16 sets each, and $4\cdot 80=5(69-5)$.

[Lean theorem](Quarter.lean) · [Example](Sharp.lean)

The proof uses a computer-found certificate. Lean checks it in exact integer arithmetic. There is no separate written proof beyond the outline below. The [proof of 13/10](../five/) is shorter and needs no such certificate.

## Proof outline

Write $d(x)$ for the number of sets that contain $x$.

1. **[Reduction](Reduction.lean).** Points in seven, eight or nine sets pass weight to the other points of their sets. A finite check over the five degrees in a set shows that every set covers what its points ask. This leaves one inequality at each point $x$ with $d(x)$ equal to seven, eight or nine.
2. **[Points in nine sets](Nine.lean).** Such a point has at most 12 neighbors that belong to six or more sets. The proof is a case analysis in [Frame](Frame.lean) and [Twelve](Twelve.lean).
3. **[Words](Chart.lean).** Let $D=d(x)$ be seven or eight. The sets through $x$ give $D$ disjoint lines of four points. A set that avoids $x$ meets each line in at most one point, so it becomes a word of length $D$ with symbols 0 to 4, where 0 means that it misses the line.
4. **[Rules](Local.lean).** Two words agree in at most one nonzero symbol. If two sets meet a common line and both miss some line, the absence of a 3-crown makes them share a point. Sets that meet at most two lines are replaced by one word with a single nonzero symbol on each line they meet.
5. **[Three-point bound](Bound.lean).** For a word $f$, sum a [kernel](Kernel.lean) in $f,g,h$ over all pairs $g,h$ of words. The sum is [never negative](Positive.lean), because the kernel is a combination of squares. The terms are chosen so that three different words that obey the rules contribute at most zero. Only single words and pairs remain, and these give the bound on the sum of the word lengths.
6. **[Load](Load.lean).** That bound implies the inequality of step 1.

The kernels for [seven](Seven.lean) and [eight](Eight.lean) lines are integer tables. They come from a rounded numerical solution of a semidefinite program. Lean does not rely on the solver: it checks [every admissible pattern](Check.lean) of three words against the integers.

After [setup](../../README.md#verify), run `just quarter`. The two tables need about 4 GB of memory.
