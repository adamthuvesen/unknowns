# Unknowns

Seven results in extremal combinatorics. Each has a Lean 4 formalization. All but the sharp factor 5/4 also have a three-page proof.

| Problem | Result | Proof |
| --- | --- | --- |
| [Graphs without a six-cycle](bounds/hexagon/) | Leading coefficient in the upper bound reduced from 0.614314… to 0.598822 | [PDF](bounds/hexagon/weighted.pdf) · [Lean](bounds/hexagon/Hexagon.lean) |
| [Six-cycles, keeping the degrees](bounds/degree/) | Leading coefficient reduced further to 0.59 | [PDF](bounds/degree/degree.pdf) · [Lean](bounds/degree/Bound.lean) |
| [3-crowns in four-element sets](bounds/four/) | Sharp factor 4/3 and all equality cases | [PDF](bounds/four/four.pdf) · [Lean](bounds/four/Four.lean) |
| [3-crowns in five-element sets](bounds/quarter/) | Sharp factor 5/4 | [Outline](bounds/quarter/#proof-outline) · [Lean](bounds/quarter/Quarter.lean) |
| [3-crowns in five-element sets, short proof](bounds/five/) | Factor reduced from 3/2 to 1.3 | [PDF](bounds/five/five.pdf) · [Lean](bounds/five/Five.lean) |
| [3-crowns at every rank](bounds/uniform/) | Sharp uniform factor 3/2 for all set sizes $r\ge 3$ | [PDF](bounds/uniform/uniform.pdf) · [Lean](bounds/uniform/AllRanks.lean) |
| [3-crowns in large sets](bounds/crown/) | Sharp leading constant of 1 as the set size grows | [PDF](bounds/crown/crown.pdf) · [Lean](bounds/crown/Limit.lean) |

## Verify

Install [elan](https://lean-lang.org/install/), [just](https://just.systems/) and [uv](https://docs.astral.sh/uv/). uv manages Python 3.14. Run these commands from the repository root.

```sh
just bounds-setup
just verify
```

The proofs were developed with AI assistance.
