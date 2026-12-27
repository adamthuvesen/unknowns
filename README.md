# Unknowns

Four results in extremal combinatorics. Each has a three-page proof and a Lean 4 formalization.

| Problem | Result | Proof |
| --- | --- | --- |
| [Graphs without a six-cycle](bounds/hexagon/) | Leading coefficient in the upper bound reduced from 0.614314… to 0.598822 | [PDF](bounds/hexagon/weighted.pdf) · [Lean](bounds/hexagon/Hexagon.lean) |
| [3-crowns in four-element sets](bounds/four/) | Sharp factor 4/3 and all equality cases | [PDF](bounds/four/four.pdf) · [Lean](bounds/four/Four.lean) |
| [3-crowns at every rank](bounds/uniform/) | Sharp uniform factor 3/2 for all set sizes $r\ge 3$ | [PDF](bounds/uniform/uniform.pdf) · [Lean](bounds/uniform/AllRanks.lean) |
| [3-crowns in large sets](bounds/crown/) | Sharp leading constant of 1 as the set size grows | [PDF](bounds/crown/crown.pdf) · [Lean](bounds/crown/Limit.lean) |

One further result has a written proof and an exact computer check, but no Lean proof yet.

| Problem | Result | Proof |
| --- | --- | --- |
| [Six-cycles, keeping the degrees](bounds/degree/) | Leading coefficient reduced further, from 0.598822 to 0.59 | [PDF](bounds/degree/degree.pdf) · [Checker](bounds/degree/check.py) |

## Verify

Install [elan](https://lean-lang.org/install/), [just](https://just.systems/) and [uv](https://docs.astral.sh/uv/). uv manages Python 3.14. Run these commands from the repository root.

```sh
just bounds-setup
just verify
```

The proofs were developed with AI assistance.
