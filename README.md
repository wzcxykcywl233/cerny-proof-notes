# Partial results on the Černý conjecture

The Černý conjecture asks whether every synchronizing deterministic automaton on $n$ states has a reset word of length at most $(n-1)^2$. This repository collects two results for automata with specified transition structure.

| Result | Quantitative example |
| --- | --- |
| [Recurrent states of one letter and returns of rank one below full rank](recurrent-core.md) | A 126-state strongly connected example has a pair requiring 543 steps to merge. A reset word of length 2,108 is constructed. |
| [Exact first time a single word reaches rank at most $b$ in a circular family](shared-word.md) | An 81-state example first reaches three states at length 1,079 and one state at length 3,240. |

The proofs give the hypotheses for each statement. The general conjecture remains open. The Python checks need only the standard library.

```sh
python3 -B recurrent_defect_prefix_check.py
python3 -B hard_pair_check.py
python3 -B shared_root_cost_check.py
```
