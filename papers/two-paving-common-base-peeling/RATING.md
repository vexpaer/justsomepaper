# O.W.L. assessment — 2026-12-24

Original assessment (superseded by reassessment below): **P / 62**; policy [v1.3](../../RATING_POLICY.md).

| Dimension | Score | Evidence |
| --- | ---: | --- |
| Difficulty | 16 | Nontrivial bad-flat intersection and probability coupling |
| Originality | 16 | Scoped bounded-loss theorem and independent proof; no equivalent located in documented search |
| Importance | 11 | Common base packing is a substantive combinatorial optimization question |
| Reach | 9 | Uniform in rank ≥7 and τ≥5 |
| History/attention | 6 | Classical matroid packing, Woodall context |
| Method innovation | 4 | Coupled failure statistic and re-usable peeling |
| Total | 62 | Partial packing advance, not full partition or general digraph result |

Math proof and 240,176 exact parameter checks independently audited; not Lean-formalized. No O gate; prior and mixed claims excluded. [Paper](paper.pdf), [priority](PRIORITY.md), [verify](verify.py).

Reassessment after R347 and the independent rank-five strengthening: **P / 64 (provisional)**. Difficulty 16, originality 17 (strict failure and new structural/rank extension), importance 11, reach 10 (uniform all ranks ≥5 and τ≥4, loss two), history/attention 6, methodology 4. No unrestricted Woodall or O gate, no Lean or independent external recognition. [Supplement](tau-four-rank-five.pdf), [exact replay](verify_tau_four_rank_five.py). Earlier assessment preserved above.

R348 rank-four completion: **provisional A / 65**. Difficulty 16, originality 17, importance 11, reach 11, history/attention 6, methodology 4. Reach +1 for all ρ≥4, τ≥4; the explicit sharpness construction bounds the proof method at τ=3 and is not a counterexample to common-base packing. [Proof](rank-four/rank-four.tex), [independent replay](rank-four/verify_independent.py). No Lean or O gate; prior Lin's one-paving theorem credited.
