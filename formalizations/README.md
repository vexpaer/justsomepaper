# Formalizations

Lean 4 formal proof artifacts by Vexpaer & many AI for results with prior mathematical proofs. Mathematical priority is credited separately from formalization priority. The initial priority assessments are provisional and based on archived literature searches dated 27–28 November 2026; they do not certify global novelty. Newly imported sources were checked against the original Drive files or ZIP contents by Git blob SHA. Build and axiom-audit status must be checked against the actual CI run.

The O.W.L. column uses the [repository rating policy](../RATING_POLICY.md); labels are preliminary estimates of the formalization contribution, independent of mathematical priority and replay status.

## Candidate novel formalizations

| Result | Scope | Lean priority | Collection replay | O.W.L. |
| --- | --- | --- | --- | --- |
| [MO 464808 — Tao's Lie algebra relations](mo464808-tao-lie-algebra/) | Injectivity of the canonical presentation map and YCor's free-subalgebra corollary; prior mathematics: Qiyuan Ma, Hexagon 2611.00542v1 (2026-11-16), Theorem 1.1 and Corollary 1.2(2) | Provisional/contested: no accepted proof found; Left to Solve records an earlier unverified proof submission, not yet publicly merged | [CI passed](https://github.com/vexpaer/justsomepaper/actions/runs/47250179742) | 🐈 **P** |
| [Akbari–Ekim–Ghodrati–Zare Conjecture 4.1](akbari-well-indumatched-girth11/) | Full biconditional for finite connected well-indumatched graphs of girth 11; Finbow, Hartnell and Plummer, Discrete Applied Mathematics 321 (2022), 261–271, [DOI 10.1016/j.dam.2022.06.041](https://doi.org/10.1016/j.dam.2022.06.041) | Provisional; no earlier equivalent Lean found | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/akbari-well-indumatched-girth11-lean.yml) — replay pending | 🐇 **D** |
| [Vetrík circulant metric dimension](vetrik-circulant-metric-dimension/) | Full sharp lower bound; [Knor–Škrekovski–Vetrík (2025)](https://doi.org/10.22049/cco.2023.28792.1725) | Provisional; no earlier equivalent Lean found | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/vetrik-circulant-metric-dimension-lean.yml) — replay pending | 🐇 **D** |
| [Celano–Sieger–Spiro Conjecture 6.4](celano-sieger-spiro-conjecture-6-4/) | Exact root multiplicity for every orientation of complete multipartite graphs; [Patel's prior proof](https://mathdb.com/p/359927/the-multipartite-orientation-conjecture-for-the-multiplicity) | Provisional; no earlier equivalent Lean proof identified | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/celano-sieger-spiro-conjecture-6-4-lean.yml) — pending | 🐇 **D** |
| [A379458](oeis-a379458/) | Kurkov's factorial-weighted recurrence | Provisional; no earlier equivalent Lean proof identified in archived review | Pending | 🐇 **D** |
| [A371798](oeis-a371798/) | Spezia's algebraic generating function | Provisional; no earlier equivalent Lean proof identified in archived review | Pending | 🐇 **D** |
| [A383410](oeis-a383410/) | Kurkov's binomial array and Stirling-number closed form | Provisional; no earlier equivalent Lean proof identified in archived review | Pending | 🐇 **D** |
| [A277220 — Catalan–Fibonacci log-balancedness](oeis-a277220-log-balancedness/) | Kowitz–Zhao 2026, Conjecture 26; the same mathematical result was proved in Tencent-Hunyuan HYM002 (2026-12-01) | Provisional first equivalent Lean formalization; no prior Lean artifact found | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a277220-log-balancedness-lean.yml) — build and axiom audit | 🐇 **D** |
| [F12](f12-reversible-correlating/) | Explicit finite-dimensional reversible correlating counterexamples and square-state quantum non-embeddability obstruction | Provisional; no earlier equivalent Lean proof identified in archived review | Pending | 🐈 **P** |
| [Lucky Spots in Parking Functions](lucky-spots-parking-functions/) | Conjecture 13, Question 15, closed forms and asymptotics | Provisional; no earlier equivalent Lean proof identified in archived review | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/lucky-spots-parking-functions-lean.yml) — pending | 🐇 **D** |
| [Mizzi unstable asymmetric graph cycles](mizzi-unstable-asymmetric-graph-cycles/) | Mizzi's revised unstable-asymmetric C_k and C_{2k} conjecture, with a vertex-disjoint strengthening | Provisional; no earlier equivalent Lean proof identified in the 2026-12-01 review | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mizzi-unstable-asymmetric-graph-cycles-lean.yml) | 🐇 **D** |
| [Rivera kth-roots parity (Conjecture 1.4)](rivera-kth-roots-parity/) | Rivera's 2026 Conjecture 1.4, as a specialization of Krattenthaler–Müller 2015 Corollary 4 | Provisional; no earlier equivalent Lean proof identified in the 2026-12-01 review | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/rivera-kth-roots-parity-lean.yml) | 🐇 **D** |

| [Bartier et al. Question 4.1](bartier-deterministic-zombies-pendant/) | Single-pendant strict decrease, explicit 10-vertex base graph; prior 59-vertex counterexample | Provisional; no earlier equivalent Lean proof identified in 2026-12-01 search | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/bartier-deterministic-zombies-pendant-lean.yml) · [v1.0.0 (CI publication)](https://github.com/vexpaer/justsomepaper/releases/tag/bartier-deterministic-zombies-pendant-v1.0.0) | 🐇 **D** |
| [A14 — Graph Isomorphism HSP](a14-graph-isomorphism-hsp/) | Prior mathematics: the rigid-graph wreath-product HSP reduction, the smallest five-vertex cospectral pair and six-vertex asymmetric graphs are known; A14 remains open | Provisional first Lean formalization of the \(S_n \wr S_2\) involution-HSP dichotomy; Mathlib and Atlas contain related but non-equivalent graph-isomorphism formalizations | [CI + automatic release](https://github.com/vexpaer/justsomepaper/actions/workflows/a14-graph-isomorphism-hsp-lean.yml) — initial replay pending | 🐇 **D** |
| [A12 — BosonSampling permanent algebra](a12-bosonsampling-permanent/) | All-dimension subset-mixing expansion and finite-difference self-reduction over a custom commutative-ring structure; official A12 remains open | 🟡 Provisional first Lean formalization located for these all-n, arbitrary-ring statements; earlier Mizar and fixed-dimension Lean permanent/BosonSampling results are credited | [CI + automatic release](https://github.com/vexpaer/justsomepaper/actions/workflows/a12-bosonsampling-permanent-lean.yml) | 🐇 **D** |
| [A10 — Quantum search-to-decision (scoped)](a10-qma-search-to-decision/) | Standard prefix self-reduction, binary search, state-synthesis probability trees and Bell-pair identities; official A10 remains open | 🟡 Provisional first Lean formalization of the exact arbitrary-commutative-ring prefix-tree and cleared-denominator telescoping package; related quantum-information Lean libraries are prior art | [CI + automatic release](https://github.com/vexpaer/justsomepaper/actions/workflows/a10-qma-search-to-decision-lean.yml) | 🐕 **T** |

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml)

## Previously published formalizations (priority not established)

These two existing projects are retained with their original release tags and attribution. Neither is presented as a first mathematical proof or a first Lean formalization.

| Result | Prior mathematics | Release | CI | O.W.L. |
| --- | --- | --- | --- | --- |
| [A326602](oeis-a326602/) | [trureturing #25051](https://github.com/the-omega-institute/trureturing/issues/25051) | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a326602-v1.0.0) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a326602-lean.yml) | 🐕 **T** |
| [TxGraffiti 1](txgraffiti-conjecture-1/) | Gupta and Kadrawi–Levit | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/txgraffiti-conjecture-1-v1.0.0) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml) | 🐕 **T** |

## Admission policy

New entries require a documented priority search, explicit attribution to the original mathematical results, complete statement coverage, a reproducible build and an axiom audit. Entries awaiting independent replay remain candidates, not verified claims. Mathematical improvements belong in [papers](../papers/); projects already there are not duplicated here. Generative AI was used substantially in proof development and formalization. Individual source notices apply.

## Manuscript preservation

When available, preserve the original PDF and LaTeX manuscript in each project's `paper/` directory, even when mathematical priority is not claimed. Link both from the project README and distinguish historical manuscript statements from the current priority and verification assessment. Retain original source bytes; do not silently rewrite historical manuscripts.
