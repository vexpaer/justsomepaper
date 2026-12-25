# OEIS A386970 — Exact linear periodicity of Langton's ant

**Author:** Ximing Wang.

Manuscript by Ximing Wang, dated November 27, 2026. The manuscript and accompanying Lean source address the exact period 96n+16 on the (3n+1) × 3 torus for n ≥ 2, under both turn conventions. Original files are preserved; independent build and axiom audit have not been reproduced for this release.

Attachments: PDF, LaTeX source, original archive and paper-folder ZIP.

Conjecture: https://oeis.org/A386970

- `paper/`: manuscript PDF and TeX.
- `FormalConjectures/OEIS/386970.lean`: Lean source exported from Drive.
- `original/`: supplied ZIP.

## Independent verification, 2026-12-24 (Beijing)

Independent sparse-grid and bitset simulators agree on 24 published [A386970](https://oeis.org/A386970) b-file periods no larger than two million steps. Across `n=2..180`, 716 sparse cases (both turn rules and both initial colors) plus 179 bitset cases replay 7,833,040 steps, confirming exact first return at `96n+16`, no intermediate uniform grid and maximum 11 cells changed from the starting color in these finite cases. Run `python verify_a386970_data.py b386970.txt` with the public b-file. These finite tests do not prove the unbounded 11-cell bound. The audited Lean declarations `conjecture_A386970` and `_mirror` establish return, intermediate presence of a black cell and minimality for the all-white initialization in both turn conventions; that precise statement is the unbounded formal result.

[Recorded CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46109710439/job/140870295998) completed the actual build and axiom audit at Formal Conjectures commit `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean 4.33.1): all 6 named declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The Lean file blob `15ab1154590991e3b8e160cddbc186c65a7d5f8e` is byte-identical on release tag `oeis-a386970-v1.0.0`, the CI commit and the checked main revision. This is verification of an existing successful CI log plus a fresh independent data replay, not a newly executed local Lean build. Historical author-supplied status above is superseded for these named declarations.

The corresponding Left to Solve statement already has [merged proof PR #26824](https://github.com/lefttosolve2/open-math-agents/pull/26824); no duplicate proof is proposed. This audit is supporting evidence for the existing OEIS entry and source attribution, not a new sequence submission or claim of global priority. The OEIS public entry and editorial review status are separate from mathematical validation.

## Exact orbit statistics supplement, 2026-12-25 (Beijing)

[Proof and formulas](ORBIT-STATISTICS.md) · [exact verifier](verify_ant_occupation.py). The original mathematical manuscript already proves the unbounded eleven-cell ceiling, although the prior audit did not newly formalize that ceiling. The five local-window trajectories and exact midpoint symmetry now also give the complete population histogram and spatial flip counts for every n≥2. Cumulative changed-cell occupation is 816n−30 per period, with exactly 6n−6 states at population eleven. Every cell is visited; the numbers of cells flipped 6,8,10,12,14 times are respectively 2,4,6n−2,3n−3,2. Independent dense simulations on both conventions and both uniform initial colors agree for n=2..500 (1,996 full trajectories, 48,127,552 updates). New statistics are verified mathematical consequences of the original phase decomposition, not newly Lean-formalized, not an external OEIS edit, and not a new priority claim for the period.
