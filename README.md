# Deterministic zombie number can decrease when attaching a leaf

For finite connected graphs, a single pendant attachment cannot increase the deterministic zombie number and preserves one-zombie winnability. An explicit finite example falls from three to two; no global minimality or first-disproof claim.

## Source and license

Original formalization by Vexpaer with AI assistance. [Pinned original Lean development](https://github.com/vexpaer/justsomepaper/blob/1d6fdae528a84b91b1aa8ee8c9c52231dbab25e8/formalizations/bartier-deterministic-zombies-pendant/original.zip). Mathematical sources and prior results are credited in `formalization.yaml`. The MIT license covers only the original Lean development as reorganized here and this snapshot’s accompanying material. Source papers, original archives, and other code or projects are not included or relicensed.

## Targets

- `ZombiePendant.FinGraph.zombiesWin_addPendant`
- `ZombiePendant.FinGraph.zombiesWin_one_iff_addPendant`
- `ZombiePendant.Counterexample.bartier_et_al_question_4_1_disproved`

Lean 4.36.0; no external Lean dependencies. Run `lake build` to rebuild; the holes in the independent Challenge are intentional, and its matching Solution contains the proofs. The snapshot was checked locally, not by Palomar.
