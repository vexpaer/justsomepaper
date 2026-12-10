# Complete graph remainder cordiality — Ponraj–Annathurai–Kala (2017)

**Status:** provisional first complete mathematical proof and provisional first full Lean formalization, as of 2026-12-10.

The theorem is that for every integer n ≥ 1, K_n admits a remainder cordial labeling iff n ≤ 3. The proof gives the sharp lower bound E−O ≥ floor(n/2) for every valid bijective labeling. The n=1 case of the bound is immediate (empty sum).

## Artifacts
- [Original manuscript](Round108_Ponraj_2017_Complete_Graph_Remainder_Cordial.pdf)
- [Original research archive](108_Ponraj_2017_Complete_Graph_Remainder_Cordial.zip) — includes TeX, PDF, Python verification, and the complete Lean project (Init-only, Lean 4.36.0).
- Main Lean theorem: `RemainderCordial.ponraj_annathurai_kala_conjecture` in `lean/RemainderCordial/Main.lean`. It quantifies over arbitrary n ≥ 1 and defines valid vertex maps and even/odd edge counts explicitly.
- Gemini reported 12/12 jobs, zero sorry/native_decide and only standard core axioms. Independent source inspection found no forbidden proof placeholders; supplied Python verification independently passed. CI replay is pending.

## Priority evidence
- [Gallian, Dynamic Survey of Graph Labeling, 29th ed., Nov 6, 2026](https://doi.org/10.37236/27), §3.7, **p. 108** (not p. 107 as stated in the original manuscript), explicitly lists this conjecture.
- [Ponraj, Annathurai and Kala, 2017, pp. 17–30](https://jac.ut.ac.ir/article_7965_9bf96b3c6575b2e98518384f18e0de66.pdf).
- [2019 follow-up](https://pjm.ppu.edu/sites/default/files/papers/PJM_Oct2018_367to372.pdf).
- [2025 4-remainder cordial work](https://doi.org/10.61091/ars162-04) concerns a different labeling model.
- Public literature and GitHub searches returned no equivalent earlier proof or full Lean artifact; priority is provisional, not an absolute claim.

## Reproduce
```sh
unzip 108_Ponraj_2017_Complete_Graph_Remainder_Cordial.zip
cd 108_Ponraj_2017_Complete_Graph_Remainder_Cordial
python3 verify_remainder_cordial_kn.py
cd lean
lake build
lake env lean RemainderCordial/Main.lean
```
