# Priority and prior-work audit

**Audit date:** 2026-12-12

## Mathematical priority

**🟡 Provisional first** for the following scoped contributions:

- The equilibrium forward implication for the Strang-split VLBM equivalent system, under strict kinetic-entropy convexity, mass-constrained equilibrium minimization, and an admissible invertible moment map. The result is at equilibrium Z = 0.
- The D1Q2 exact discriminant factorization and positivity for all real v throughout 0 < omega < 2, omega != 1, together with a non-diagonal SPD witness outside |v| < lambda.
- The D1Q3 fixed-parameter cubic-discriminant SOS certificate, positive for all real v, together with an explicit outside-region SPD witness.

These are provisional priority claims, not a certification of worldwide novelty. The main claim is that the exact-equivalence conjecture is false in general; the manuscript does not claim a full classification of every VLBM lattice.

## Prior results explicitly credited

1. **Guillon–Helie–Helluy (2024), Theorem 15 and Remark 14.** Their D1Q2 proof starts from a general symmetric matrix P with an off-diagonal parameter p2, solves the symmetrizer equation, then chooses p2 = 0 to exhibit a diagonal SPD symmetrizer in |v| < lambda. Their omega = 2 equivalent-system decoupling is also prior. The present result does not claim either fact as new; it proves strict discriminant positivity in the nontrivial 0 < omega < 2 range and supplies an outside-region non-diagonal SPD witness.
2. **Guillon–Helie–Helluy (2024), Theorems 19 and 22.** They already solve the simultaneous D2Q3 and D2Q4 symmetrizer equations for a general symmetric matrix and obtain one-parameter families in the generic parameter region. The D2Q3/D2Q4 matrices in this package are consistency checks, not new mathematical classifications.
3. **Bellotti–Helluy–Navoret (2025).** Their fourth-order entropy-stable LBM construction is related to lattice-Boltzmann entropy stability but does not address the same Strang-split VLBM equivalent-system conjecture or the D1Q2/D1Q3 counterexamples.

## Literature and repository search

Searches covered the original arXiv/ESAIM paper, exact and variant queries for VLBM equivalent-system hyperbolicity, D1Q2 non-diagonal symmetrizers, D1Q3 kinetic entropy stability, and later 2025–2026 work. No later public paper with the same equilibrium forward theorem or D1Q3 all-speed SOS certificate was located. The related 2025 fourth-order LBM paper is credited above.

Public GitHub searches for VLBMConjecture, D1Q2Counterexample, and VLBM hyperbolicity/entropy returned no equivalent Lean project. The repository itself had no VLBM entry before this addition. Search absence is evidence for a provisional claim, not proof that no private or unindexed work exists.

## Lean priority and scope

**🟡 Provisional first partial formalization.** No equivalent public Lean implementation was located. The supplied Lean project reports Lean 4.36.0, Init-only, 16/16 lake build jobs, zero sorry, and zero warnings. The added CI workflow rebuilds and audits the 15 declarations listed in VLBMConjecture.lean.

The formalization covers scalar multiplier identities, scalar block and Lagrange identities, D1Q2/D1Q3 discriminant certificates and selected SPD witnesses, and representative D2Q3/D2Q4 symmetrizer/minor checks. It does not formalize the full matrix-valued arbitrary-dimension forward theorem, the spectral bridge from discriminant positivity to a real eigenbasis and SPD symmetrizer, or the D2Q3/D2Q4 uniqueness/necessity arguments. It must be described as partial, not end-to-end Lean Verified.

## Source

- Guillon, Helie, Helluy (2024): https://arxiv.org/abs/2402.09813
- ESAIM DOI: https://doi.org/10.1051/proc/202477046
- Bellotti, Helluy, Navoret (2025): https://doi.org/10.1137/24M1646364
- Repository searches: https://github.com/search?q=VLBMConjecture&type=code and https://github.com/search?q=D1Q2+VLBM+hyperbolicity+entropy&type=code