# MO 518476 — Exact spectrum of a triangular-lattice line defect

## Status and priority (2026-12-08)
Provisional first explicit all-coupling phase diagram for the exact adjacency and binary line potential in [MO 518476](https://mathoverflow.net/questions/518476) / [MSE 5156223](https://math.stackexchange.com/questions/5156223), both unanswered in the checked public snapshots. General guided-potential theory is prior: [Korotyaev–Saburova (2017)](https://arxiv.org/abs/1612.05458), [Post–Saburova (2020)](https://doi.org/10.7153/oam-2020-14-40), and [Kutsenko (2013)](https://arxiv.org/abs/1305.4568). No identical closed-form all-coupling classification was located; this is a provisional priority claim, not a claim that guided spectral theory is new.

For c in [0,2], E_A(c)=c²−2+sgn(A)√(A²+4c²). The bulk spectrum is [−3,6]; the defect band detaches for A>8 or A<−3. The weak attractive lower edge is −3−A²/4.

## Manuscript erratum
The repulsive subsection's expression for the set difference (6,2+√(A²+16)] is valid only for 0<A≤8. For A>8 it is [A−2,2+√(A²+16)]. The piecewise main theorem already states the correct detached band. The original PDF/TeX are retained for provenance.

## Lean verification scope
The supplied README reports Lean 4.36.0, 16/16 jobs, zero sorry and core axioms only. Build success is accepted as reported. Inspection of MO518476/Main.lean shows the master theorem is an ordered-field conjunction of symbol bounds, pointwise gauge and eigenvector identities, Birman–Schwinger scalar equivalence, finite-box residual inequalities and phase-diagram inequalities. It does not define the bounded operator on ℓ², formalize the direct integral, prove the infinite-dimensional spectrum/essential spectrum equality or pass from the finite-box estimates to a Hilbert-space Weyl criterion. Therefore no claim of full Lean verification or full Lean priority is made; algebraic scope only, provisional novelty (GitHub exact-name search found no match).

## Files and build
- Original PDF and TeX, Lean source ZIP, independent Python numerical checks.
- `unzip MO518476_Lean_Source.zip && cd mo518476 && lake build`
- `python3 verify_mo518476.py`
