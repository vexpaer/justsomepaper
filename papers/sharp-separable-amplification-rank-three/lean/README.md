# Lean formalization (in progress)

This package formalizes the real scalar optimization in Sections 2–4 of the paper. It is not an end-to-end formalization of the quantum operator theorem.

- rankOne, rankTwo: filtered scalar bounds.
- weightedPairs, threePairBound, rankThree: rank-three optimization, including the global Gram inequality and the three off-diagonal bounds as explicit hypotheses.
- transfer: scalar Cauchy–Schwarz transfer.
- Audit.lean: theorem-level axiom audit.

Remaining: derive the hypotheses from complex positive matrices and product overlap, handle arbitrary rank, formalize the Schmidt compression and tensor trace identity, prove Werner–Holevo attainment, and prove the complete equality/rigidity classification. CI status must be checked before describing any theorem as verified.

Run: lake build; lake env lean Audit.lean
