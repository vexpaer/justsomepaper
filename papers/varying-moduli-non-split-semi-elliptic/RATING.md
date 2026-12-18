# O.W.L. assessment — varying-moduli non-split semi-elliptic

**Pending**, policy v1.3, reviewed 2026-12-18. The [field audit](FIELD-AUDIT.md) still disproves the printed general numerical bound.

| Dimension | Evidence and limitation |
| --- | --- |
| Difficulty | Combines residue-kernel completeness, high-order algebraic specialization, weight-one modular truncation, and distribution. |
| Originality | Complete finite-rank algorithm for the specified functional Tate grid and exact stationary basis; no global priority claim. |
| Importance | Computes a local function-field rank, not the global arithmetic or numerical rank. |
| Reach | All stationary torsion labels, all nonzero moving indices and slopes, and the raw sigma directions in the existing model. |
| History and attention | Classical weight-one Eisenstein theory, cotangent independence, and torsion distribution are credited; the numerical conjecture remains open. |
| Method | Independent residue and Fourier matrices, a valence bound, and primitive cotangent residues at the cusps. |

No numerical grade, Lean formalization, general bound, or numerical specialization is claimed. The [stationary](verify_stationary_tate_grid.py) and [moving](verify_tate_incidence.py) verifiers supplement the proofs.
