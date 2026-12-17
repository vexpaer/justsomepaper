# PN6 — Three-copy SLD precision attainability


Provisional first complete affirmative mathematical resolution, subject to external review. Original Gemini manuscript and Lean certificate source preserved. See [PN6](https://openquantumproblems.com/np/PN6), proposed 2026-11-27, [Conlon et al. v4](https://arxiv.org/abs/2208.07386v4) (two-copy example), and [Conlon et al.](https://arxiv.org/abs/2609.35975v1) (separability characterization). Searches for PN6 and the exact certificate identifiers found no earlier equivalent solution or Lean certificate on 2026-12-07.


The same rank-4, dimension-16 model has $J = \frac{19}{20} I_3$, negative Choi witness values $-\frac{6}{5}$ and $-\frac{3}{10}$ at $n = 1, 2$, and exact separability at $n = 3$ via 81- and 729-entry rational certificates.


## Lean 4 + Mathlib: finite-measurement results and remaining model bridge
The finite-dimensional matrix and measurement theorems build successfully in Lean `4.36.0` + Mathlib (`12` modules plus `Audit.lean`, `87` audited theorems, `0` `sorry`, `0` custom axioms, `0` `native_decide`/`unsafe`, all `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]` or subsets):
- **Algebraic & witness core** (`PN6_Three_Copy_SLD.lean`, `PN6_BridgeBase.lean`, `PN6_Witness.lean`): exact 4-square Choi witness positivity over `ℝ` and `ℂ`, strict positive definiteness of the rank-4 Gram matrix `H20`, and negative witness evaluations at `n = 1, 2`.
- **Quantum statistical model & derivatives** (`PN6_Model.lean`): concrete unitary exponential family `exp(tA) ρ exp(-tA)`, rank preservation, skew-Hermitian unitary exponentials, explicit SLD commutator identity, Born probability/derivative identities, and SLD Fisher matrix `blockSLD_fisher_eq_partialTrace`.
- **General finite complex POVM necessity** (`PN6_Necessity.lean`, `PN6_Refinement.lean`): rank-1 effect refinement, complement-frame completeness, and unconditional impossibility of trace-saturating finite complex POVMs whenever a witness separates the compressed Gram matrix (`finitePOVM_trace_saturation_excluded_by_witness`).
- **Three-copy sector assembly & concrete saturating POVM** (`PN6_OrbitA.lean`, `PN6_OrbitB.lean`, `PN6_Sectors.lean`, `PN6_Lift.lean`): complete 3-copy product factorization, concrete Douglas contraction lift, and paired complete positive-semidefinite POVM achieving local unbiasedness and exact SLD covariance saturation.
- **Common-factor finite-measurement theorems** (`PN6_Physical.lean`, `PN6_Bridge.lean`): `oneCopy_finitePOVM_not_saturating`, `twoCopy_finitePOVM_not_saturating`, `exists_concrete_threeCopy_saturation`, `all_copy_finite_measurement_assertions`, and `pn6_common_factor_finite_measurement` on a single common base SLD factor.


Independent Python exact rational and numerical verification (`verify_PN6_three_copy_sld.py`) also passes in CI. The [pinned build and axiom audit transcript](https://github.com/vexpaer/justsomepaper/blob/bc88b72c37b32e83746aaef109152abde0f5fc7a/papers/pn6-three-copy-sld/lake_build.log) and [successful CI run](https://github.com/vexpaer/justsomepaper/actions/runs/49198152223) verify this scope.

**Not end-to-end for the statistical model.** The common-factor theorem proves the finite-POVM assertions for the constructed matrix blocks. The Lean development does not yet identify those blocks and the associated Born statistics as those of the first three tensor powers of one explicit smooth three-parameter density family, or derive the full Fisher matrix $J=19I_3/20$ for that family in the same theorem. This distinction is documented in the [OQP review](https://github.com/jpbruneton/open_quantum_problems/issues/128#issuecomment-7690859041).


## Manuscript corrections and scope
- With the displayed generator G, take U(theta)=exp(+i sum theta_j G_j), so the derivative is +i[G_j,rho_0], giving the displayed positive off-diagonal blocks. Equivalently negate G with the -i convention.
- For n=3 use the support-to-complement blocks of the summed SLD; the complement-to-complement block need not vanish and does not enter the Gram operator or probability derivatives.
- In the Douglas lift take K=B^+ X; KK^T is the row-space projection of B (and K^T K <= I). Rescale v_m by a common sufficiently small positive t, and u_m by 1/t, **leaving k_m unchanged**, so B_j k_m=u_mj v_m and both POVM block sums are bounded by identity. The +/- outcomes then have the claimed covariance. The original manuscript's instruction to rescale k_m as well is unnecessary and would generally break this identity.
- Python's final test checks the covariance arithmetic. Lean now additionally constructs a paired finite POVM for the matrix-block model; the remaining identification with a smooth tensor-power statistical model is not formalized. The manuscript supplies the mathematical argument using the separability characterization.


## Work in progress: statistical bridge
The development branch adds a common three-parameter family, its exact one-copy Fisher matrix, product-rule derivatives of the two- and three-copy tensor states, density-state properties, and explicit two-copy support/complement coordinates. These new statements are pending CI and are not evidence of a completed end-to-end proof. The three-copy coordinate/Born measurement bridge and unified theorem still need verification.
