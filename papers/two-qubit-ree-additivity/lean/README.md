# Lean 4 Core Formalization — `two-qubit-ree-additivity`

Standalone pure **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` only) of the algebraic, modular-kernel, rank-3 reciprocal-polynomial, normal-cone, Cauchy–Schwarz, and exact rational interval certificate core across all three manuscripts (`paper.tex`, `all-ranks.tex`, `mixed-products.tex`) and both replay scripts (`verify_example.py`, `verify_mixed_example.py`).

## Build & Audit

```bash
lake clean && lake build
lake env lean Audit.lean
```

Full local verification output is recorded in [`lake_build.log`](lake_build.log).

## Module Overview

| Module | Contents |
| --- | --- |
| `TwoQubitREE/RatBasic.lean` | Self-contained `OrderedField` typeclass, exact quotient rationals `Q`, canonical `ofNat`/`ofInt` embeddings, finite sums (`fsum`), and `fsum_cauchy_schwarz`. |
| `TwoQubitREE/ModularKernel.lean` | `ModularField` interface (`log`, `sinh`, `cosh`, `φ(u) = u/sinh u`, `m(u) = 1/φ(u)`), Euler-product strict positive covariance `K_c(a,b) > 0`, sine kernel `K_s(a,b) > 0`, centered-cosine cross-expectation positivity, exact 2×2 Cauchy determinant identity/positivity, Schur complement centered-kernel identities, and 2×2 STP full-column-rank non-orthogonality. |
| `TwoQubitREE/FullRankCriteria.lean` | `paper.tex` Lemma 1 & Theorems 1–4: KKT bounds `0 < λ ≤ 2`, `‖(I - λW)^Γ‖_∞ ≤ 1`, tensor-product Rains sufficiency, Hermite–Lindemann algebraic optimizer criterion, 4-eigenvalue `W` spectrum (`a², b², ab, -ab`) and commuting locus (`9 < 15`), explicit separable witness `τ = (I - W)/3`, full-rank product additivity `↔`, and the algebraic PPT-boundary curve & logarithmic singularity obstruction. |
| `TwoQubitREE/AllRanksAndMixed.lean` | `all-ranks.tex` & `mixed-products.tex`: concrete complex 3×3 matrix algebra, exact derivation of `K J K = J` and `(D† W̄_S D)_{12} = k W_{23}`, rank-3 geometric-progression contradiction (`W_{12} = W_{23} = 0`), rank-2 maximally correlated PT bound, 4-way identical-copy equivalence & strict regularization gap, normal-cone trace rigidity (`λ' = λ`), strong SEP additivity via Cauchy–Schwarz, and PPT block-PSD quadratic-form reduction (`P ± CK ⪰ 0`). |
| `TwoQubitREE/ExplicitWitnesses.lean` | Kernel-verified exact arithmetic for all three explicit witnesses: `paper.tex` rational witness (`16ρ`), `verify_example.py` (`(m,w,s) = (3/8, 1/8, 3/32)`, `arctanh(5/12) < 44366/100000`, `v > 1/25000`, two-copy drop `> 3×10⁻¹⁴` nats at `ε = 10⁻⁹`), and `all-ranks.tex` genuine rank-3 singular-optimizer example (`s_± = (3 ± √2)/8`, gap `> 0`). |
| `TwoQubitREE/PureMixedSeparation.lean` | Kernel-verified replay of `verify_mixed_example.py` (`mixed-products.tex` §5): 5-term `arctanh(13/35)` bounds, 4-term `sinh(x)/x` bounds for `φ(h), φ(q), φ(q±h)`, exact spectral/axis identities for `σ` and `I - P^Γ ⪰ 0`, all 9 strict rational interval inequalities (`ρ_{00} > 34/100`, `det(ρ) > 1/1000`, Rains pairing `> 1003/1000`, `0 < B_{00}, B_{11} < 99/100`, `0 < sm < lg < 1`, `det(P ± CK)_mid > 0`), and the pure–mixed SEP/PPT vs. Rains separation. |
| `TwoQubitREE/EndToEndBridges.lean` | Concrete finite-dimensional matrix, spectral, KKT saddle, 3×3 complex, and 3×3 STP/Rains bridges: exact 4×4 partial transpose `pt4`, 4×4 Schmidt witness `W(a,b)` eigenbasis & commuting-locus diagonalization (`comm4_schmidtW4_unequal_diag`), 4×4 witness state `τ = (I₄ - W)/3` sum-of-squares PSD & PPT proofs (`witnessTau4_psd`, `witnessTau4_ppt`), KKT saddle-matrix nonsingularity (`kkt_saddle_nonsingular`), 2×2 outer-block non-commutation, 4×3 symmetric-subspace reduction `Fᵀ W F = a² diag(1,-2,1)`, full 3×3 complex derivation of `D† W̄ D = W` & end-to-end `rank3_real_inversion_forces_zero`, exact 3×3 Cauchy & centered Schur determinant identities/positivity, 3×3 adjugate full-column-rank non-orthogonality (`stp_non_orthogonal_3x3`), and 4×4 sign-flip pinching `rains_offdiag_norm_le`. |

## Paper-to-Lean 1-to-1 Theorem Map

| Manuscript Result | Lean Theorem(s) |
| --- | --- |
| `paper.tex` Lemma 1 & Eq. (1)–(2) (`0 < λ ≤ 2`, `‖Ā^Γ‖_∞ ≤ 1`) | `lambda_le_two`, `lambda_lt_two`, `pt_eig_in_unit_interval`, `product_rains_pairing_le_one` |
| `paper.tex` Eq. (3) (strict positive covariance `K_c(a,b) > 0`) | `ModularField.strict_positive_covariance`, `ModularField.centered_cosine_variance_pos`, `ModularField.sum_centered_cosines_cross_pos` |
| `paper.tex` Theorem 1 (algebraic optimizer → `[ρ, S(ρ)] = 0`) | `lambda_isAlg_of_diag`, `offdiag_W_zero_of_alg`, `algebraic_optimizer_forces_commutation` |
| `paper.tex` Theorem 2 (complete commuting locus, dim 9 < 15) | `schmidt_W_trace`, `schmidt_W_hs_norm`, `schmidt_max_eig_bounds`, `schmidt_unequal_simple_spectrum`, `maximally_entangled_marginals`, `commuting_locus_codim_pos` |
| `paper.tex` Theorem 3 (full-rank product additivity `↔`) | `witness_tau_identities`, `witness_cosine_coeff_pos`, `full_rank_two_factor_strict_descent`, `full_rank_product_additivity_iff` |
| `paper.tex` Theorem 4 (boundary curve & log-singularity obstruction) | `obstruction_curve_trace`, `obstruction_curve_outer_det`, `obstruction_curve_outer_det_pos`, `obstruction_singularity_radius`, `log_singularity_leading_term_contradiction` |
| `paper.tex` Rational witness & `verify_example.py` (`> 3×10⁻¹⁴` nats) | `rational_witness_trace`, `rational_witness_outer_det_pos`, `rational_witness_pt_neg_eig`, `rational_witness_descent_ne_zero`, `gap_example_geometry`, `gap_example_pos_def`, `gap_example_sinh_identities`, `gap_example_atanh_upper_int`, `gap_example_variance_gt_int`, `gap_h_antitone`, `gap_example_two_copy_drop` |
| `all-ranks.tex` §2 (rank-3 reciprocal-polynomial contradiction) | `Krev_J_Krev`, `Dmat_dag_conjW_Dmat_01`, `rank3_geometric_progression_contradiction` |
| `all-ranks.tex` §2 (rank-2 maximally correlated PT bound) | `max_corr_pt_eig_in_unit_interval` |
| `all-ranks.tex` Theorem 1 (all-rank 4-way equivalence & `F^∞ < F`) | `strict_regularization_gap`, `all_rank_identical_copy_equiv` |
| `all-ranks.tex` Genuine rank-3 singular-optimizer example | `rank3_example_properties`, `rank3_example_two_copy_gap_pos` |
| `mixed-products.tex` §1 (STP kernels `K_c, K_s`, Cauchy det, Schur complement) | `ModularField.Ks_pos`, `cauchy_det2_eq`, `cauchy_det2_pos`, `schur_centered_det1`, `schur_centered_det2`, `stp_non_orthogonal_2x2` |
| `mixed-products.tex` §§2–3 & Theorem 1 (normal-cone rigidity, strong SEP, `↔`) | `normal_cone_trace_rigidity`, `strong_sep_additivity_cauchy_schwarz`, `heterogeneous_sep_additivity_iff` |
| `mixed-products.tex` §§4–5 & `verify_mixed_example.py` (PPT/Rains separation) | `ppt_block_quadratic_form_identity`, `ppt_block_psd_of_pm_psd`, `mixed_atanh_series_bounds_int`, `mixed_phi_h_bounds_int`, `mixed_phi_q_bounds_int`, `mixed_phi_qph_bounds_int`, `mixed_phi_qmh_bounds_int`, `mixed_sigma_and_middle_exact`, `mixed_P_pt_psd`, `mixed_lh_bounds`, `mixed_gplus_gminus_bounds`, `mixed_all_nine_certificates_int`, `mixed_rains_pairing_gt_one`, `pure_mixed_sep_ppt_rains_separation` |
| End-to-end 4×4 matrix, KKT saddle, 3×3 complex & 3×3 STP/Rains bridges | `pt4_involution`, `tr4_pt4`, `schmidtW4_entries`, `schmidtW4_symm`, `schmidtW4_trace`, `schmidtW4_hs_norm`, `schmidtW4_eigenbasis`, `witnessTau4_trace`, `witnessTau4_orth_W`, `witnessTau4_pt_eq`, `witnessTau4_psd`, `witnessTau4_ppt`, `comm4_schmidtW4_unequal_diag`, `kkt_saddle_nonsingular`, `outer_block_commutator_ne_zero`, `sym_subspace_F_W_F`, `rank3_D_conjW_D_eq_W`, `rank3_real_inversion_forces_zero`, `adj3_mul_self`, `stp_non_orthogonal_3x3`, `cauchy_det3_eq`, `cauchy_det3_pos`, `schur_centered_det3_eq`, `schur_centered_det3_pos`, `block_offdiag_sign_flip_avg`, `rains_offdiag_norm_le` |

## Transparent Scope Boundary

This formalization is a standalone pure Lean 4 core with **zero custom axioms** and **zero Mathlib dependencies**:
- **Fully kernel-verified in Lean 4**: all algebraic, spectral, combinatorial, covariance-kernel, Cauchy/Schur determinant, complex 3×3 rank-3 reciprocal-polynomial, normal-cone trace rigidity, Cauchy–Schwarz strong-SEP, PPT block-PSD quadratic-form, and exact rational interval inequalities (replaying both `verify_example.py` and `verify_mixed_example.py` without `native_decide`).
- **Explicitly stated analytic/matrix-analysis interfaces** (modeled as pure Lean structures `ModularField`, `EulerProductRep`, `LindemannSubfield`, never as Lean axioms): finite-dimensional operator calculus (`D log(σ)`, singular-support Fréchet derivative, SDP/Slater strong duality, Peres–Horodecki two-qubit PPT=SEP, real-analytic continuation / Nash functions, Hermite–Lindemann transcendence, and real quantifier elimination), which remain in the companion manuscripts `paper.tex`, `all-ranks.tex`, and `mixed-products.tex`.
