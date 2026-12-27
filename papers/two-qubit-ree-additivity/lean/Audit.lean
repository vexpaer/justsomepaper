import TwoQubitREE

/-!
# Axiom Audit for `TwoQubitREE`

Verifies that every headline theorem across all three manuscripts (`paper.tex`, `all-ranks.tex`,
`mixed-products.tex`) and both exact rational replay scripts (`verify_example.py`,
`verify_mixed_example.py`) depends solely on standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]` (or no axioms at all).
-/

-- 1. Modular Kernel & Strictly Totally Positive Determinants (paper.tex Eq. (3), mixed-products.tex §1)
#print axioms TwoQubitREE.ModularField.mulFactor_gt_one
#print axioms TwoQubitREE.ModularField.Ks_pos
#print axioms TwoQubitREE.ModularField.strict_positive_covariance
#print axioms TwoQubitREE.ModularField.centered_cosine_variance_pos
#print axioms TwoQubitREE.ModularField.var_over_phi_sq_gt_one
#print axioms TwoQubitREE.ModularField.sum_centered_cosines_cross_pos
#print axioms TwoQubitREE.cauchy_det2_eq
#print axioms TwoQubitREE.cauchy_det2_pos
#print axioms TwoQubitREE.schur_centered_det1
#print axioms TwoQubitREE.schur_centered_det2
#print axioms TwoQubitREE.stp_non_orthogonal_2x2

-- 2. Full-Rank Criteria (paper.tex Lemma 1 & Theorems 1–4)
#print axioms TwoQubitREE.lambda_le_two
#print axioms TwoQubitREE.lambda_lt_two
#print axioms TwoQubitREE.pt_eig_in_unit_interval
#print axioms TwoQubitREE.product_rains_pairing_le_one
#print axioms TwoQubitREE.lambda_isAlg_of_diag
#print axioms TwoQubitREE.offdiag_W_zero_of_alg
#print axioms TwoQubitREE.algebraic_optimizer_forces_commutation
#print axioms TwoQubitREE.schmidt_W_trace
#print axioms TwoQubitREE.schmidt_W_hs_norm
#print axioms TwoQubitREE.schmidt_max_eig_bounds
#print axioms TwoQubitREE.schmidt_unequal_simple_spectrum
#print axioms TwoQubitREE.maximally_entangled_marginals
#print axioms TwoQubitREE.witness_tau_identities
#print axioms TwoQubitREE.full_rank_two_factor_strict_descent
#print axioms TwoQubitREE.full_rank_product_additivity_iff
#print axioms TwoQubitREE.obstruction_curve_trace
#print axioms TwoQubitREE.obstruction_curve_outer_det
#print axioms TwoQubitREE.obstruction_curve_outer_det_pos
#print axioms TwoQubitREE.obstruction_singularity_radius
#print axioms TwoQubitREE.log_singularity_leading_term_contradiction

-- 3. All-Rank Identical-Copy & Heterogeneous SEP Additivity (all-ranks.tex & mixed-products.tex)
#print axioms TwoQubitREE.Krev_J_Krev
#print axioms TwoQubitREE.Dmat_dag_conjW_Dmat_01
#print axioms TwoQubitREE.rank3_geometric_progression_contradiction
#print axioms TwoQubitREE.max_corr_pt_eig_in_unit_interval
#print axioms TwoQubitREE.strict_regularization_gap
#print axioms TwoQubitREE.all_rank_identical_copy_equiv
#print axioms TwoQubitREE.normal_cone_trace_rigidity
#print axioms TwoQubitREE.strong_sep_additivity_cauchy_schwarz
#print axioms TwoQubitREE.heterogeneous_sep_additivity_iff
#print axioms TwoQubitREE.ppt_block_quadratic_form_identity
#print axioms TwoQubitREE.ppt_block_psd_of_pm_psd

-- 4. Kernel-Verified Explicit Witnesses & Gap Certificates (paper.tex, verify_example.py, all-ranks.tex)
#print axioms TwoQubitREE.rational_witness_trace
#print axioms TwoQubitREE.rational_witness_outer_det_pos
#print axioms TwoQubitREE.rational_witness_pt_neg_eig
#print axioms TwoQubitREE.rational_witness_descent_ne_zero
#print axioms TwoQubitREE.gap_example_geometry
#print axioms TwoQubitREE.gap_example_pos_def
#print axioms TwoQubitREE.gap_example_sinh_identities
#print axioms TwoQubitREE.gap_example_atanh_upper_int
#print axioms TwoQubitREE.gap_example_variance_gt_int
#print axioms TwoQubitREE.gap_h_antitone
#print axioms TwoQubitREE.gap_example_two_copy_drop
#print axioms TwoQubitREE.rank3_example_properties
#print axioms TwoQubitREE.rank3_example_two_copy_gap_pos

-- 5. Kernel-Verified Pure-Mixed SEP/PPT vs. Rains Separation (mixed-products.tex §5 & verify_mixed_example.py)
#print axioms TwoQubitREE.mixed_atanh_series_bounds_int
#print axioms TwoQubitREE.mixed_phi_h_bounds_int
#print axioms TwoQubitREE.mixed_phi_q_bounds_int
#print axioms TwoQubitREE.mixed_phi_qph_bounds_int
#print axioms TwoQubitREE.mixed_phi_qmh_bounds_int
#print axioms TwoQubitREE.mixed_sigma_and_middle_exact
#print axioms TwoQubitREE.mixed_P_pt_psd
#print axioms TwoQubitREE.mixed_lh_bounds
#print axioms TwoQubitREE.mixed_gplus_gminus_bounds
#print axioms TwoQubitREE.mixed_all_nine_certificates_int
#print axioms TwoQubitREE.mixed_rains_pairing_gt_one
#print axioms TwoQubitREE.pure_mixed_sep_ppt_rains_separation

-- 6. End-to-End Matrix, KKT Saddle, Rank-3 Complex, 3x3 STP & Rains Bridges (EndToEndBridges.lean)
#print axioms TwoQubitREE.pt4_involution
#print axioms TwoQubitREE.tr4_pt4
#print axioms TwoQubitREE.schmidtW4_entries
#print axioms TwoQubitREE.schmidtW4_symm
#print axioms TwoQubitREE.schmidtW4_trace
#print axioms TwoQubitREE.schmidtW4_hs_norm
#print axioms TwoQubitREE.schmidtW4_eigenbasis
#print axioms TwoQubitREE.witnessTau4_trace
#print axioms TwoQubitREE.witnessTau4_orth_W
#print axioms TwoQubitREE.witnessTau4_pt_eq
#print axioms TwoQubitREE.witnessTau4_psd
#print axioms TwoQubitREE.witnessTau4_ppt
#print axioms TwoQubitREE.comm4_schmidtW4_unequal_diag
#print axioms TwoQubitREE.kkt_saddle_nonsingular
#print axioms TwoQubitREE.outer_block_commutator_ne_zero
#print axioms TwoQubitREE.sym_subspace_F_W_F
#print axioms TwoQubitREE.rank3_D_conjW_D_eq_W
#print axioms TwoQubitREE.rank3_real_inversion_forces_zero
#print axioms TwoQubitREE.adj3_mul_self
#print axioms TwoQubitREE.stp_non_orthogonal_3x3
#print axioms TwoQubitREE.cauchy_det3_eq
#print axioms TwoQubitREE.cauchy_det3_pos
#print axioms TwoQubitREE.schur_centered_det3_eq
#print axioms TwoQubitREE.schur_centered_det3_pos
#print axioms TwoQubitREE.block_offdiag_sign_flip_avg
#print axioms TwoQubitREE.rains_offdiag_norm_le
