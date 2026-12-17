import AntisymLoccFidelityGap

-- Section 1–3: Theorem 1 (t:gap), Corollary 1, Chitambar–Duan benchmark & barrier/witness lemmas
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.etaParam_bounds
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.c0Sq_and_L_bounds
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.fidelityGap_pos
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.chitambar_duan_benchmark
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.barrier_second_deriv_nonpos
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.spectral_boundary_mass_le_quarter
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.trace_boundary_mass_eq_quarter
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.good_node_mass_ge_half
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.concurrence_implies_ratio_bounds
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.add_sq_le_two_sq
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.witness_contraction_quadratic
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.theorem1_fidelity_upper_bound
#print axioms AntisymLoccFidelityGap.LoccFidelityGap.theorem1_heralded_upper_bound

-- Section 4: Theorem 2 (t:sep), SEP vs. 1-way & 2-way LOCC
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.concOfRatio_bounds
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.concOfRatio_one
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.det_am_gm_two_plane
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.sep_upper_bound
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.sep_achievability
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.one_way_locc_exact
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.two_way_locc_strict_advantage
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.two_way_attains_sep_at_dm1
#print axioms AntisymLoccFidelityGap.SingleCopySepLocc.sep_boundary_cases

-- Section 5: Theorem 3 (t:ppt) & Corollary 2 (c:two)
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.TProd_pos
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.TProd_gt_one
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.AProd_bounds
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.AProd_pos_ge3
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.HMinusProd_pos
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.sector_allTrue_eval
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.HSector_eq_HMinus_mul_HNorm
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.sector_dominance_all
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.ppt_negativity_ceiling
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.ppt_saturation_necessity_iff
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.ppt_saturation_achievable
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.ppt_uniform_approx
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.two_copy_converse_third_bound
#print axioms AntisymLoccFidelityGap.MultiCopyPpt.two_copy_tail_achievable

-- Section 6: Theorem 4 (t:avg) & Lemma 5 (l:entropy)
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.affineUpper_eval_theta
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.wsum_le_affine
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.theorem4_expected_entropy_converse
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.lemma5_two_level_range
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.lemma5_hessian_positive
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.single_factor_TA_gt_one
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.T0_mul_A0_gt_one_and_K0_gt
#print axioms AntisymLoccFidelityGap.OptimalExpectedEntropy.theorem4_adjacent_rank_cpp_achievable

-- End-to-End Bridges (AntisymLoccFidelityGap/EndToEndBridges.lean):
-- Section 1: Finite binary LOCC tree, wedge matrix, Cauchy–Schwarz/Jensen, Corollary 1
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_weight_conservation
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_weight_partition
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_barrier_supermartingale
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_trace_martingale
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_spectral_markov
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_trace_markov
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_infid_ge_good
#print axioms AntisymLoccFidelityGap.EndToEndBridges.loccTree_end_to_end_theorem1
#print axioms AntisymLoccFidelityGap.EndToEndBridges.wedge_matrix_frob_and_det
#print axioms AntisymLoccFidelityGap.EndToEndBridges.schmidt_lt_of_concurrence_sq_lt
#print axioms AntisymLoccFidelityGap.EndToEndBridges.finite_weighted_cauchy_schwarz
#print axioms AntisymLoccFidelityGap.EndToEndBridges.finite_jensen_continuation_infidelity
#print axioms AntisymLoccFidelityGap.EndToEndBridges.corollary1_chitambar_duan_concrete

-- Section 2: Concrete SEP instrument, rank-2 kernel coincidence, 2-way LOCC POVM, Wootters bound
#print axioms AntisymLoccFidelityGap.EndToEndBridges.rank2_kernel_coincidence
#print axioms AntisymLoccFidelityGap.EndToEndBridges.concrete_sep_instrument_exact
#print axioms AntisymLoccFidelityGap.EndToEndBridges.concrete_two_way_locc_povm_complete
#print axioms AntisymLoccFidelityGap.EndToEndBridges.concrete_sep_locc_expected_entropy_bound

-- Section 3: Exact 2^n-sector tensor Werner PT transform & first-principles Eqs. (5)-(6)
#print axioms AntisymLoccFidelityGap.EndToEndBridges.ptEval_add
#print axioms AntisymLoccFidelityGap.EndToEndBridges.ptEval_sub
#print axioms AntisymLoccFidelityGap.EndToEndBridges.ptEval_smul
#print axioms AntisymLoccFidelityGap.EndToEndBridges.ptEval_invPtEval
#print axioms AntisymLoccFidelityGap.EndToEndBridges.ptEval_I_G_H
#print axioms AntisymLoccFidelityGap.EndToEndBridges.theorem3_eq5_from_2n_pt
#print axioms AntisymLoccFidelityGap.EndToEndBridges.theorem3_eq6_from_2n_pt
#print axioms AntisymLoccFidelityGap.EndToEndBridges.ratioPlusMinusProd_mul_G_allFalse
#print axioms AntisymLoccFidelityGap.EndToEndBridges.theorem3_eq6_AProd_bound

-- Section 4: Corollary 2 crossing equivalence & full 4-sector PT tail verification (zero `∨ True`)
#print axioms AntisymLoccFidelityGap.EndToEndBridges.twoCopyCrossing_eq_KThreshold
#print axioms AntisymLoccFidelityGap.EndToEndBridges.corollary2_tail_full_pt_verified

-- Section 5: Theorem 4 exact 2^n PT & Bell-factor lift, Lemma 5 global concavity & monotonicity, Master
#print axioms AntisymLoccFidelityGap.EndToEndBridges.theorem4_pt_exact_all_sectors
#print axioms AntisymLoccFidelityGap.EndToEndBridges.theorem4_bell_factor_lift
#print axioms AntisymLoccFidelityGap.EndToEndBridges.lemma5_global_piecewise_linear_concave
#print axioms AntisymLoccFidelityGap.EndToEndBridges.lemma5_s_strictly_increasing
#print axioms AntisymLoccFidelityGap.EndToEndBridges.antisym_locc_fidelity_gap_end_to_end_master
