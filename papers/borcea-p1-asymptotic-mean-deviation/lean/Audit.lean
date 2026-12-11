/-
  Audit.lean

  Axiom audit for BorceaP1: verifies that every key theorem across the library
  depends only on Lean 4's standard foundational axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`,
  zero `native_decide`, and zero custom axioms.
-/

import BorceaP1

-- Core ordered-field, AM-GM, sqrt, and L1/L2/L∞ hierarchy
#print axioms BorceaP1.fsum_cauchy_schwarz
#print axioms BorceaP1.am_gm_fprod
#print axioms BorceaP1.OrderedFieldWithSqrt.sqrt_lower_bound
#print axioms BorceaP1.mean_dev_le_quad_var
#print axioms BorceaP1.mean_dev_le_max_dev
#print axioms BorceaP1.malamud_pereira_L1_majorization

-- Lemma 2.1(a/c/d/e), Theorem 29, Theorem 16b
#print axioms BorceaP1.NormConfig.lemma21a_rho_le_one
#print axioms BorceaP1.NormConfig.lemma21c_mean_reciprocal_bound
#print axioms BorceaP1.NormConfig.lemma21d_s_ge_inv_r1_plus_one_sq
#print axioms BorceaP1.NormConfig.lemma21d_s_le
#print axioms BorceaP1.NormConfig.theorem29_alpha_nonneg
#print axioms BorceaP1.NormConfig.theorem29_alpha_pos
#print axioms BorceaP1.NormConfig.theorem16b_one_sub_s_le
#print axioms BorceaP1.NormConfig.lemma21d_v_nonneg
#print axioms BorceaP1.NormConfig.lemma21e_prod_b_sub_z_le
#print axioms BorceaP1.NormConfig.lemma21e_prod_q_sq_le
#print axioms BorceaP1.NormConfig.lemma21e_algebraic_E7

-- Theorem 52 (imaginary second moment & Re(c² μ₂) lower bound)
#print axioms BorceaP1.NormConfig.thm52_imag_second_moment
#print axioms BorceaP1.NormConfig.thm52_real_c2_mu2

-- Theorem 41, Direct Second-Moment Bound (re2_dir), Theorem 16c-Corollary, Theorems 27 & 49
#print axioms BorceaP1.NormConfig.epsB_nonneg
#print axioms BorceaP1.NormConfig.epsB_le_two
#print axioms BorceaP1.NormConfig.thm41_re_cmu_lower
#print axioms BorceaP1.NormConfig.re2_dir_imag_sq_bound
#print axioms BorceaP1.NormConfig.re2_dir_real_c2_mu2_lower
#print axioms BorceaP1.NormConfig.thm16c_cor_re_cmu_lower
#print axioms BorceaP1.NormConfig.thm27_s_le
#print axioms BorceaP1.NormConfig.thm27_re_cmu_ge
#print axioms BorceaP1.NormConfig.thm27_cG_ge
#print axioms BorceaP1.NormConfig.thm49_error_budget

-- Theorem 53 & rational regime bounds
#print axioms BorceaP1.NormConfig.thm53_projected_root_sum
#print axioms BorceaP1.NormConfig.thm53_excess_sum_nonneg
#print axioms BorceaP1.cPlus_le_tiny
#print axioms BorceaP1.cPlus_le_small
#print axioms BorceaP1.thm54_case3_alpha_over_r1
#print axioms BorceaP1.thm54_case3_Z1_lower
#print axioms BorceaP1.thm54_case1a_alpha_ge
#print axioms BorceaP1.thm54_case2_rho_ge

-- Theorem 54 complex log-derivative W(t) & Case 1a-B / Case 2 closure
#print axioms BorceaP1.NormConfig.W_zero
#print axioms BorceaP1.NormConfig.absC_Gamma_le_Rsq
#print axioms BorceaP1.NormConfig.absC_W_sub_Z_le
#print axioms BorceaP1.NormConfig.absC_W1_sub_Wt_le
#print axioms BorceaP1.NormConfig.absC_W1_sub_Z_add_Gamma_le
#print axioms BorceaP1.NormConfig.absC_W1_sub_Z_add_Gamma_tiny
#print axioms BorceaP1.NormConfig.thm54_case1aB_absZ_le
#print axioms BorceaP1.NormConfig.thm54_case1aB_re_Gamma_le
#print axioms BorceaP1.NormConfig.thm54_case2_one_sub_s_le
#print axioms BorceaP1.NormConfig.thm54_case2_re_Gamma_ge
#print axioms BorceaP1.NormConfig.thm54_case2_im_Gamma_sq_le
#print axioms BorceaP1.NormConfig.thm54_case2_re_W1_ge
#print axioms BorceaP1.NormConfig.thm54_case2_W1_ge_half_Z

-- Master 12-strip / 4-regime assembly and Borcea p=1 -> p=2 & Sendov corollaries
#print axioms BorceaP1.twelve_strip_zero_gap_cover
#print axioms BorceaP1.four_regime_exhaustive_partition
#print axioms BorceaP1.main_theorem_no_norm_config
#print axioms BorceaP1.corollary_p1_implies_p2_and_sendov

-- End-to-end concrete polynomial, Gauss-Lucas, Walsh two-circle, Thm 49 & Case 1a-B bridges
#print axioms BorceaP1.NormConfig.polyEval_at_b_absC
#print axioms BorceaP1.NormConfig.derivFactorEval_at_a_absC
#print axioms BorceaP1.NormConfig.derivFactorEval_along_segment
#print axioms BorceaP1.NormConfig.absC_F_one_eq_ratio
#print axioms BorceaP1.NormConfig.poly_E7_ratio_sq_bound
#print axioms BorceaP1.gauss_lucas_halfplane_nonzero
#print axioms BorceaP1.mobius_disk_normSq_identity
#print axioms BorceaP1.mobius_disk_inversion_iff
#print axioms BorceaP1.walsh_two_circle_disk_containment
#print axioms BorceaP1.NormConfig.walsh_two_circle_forces_close_to_a
#print axioms BorceaP1.NormConfig.walsh_two_circle_all_crit_in_majority_disk
#print axioms BorceaP1.NormConfig.thm49_local_re_cmu_ge_413
#print axioms BorceaP1.NormConfig.thm54_case1aB_Z1_ge_265
#print axioms BorceaP1.NormConfig.borcea_end_to_end_polynomial_bridge
