/-
  Audit.lean

  Axiom audit for BorceaP1: verifies that every key theorem across the library
  depends only on Lean 4's standard foundational axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`,
  zero `native_decide`, and zero custom axioms.
-/

import BorceaP1

#print axioms BorceaP1.fsum_cauchy_schwarz
#print axioms BorceaP1.am_gm_fprod
#print axioms BorceaP1.OrderedFieldWithSqrt.sqrt_lower_bound
#print axioms BorceaP1.mean_dev_le_quad_var
#print axioms BorceaP1.mean_dev_le_max_dev
#print axioms BorceaP1.malamud_pereira_L1_majorization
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
#print axioms BorceaP1.NormConfig.thm52_imag_second_moment
#print axioms BorceaP1.NormConfig.thm52_real_c2_mu2
#print axioms BorceaP1.NormConfig.thm53_projected_root_sum
#print axioms BorceaP1.NormConfig.thm53_excess_sum_nonneg
#print axioms BorceaP1.cPlus_le_tiny
#print axioms BorceaP1.cPlus_le_small
#print axioms BorceaP1.thm54_case3_alpha_over_r1
#print axioms BorceaP1.thm54_case3_Z1_lower
#print axioms BorceaP1.thm54_case1a_alpha_ge
#print axioms BorceaP1.thm54_case2_rho_ge
#print axioms BorceaP1.twelve_strip_zero_gap_cover
#print axioms BorceaP1.four_regime_exhaustive_partition
#print axioms BorceaP1.main_theorem_no_norm_config
#print axioms BorceaP1.corollary_p1_implies_p2_and_sendov
