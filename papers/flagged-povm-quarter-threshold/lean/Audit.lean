import FlaggedPOVM

/-!
# Axiom Audit for `FlaggedPOVM`

Checks that every main theorem and core lemma uses only standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorryAx`,
and zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`).
-/

-- Operator model, elementary 1/d protocol & state discrimination
#print axioms FlaggedPOVM.OperatorSpace.depolarize_isPOVM
#print axioms FlaggedPOVM.OperatorSpace.depolarize_commutes_merging
#print axioms FlaggedPOVM.OperatorSpace.elementary_inv_d_protocol
#print axioms FlaggedPOVM.OperatorSpace.elementary_inv_d_ge_1_15
#print axioms FlaggedPOVM.OperatorSpace.state_discrimination_consequence

-- Lemma 1 (Pooled repair, native-lower.tex §2)
#print axioms FlaggedPOVM.pooled_repair_lemma

-- Flagged lower bound calibration & 1/4 limit (paper.tex §2)
#print axioms FlaggedPOVM.flagMix_div_m_eq_noise_div_D
#print axioms FlaggedPOVM.flagSeparate_x_gt_vis
#print axioms FlaggedPOVM.flagged_lumped_calibration
#print axioms FlaggedPOVM.flagged_limit_quarter

-- Balanced subdivision, convexity, 2,977-case certificate, tail & asymptotic bounds (native-lower.tex §3–§4)
#print axioms FlaggedPOVM.params_mss_admissible
#print axioms FlaggedPOVM.local_condition_slack
#print axioms FlaggedPOVM.analytic_group_count_bound
#print axioms FlaggedPOVM.analytic_opt_identity
#print axioms FlaggedPOVM.gCost_taylor_bound_half
#print axioms FlaggedPOVM.balanced_rounding_bound
#print axioms FlaggedPOVM.Gk_affine_of_endpoints
#print axioms FlaggedPOVM.interm_pair_count
#print axioms FlaggedPOVM.checkAllInterm_true
#print axioms FlaggedPOVM.interm_2977_cert
#print axioms FlaggedPOVM.interm_attained_17_41
#print axioms FlaggedPOVM.tail_balanced_cost_bound
#print axioms FlaggedPOVM.tail_inv_vis_lt_15
#print axioms FlaggedPOVM.asymptotic_Gk_bound
#print axioms FlaggedPOVM.asymptotic_inv_vis_eq

-- Deterministic algebraic core of the Gaussian obstruction (paper.tex §3–§4)
#print axioms FlaggedPOVM.gSqrt_strict_mono
#print axioms FlaggedPOVM.gSqrt_tangent_at_one
#print axioms FlaggedPOVM.gSqrt_jensen_at_one
#print axioms FlaggedPOVM.expected_signal_and_leakage
#print axioms FlaggedPOVM.unrestricted_limsup_quarter_reduction

-- Diffuse Gaussian exact visibility v*(γ) & finite-aspect repair (gaussian-aspect.tex v1.2.0 §1–§4)
#print axioms FlaggedPOVM.frob_dist_identity
#print axioms FlaggedPOVM.singular_clipping_lower_bound
#print axioms FlaggedPOVM.singular_clipping_attained
#print axioms FlaggedPOVM.singular_clipping_sum_lower_bound
#print axioms FlaggedPOVM.budget_leakage_le_ratio
#print axioms FlaggedPOVM.aspect_r_in_unit
#print axioms FlaggedPOVM.ell_r_sub_ell_one
#print axioms FlaggedPOVM.ell_r_strict_antitone
#print axioms FlaggedPOVM.perspective_scaling_le
#print axioms FlaggedPOVM.jensen_finite
#print axioms FlaggedPOVM.perspective_jensen_finite
#print axioms FlaggedPOVM.FiniteLaw.phi_eq_neg_tail
#print axioms FlaggedPOVM.FiniteLaw.phi_eq_U_B
#print axioms FlaggedPOVM.FiniteLaw.phi_at_B
#print axioms FlaggedPOVM.FiniteLaw.phi_supergradient
#print axioms FlaggedPOVM.FiniteLaw.phi_global_max_at_B
#print axioms FlaggedPOVM.FiniteLaw.U_sub_B_sq_nonneg
#print axioms FlaggedPOVM.FiniteLaw.phi_le_zero_below_half
#print axioms FlaggedPOVM.FiniteLaw.phi_unbounded_above_J
#print axioms FlaggedPOVM.FiniteLaw.U_sub_B_sq_mono
#print axioms FlaggedPOVM.FiniteLaw.B_and_U_mono_nonneg
#print axioms FlaggedPOVM.FiniteLaw.root_eq_unique
#print axioms FlaggedPOVM.FiniteLaw.upper_bound_from_lowercost
#print axioms FlaggedPOVM.deficient_mode_fraction_bound
#print axioms FlaggedPOVM.pi_bound_gives_J_sq_bounds
#print axioms FlaggedPOVM.finite_balance_core_and_flag
#print axioms FlaggedPOVM.small_flag_direct_sum_visibility
#print axioms FlaggedPOVM.repair_convex_mixture_identity
#print axioms FlaggedPOVM.inverse_depolarize_inv_d
#print axioms FlaggedPOVM.small_aspect_pi_cancellation
#print axioms FlaggedPOVM.beta_integral_half_two
#print axioms FlaggedPOVM.large_aspect_asym_constant
#print axioms FlaggedPOVM.min_le_affine_iff_outside_one_seventh_seven
#print axioms FlaggedPOVM.finite_dim_balance_identity
