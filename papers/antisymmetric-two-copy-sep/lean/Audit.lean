import AntisymTwoCopySep

/-!
# Axiom Audit for `AntisymTwoCopySep`

Verifies that every headline theorem in `AntisymTwoCopySep` depends exclusively on Lean 4's
standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`,
zero `admit`, zero `native_decide`, and zero custom axioms.
-/

-- Section 2 & 5: Polarized Minors, Lemma 1 (l:resource), and Lemma 2 (l:codes)
#print axioms AntisymTwoCopySep.polarizedMinor_diag_rank_ge_three_injective
#print axioms AntisymTwoCopySep.one_line_forbids_rank_ge_three
#print axioms AntisymTwoCopySep.polarizedMinor_diag2_kernel_iff
#print axioms AntisymTwoCopySep.traceless2_no_isotropic_plane
#print axioms AntisymTwoCopySep.det3_traceless_quad_coeff
#print axioms AntisymTwoCopySep.exterior_bottom_right_eq_zero
#print axioms AntisymTwoCopySep.mixed_adjugate_top_left
#print axioms AntisymTwoCopySep.exterior_col_eq_zero
#print axioms AntisymTwoCopySep.rank2_overlap_le_one
#print axioms AntisymTwoCopySep.unrestricted_swap_lower_bound
#print axioms AntisymTwoCopySep.unrestricted_overlap_le_two
#print axioms AntisymTwoCopySep.lemma_resource_bound

-- Sections 1, 3, 5, 6, 7, 8: Converse Bounds, Supporting-Line Yield, Superadditivity, One-Way LOCC
#print axioms AntisymTwoCopySep.ConverseBounds.branchCharge_nonneg
#print axioms AntisymTwoCopySep.ConverseBounds.global_charge_budget
#print axioms AntisymTwoCopySep.ConverseBounds.rank_two_converse_unequal
#print axioms AntisymTwoCopySep.ConverseBounds.rank_two_converse_equal
#print axioms AntisymTwoCopySep.ConverseBounds.rank_ge_three_converse_unequal
#print axioms AntisymTwoCopySep.ConverseBounds.rank_three_converse_unequal
#print axioms AntisymTwoCopySep.ConverseBounds.rank_four_converse_unequal
#print axioms AntisymTwoCopySep.ConverseBounds.supporting_line_cost_dominates_scored
#print axioms AntisymTwoCopySep.ConverseBounds.supporting_line_global_sum
#print axioms AntisymTwoCopySep.ConverseBounds.yield_bound_3_3
#print axioms AntisymTwoCopySep.ConverseBounds.yield_bound_3_4
#print axioms AntisymTwoCopySep.ConverseBounds.yield_bound_3_5
#print axioms AntisymTwoCopySep.ConverseBounds.yield_bound_general_B
#print axioms AntisymTwoCopySep.ConverseBounds.strict_superadditivity_B
#print axioms AntisymTwoCopySep.ConverseBounds.strict_superadditivity_equal
#print axioms AntisymTwoCopySep.ConverseBounds.strict_superadditivity_3_3
#print axioms AntisymTwoCopySep.ConverseBounds.strict_superadditivity_3_4
#print axioms AntisymTwoCopySep.ConverseBounds.strict_superadditivity_3_5
#print axioms AntisymTwoCopySep.ConverseBounds.yield_converse_d2_e
#print axioms AntisymTwoCopySep.ConverseBounds.one_way_locc_monogamy_bound

-- Sections 4, 5, 6: Explicit Protocols & Achievability (Theorems 1–3)
#print axioms AntisymTwoCopySep.ExplicitProtocols.covariantFailure_sectorValues
#print axioms AntisymTwoCopySep.ExplicitProtocols.covariantFailure_unequal_expectations
#print axioms AntisymTwoCopySep.ExplicitProtocols.heterogeneous_prob_formula
#print axioms AntisymTwoCopySep.ExplicitProtocols.rank_two_unequal_branch1
#print axioms AntisymTwoCopySep.ExplicitProtocols.rank_two_unequal_branch2
#print axioms AntisymTwoCopySep.ExplicitProtocols.rank_two_unequal_branch3
#print axioms AntisymTwoCopySep.ExplicitProtocols.bell_q1_feasible
#print axioms AntisymTwoCopySep.ExplicitProtocols.bell_attain_3_4
#print axioms AntisymTwoCopySep.ExplicitProtocols.bell_attain_3_5
#print axioms AntisymTwoCopySep.ExplicitProtocols.rank_three_achievability_unequal
#print axioms AntisymTwoCopySep.ExplicitProtocols.qutrit_optimal_two_rank_instrument

-- Section 7: Arbitrary Pure Targets at Equal Dimensions (Theorem 4, eqs. (16)–(18))
#print axioms AntisymTwoCopySep.AllPureTargets.rearrangement_two
#print axioms AntisymTwoCopySep.AllPureTargets.reciprocal_pair_am_gm
#print axioms AntisymTwoCopySep.AllPureTargets.reciprocal_pair_four_bound
#print axioms AntisymTwoCopySep.AllPureTargets.allpure_reduce_x_le_p
#print axioms AntisymTwoCopySep.AllPureTargets.allpure_converse_six_bounds
#print axioms AntisymTwoCopySep.AllPureTargets.allpure_x_from_six_bounds
#print axioms AntisymTwoCopySep.AllPureTargets.allpure_instrument_feasible
#print axioms AntisymTwoCopySep.AllPureTargets.allpure_uniform_rank3_value
#print axioms AntisymTwoCopySep.AllPureTargets.allpure_uniform_rank4_value

-- End-to-End Concrete Matrix, 4×4 J-Involution, Protocol & Monogamy Bridges
#print axioms AntisymTwoCopySep.EndToEndBridges.leftGramTrace_eq_sq_sum
#print axioms AntisymTwoCopySep.EndToEndBridges.rightGramTrace_eq_sq_sum
#print axioms AntisymTwoCopySep.EndToEndBridges.matInner_sq_le_frobSq
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_swap_overlap_identity
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_unrestricted_overlap_le_two
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_diag_swap_lower_bound
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_diag_branchCharge_nonneg
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_kraus_instrument_charge_budget
#print axioms AntisymTwoCopySep.EndToEndBridges.J4_sq
#print axioms AntisymTwoCopySep.EndToEndBridges.mat4Tr_J4_conj
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_J4_diag_conj_trace
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_J4_diag_conj_trace_ge_four
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_J4_weighted_am_gm
#print axioms AntisymTwoCopySep.EndToEndBridges.allpure_j_extreme_convex_realization
#print axioms AntisymTwoCopySep.EndToEndBridges.axis_filter_virtual_coords
#print axioms AntisymTwoCopySep.EndToEndBridges.opposite_corner_virtual_coords
#print axioms AntisymTwoCopySep.EndToEndBridges.rank3_omitted_corner_virtual_coords
#print axioms AntisymTwoCopySep.EndToEndBridges.unequal_covariant_failure_sector_values
#print axioms AntisymTwoCopySep.EndToEndBridges.unequal_covariant_failure_sector_nonneg
#print axioms AntisymTwoCopySep.EndToEndBridges.Lstar_le_one
#print axioms AntisymTwoCopySep.EndToEndBridges.d2_e_concrete_leaf_yield_converse
#print axioms AntisymTwoCopySep.EndToEndBridges.concrete_one_way_locc_indicator_monogamy
#print axioms AntisymTwoCopySep.EndToEndBridges.master_concrete_matrix_converse
#print axioms AntisymTwoCopySep.EndToEndBridges.master_concrete_equal_dim_allpure_bridge
#print axioms AntisymTwoCopySep.EndToEndBridges.master_concrete_unequal_and_monogamy_bridge
