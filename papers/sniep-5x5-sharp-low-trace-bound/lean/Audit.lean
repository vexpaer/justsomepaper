import Sniep5SharpBound

-- =============================================================================
-- Formal Axiom Audit for Sniep5SharpBound
-- Every domain theorem must depend ONLY on standard Lean 4 axioms:
--   [propext, Classical.choice, Quot.sound] (or a subset thereof).
-- Zero sorryAx, zero Lean.ofReduceBool (native_decide), zero custom axioms.
-- =============================================================================

-- Section 2: Extremal Family A*(S) & Quadratic Boundary Q(t, S) (Prop. 2.1 & Thm. 1.1)
#print axioms Sniep5SharpBound.ExtremalFamily.QpolyHom_eq_scale
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_at_S
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_at_S_neg
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_at_half
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_at_upper
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_strictMono_nonneg
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_root_unique
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_le_zero_iff_le_root
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_eq_golden_shift
#print axioms Sniep5SharpBound.ExtremalFamily.prop_extremal_bounds
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_discriminant
#print axioms Sniep5SharpBound.ExtremalFamily.Qpoly_strict_improvement_jks
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_symm
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_nonneg
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_tr
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_charpoly_general
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_charpoly_identity
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_spectrum_exact
#print axioms Sniep5SharpBound.ExtremalFamily.A_star_eigenvalue_order

-- Section 3: Support Reduction to C₅ & Kernel 1024-Graph Classification (Lemmas 3.1–3.2, Thm. 3.3)
#print axioms Sniep5SharpBound.SupportReduction.block3_second_eig_le_trace
#print axioms Sniep5SharpBound.SupportReduction.lemma_irred_block_4_1
#print axioms Sniep5SharpBound.SupportReduction.lemma_irred_block_3_2
#print axioms Sniep5SharpBound.SupportReduction.lemma_irred_lambda4_strict
#print axioms Sniep5SharpBound.SupportReduction.lemma_kkt_licq
#print axioms Sniep5SharpBound.SupportReduction.lemma_kkt_alpha_zero_beta_pos
#print axioms Sniep5SharpBound.SupportReduction.graph5_exhaustive_classification
#print axioms Sniep5SharpBound.SupportReduction.graph5_complement_duality
#print axioms Sniep5SharpBound.SupportReduction.graph5_exact_census
#print axioms Sniep5SharpBound.SupportReduction.lemma_leaf_interlacing_bound
#print axioms Sniep5SharpBound.SupportReduction.det4_P5_submatrix_pos
#print axioms Sniep5SharpBound.SupportReduction.det3_C5_submatrix_pos

-- Section 4: Self-Polar Pentagram, Schur-Complement Strict Convexity & Thm. 1.1 Closure
#print axioms Sniep5SharpBound.PentagramConvexity.gtFun_zero
#print axioms Sniep5SharpBound.PentagramConvexity.gtFun_bounds
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_pentagram_norm
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_pentagram_cos_sq
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_pentagram_det_recursion
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_pentagram_sign_lock
#print axioms Sniep5SharpBound.PentagramConvexity.hDeriv1_pos
#print axioms Sniep5SharpBound.PentagramConvexity.hDeriv2_pos
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_convex_h_ratio_exact
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_convex_schur_ineq
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_convex_hessian_pd
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_simplex_vertex_max
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_trig_algebraic_factorization
#print axioms Sniep5SharpBound.PentagramConvexity.lemma_cos_ineq_iff_Qpoly_le_zero
#print axioms Sniep5SharpBound.PentagramConvexity.theorem_main_sniep5_closure

-- End-to-End Matrix, Spectral, Graph-Subgraph, Pentagram & Rigidity Bridges (Sections 2–4)
#print axioms Sniep5SharpBound.EndToEndBridges.A_eps_trace_and_shift
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_S0_spector_limit_closure
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_kkt_licq_full_5x5
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_kkt_M_eigenaction_and_commute
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_kkt_alpha_zero_comp2_impossible
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_kkt_alpha_zero_comp3_impossible
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_kkt_M_irreducible_of_alpha_pos
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_bipartite_weyl_bound
#print axioms Sniep5SharpBound.EndToEndBridges.graph5_proper_connected_subgraph_of_C5_is_P5
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_P5_kernel_dim_le_1
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_P5_contradicts_two_orth_nullvecs
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_C5_kernel_zero_of_04
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_C5_contradicts_three_orth_nullvecs
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_C5_forces_mu2_mu3_pos
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_pentagram_from_kkt_eigenvectors
#print axioms Sniep5SharpBound.EndToEndBridges.lemma_pentagram_winding_angle_sum_2pi
#print axioms Sniep5SharpBound.EndToEndBridges.gtFun_strictMono_t
#print axioms Sniep5SharpBound.EndToEndBridges.gtFun_strictAnti_x
#print axioms Sniep5SharpBound.EndToEndBridges.theorem_equality_rigidity_diagonal
