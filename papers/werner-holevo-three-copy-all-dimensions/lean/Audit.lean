import WHTensorNorm

/-!
# Axiom & Soundness Audit for `WHTensorNorm`

Verifies that every headline theorem across all 10 modules depends exclusively on
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all.
-/

-- S3 group, exact orbit counts, local test matrices, and convolution spectrum
#print axioms WHTensorNorm.S3.mul_assoc
#print axioms WHTensorNorm.S3.conjugacy_class_sizes
#print axioms WHTensorNorm.S3.stdRep2x_hom
#print axioms WHTensorNorm.S3.stdRep2x_trace
#print axioms WHTensorNorm.S3.partialTransposeLocal_s12_symm
#print axioms WHTensorNorm.S3.orbit_count_n3
#print axioms WHTensorNorm.S3.orbit_count_n4
#print axioms WHTensorNorm.S3.orbit_count_n5
#print axioms WHTensorNorm.S3.orbit_count_n6
#print axioms WHTensorNorm.S3.orbit_count_n7
#print axioms WHTensorNorm.S3.orbit_count_n8
#print axioms WHTensorNorm.S3.symmetry_group_orders
#print axioms WHTensorNorm.S3.seven_copy_matching_count
#print axioms WHTensorNorm.S3.convL_symm
#print axioms WHTensorNorm.S3.convL_on_triv
#print axioms WHTensorNorm.S3.convL_on_sgn
#print axioms WHTensorNorm.S3.convL_on_std

-- Channel equivalence, two-copy exact proof, paired bounds, and Theorems 1–7 evaluations
#print axioms WHTensorNorm.two_copy_upper_bound
#print axioms WHTensorNorm.two_copy_attainment
#print axioms WHTensorNorm.hsepPaired_at_d2
#print axioms WHTensorNorm.paramY_bounds
#print axioms WHTensorNorm.dim_from_paramY
#print axioms WHTensorNorm.paramG_add_one
#print axioms WHTensorNorm.inv_paramG_add_one
#print axioms WHTensorNorm.inv_paramG_add_one_pow
#print axioms WHTensorNorm.nuInf_n3
#print axioms WHTensorNorm.nuInf_n4
#print axioms WHTensorNorm.nuInf_n5
#print axioms WHTensorNorm.nuInf_n6
#print axioms WHTensorNorm.nuInf_n7
#print axioms WHTensorNorm.nuInf_n8
#print axioms WHTensorNorm.seven_copy_d4_d5_values
#print axioms WHTensorNorm.seven_copy_sup_and_gap

-- Bernstein certificates, PSD trace pairing, congruence, and Eqs. (3)–(7) reduction
#print axioms WHTensorNorm.bernsteinBasis_nonneg
#print axioms WHTensorNorm.matTraceProd_rankOne_nonneg
#print axioms WHTensorNorm.matTraceProd_psd_conic_nonneg
#print axioms WHTensorNorm.isPSD_bernstein_combo
#print axioms WHTensorNorm.isPSD_congruence
#print axioms WHTensorNorm.certificate_upper_bound
#print axioms WHTensorNorm.cert_rhs_matches_hsepPaired
#print axioms WHTensorNorm.cert_rhs_n7_limit_at_y0
#print axioms WHTensorNorm.certificate_block_and_node_counts

-- Theorem 6 sharp seven-copy tail continuation
#print axioms WHTensorNorm.convL_eigenvalues_strictly_pos
#print axioms WHTensorNorm.neumann_inf_norm_bound
#print axioms WHTensorNorm.quadForm_perturbation_lower_bound
#print axioms WHTensorNorm.perturbed_gram_preserves_margin
#print axioms WHTensorNorm.seven_copy_tail_y_interval
#print axioms WHTensorNorm.theorem6_seven_copy_tail_assembly

-- §9 bipartite-source network bound and §10 distributed concurrence inequalities
#print axioms WHTensorNorm.purity_lower_bound
#print axioms WHTensorNorm.subsystem_antisym_margin_bound
#print axioms WHTensorNorm.bipartite_network_product_bound
#print axioms WHTensorNorm.concurrence_n4_bloch_inequality
#print axioms WHTensorNorm.concurrence_n6_bloch_inequality
#print axioms WHTensorNorm.concurrence_n8_bloch_inequality

-- §11–§27, §30: Higher-power norms (n = 9..18), one-site transfer, complementary PT lift,
-- local Hessian, and optimizer rigidity moments
#print axioms WHTensorNorm.nuInf_general_paired
#print axioms WHTensorNorm.nuInf_n9
#print axioms WHTensorNorm.nuInf_n10
#print axioms WHTensorNorm.nuInf_n11
#print axioms WHTensorNorm.nuInf_n12
#print axioms WHTensorNorm.nuInf_n13
#print axioms WHTensorNorm.nuInf_n14
#print axioms WHTensorNorm.nuInf_n15
#print axioms WHTensorNorm.nuInf_n16
#print axioms WHTensorNorm.nuInf_n17
#print axioms WHTensorNorm.nuInf_n18
#print axioms WHTensorNorm.hsepPaired_lt_dim_free_limit
#print axioms WHTensorNorm.one_site_cauchy_schwarz_bound
#print axioms WHTensorNorm.odd_to_even_paired_transfer
#print axioms WHTensorNorm.one_site_transfer_nuInf
#print axioms WHTensorNorm.odd_to_even_all_powers
#print axioms WHTensorNorm.complementary_lift_identities
#print axioms WHTensorNorm.alice_pt_cone_iff
#print axioms WHTensorNorm.hessian_two_r_add_q
#print axioms WHTensorNorm.hessian_higher_sector_strict_neg
#print axioms WHTensorNorm.projective_remainder_bound
#print axioms WHTensorNorm.moment_nonneg_decomposition
#print axioms WHTensorNorm.density_moment_inequality
#print axioms WHTensorNorm.density_moment_equality_iff
#print axioms WHTensorNorm.even_power_marginal_cubic_cap

-- §28, §31, §33–§36: Forest & cycle concurrence, copying trees, two-replica MacWilliams/shadow
-- barrier, copied-pair removal, pendant deletion, and weighted cycles
#print axioms WHTensorNorm.forest_concurrence_bound
#print axioms WHTensorNorm.even_cycle_transfer_power
#print axioms WHTensorNorm.even_cycle_transfer_trace
#print axioms WHTensorNorm.even_cycle_concurrence_bound
#print axioms WHTensorNorm.copying_tree_odd_odd_projector_bound
#print axioms WHTensorNorm.copying_tree_all_copy_bound
#print axioms WHTensorNorm.copying_tree_strict_odd_deficit
#print axioms WHTensorNorm.bernoulli_ineq_orderedField
#print axioms WHTensorNorm.macwilliams_shadow_bounds
#print axioms WHTensorNorm.macwilliams_four_copy_gap_identity
#print axioms WHTensorNorm.macwilliams_four_copy_strict_separation
#print axioms WHTensorNorm.macwilliams_four_copy_tight_at_d3
#print axioms WHTensorNorm.approx_copied_pair_amplification
#print axioms WHTensorNorm.pendant_deletion_identities
#print axioms WHTensorNorm.pendant_uniform_deficit_bounds
#print axioms WHTensorNorm.weighted_cycle_single_tester_bound

-- v1.17.0: Entangled marginal support flags, Scott–Weyl AME strict suboptimality,
-- AME(15,3) support-flag & quantitative neighborhood, and graph-tester mixed-center stars
#print axioms WHTensorNorm.evenCut_small_exact_ratios
#print axioms WHTensorNorm.evenCut_odd_strict_all
#print axioms WHTensorNorm.evenCut_even_strict_all
#print axioms WHTensorNorm.evenCut_strict_all_n_ge_4
#print axioms WHTensorNorm.evenCut_n3_strict_d_gt_5
#print axioms WHTensorNorm.altBinomSum_eq_zero
#print axioms WHTensorNorm.scottWeylSum_even
#print axioms WHTensorNorm.scottWeylSum_odd
#print axioms WHTensorNorm.scott_even_length_bound
#print axioms WHTensorNorm.scott_odd_length_bound
#print axioms WHTensorNorm.summation_by_parts_range
#print axioms WHTensorNorm.summation_by_parts_upper_bound
#print axioms WHTensorNorm.ame_d4_all_scott_lengths_le_two_thirds
#print axioms WHTensorNorm.ame_d3_non_exceptional_lengths_lt_one
#print axioms WHTensorNorm.ame_d3_shadow_obstructions
#print axioms WHTensorNorm.ame_n15_d3_exact_prefixes
#print axioms WHTensorNorm.ame_n15_d3_support_flag_bound
#print axioms WHTensorNorm.ame_n15_d3_quantitative_neighborhood
#print axioms WHTensorNorm.graph_large_d_threshold_bound
#print axioms WHTensorNorm.two_lone_vertices_lt_one_edge
#print axioms WHTensorNorm.mixed_center_star_suboptimal_odd_L
#print axioms WHTensorNorm.mixed_center_star_suboptimal_even_L

-- v1.18.0: Nineteenth & twentieth powers, diagonal-completion rank bound,
-- conditional tester envelope, vertex-cover rigidity, and typical weighted graphs
#print axioms WHTensorNorm.nuInf_n19
#print axioms WHTensorNorm.nuInf_n20
#print axioms WHTensorNorm.dim_free_overlap_n19_n20
#print axioms WHTensorNorm.nineteen_to_twenty_transfer
#print axioms WHTensorNorm.nineteen_compact_certificate_params
#print axioms WHTensorNorm.hsepPaired_eq_graphRankBound
#print axioms WHTensorNorm.diag_completion_row_pair_count
#print axioms WHTensorNorm.diag_completion_rank_le_paired
#print axioms WHTensorNorm.diag_completion_rank_lt_paired
#print axioms WHTensorNorm.row_matroid_rank_bound
#print axioms WHTensorNorm.character_not_constant_on_punctured_field
#print axioms WHTensorNorm.conditional_envelope_cs_bound
#print axioms WHTensorNorm.vertex_cover_bipartite_le_paired
#print axioms WHTensorNorm.graphRankBound_mul
#print axioms WHTensorNorm.graphRankBound_isolated_site
#print axioms WHTensorNorm.uniform_graph_binomial_nat
#print axioms WHTensorNorm.typical_graph_rho_sq_identity
#print axioms WHTensorNorm.typical_graph_rho_sq_le_25_27
#print axioms WHTensorNorm.typical_graph_rho_sq_at_d3

-- v1.19.0–v1.20.0: Unequal-dimension 3-factor & 4-factor products, exact PPT relaxation,
-- and odd-to-even mixed trace-out transfer
#print axioms WHTensorNorm.choi_mixed3_equivalence
#print axioms WHTensorNorm.mixed3_paired_attainment
#print axioms WHTensorNorm.mixed3_qubit_singlet_contraction
#print axioms WHTensorNorm.hsepMixed3_at_b2
#print axioms WHTensorNorm.mixed3_param_relations
#print axioms WHTensorNorm.mixed3_logical_haar_and_lift
#print axioms WHTensorNorm.mixed3_conditioned_spectral_rescaled
#print axioms WHTensorNorm.mixed3_total_labels_216
#print axioms WHTensorNorm.mixed3_orbit_count_28
#print axioms WHTensorNorm.mixed3_cert_upper_bound_abstract
#print axioms WHTensorNorm.ppt_lp_weak_duality
#print axioms WHTensorNorm.ppt_chart2_optimal_and_gap
#print axioms WHTensorNorm.ppt_chart1_optimal_and_gap
#print axioms WHTensorNorm.theorem2_mixed3_ppt_exact_and_strict_gap
#print axioms WHTensorNorm.ppt_example_433
#print axioms WHTensorNorm.choi_mixed4_equivalence
#print axioms WHTensorNorm.symmetric_bilinear_polarization_bound
#print axioms WHTensorNorm.general_odd_to_even_mixed_transfer
#print axioms WHTensorNorm.mixed4_trace_out_transfer
#print axioms WHTensorNorm.mixed4_paired_attainment

-- v1.21.0: Maximizer rigidity (b >= 3 and d >= 3) and exact symplectic non-uniqueness (b = c = 2, d = 2)
#print axioms WHTensorNorm.mixed3_zero_locus_dichotomy
#print axioms WHTensorNorm.mixed3_pure_pure_strict_gap
#print axioms WHTensorNorm.mixed3_both_mixed_forcing
#print axioms WHTensorNorm.mixed3_strict_dim_exclusion
#print axioms WHTensorNorm.mixed3_rigidity_theorem
#print axioms WHTensorNorm.uniform_marginal_variance_identity
#print axioms WHTensorNorm.uniform_marginal_purity_iff
#print axioms WHTensorNorm.bilinear_polarization_equality_forcing
#print axioms WHTensorNorm.exterior_square_schmidt_rank_obstruction
#print axioms WHTensorNorm.mixed4_strict_pairing_dominance
#print axioms WHTensorNorm.mixed4_rigidity_theorem
#print axioms WHTensorNorm.sympJ2_skew
#print axioms WHTensorNorm.sympJ2_sq
#print axioms WHTensorNorm.sympGK_symmetric
#print axioms WHTensorNorm.sympGK_involution
#print axioms WHTensorNorm.sympGK_trace_zero
#print axioms WHTensorNorm.qubit_quadruple_slice_equality
#print axioms WHTensorNorm.qubit_quadruple_nonneg_equality_iff
#print axioms WHTensorNorm.mixed_nonuniqueness_symplectic_theorem

-- v1.22.0: Exact mixed five- and six-factor Werner–Holevo families & optimizer rigidity (mixed-five-six/)
#print axioms WHTensorNorm.choi_mixed5_equivalence
#print axioms WHTensorNorm.choi_mixed6_equivalence
#print axioms WHTensorNorm.mixed5_paired_attainment
#print axioms WHTensorNorm.mixed6_paired_attainment
#print axioms WHTensorNorm.mixed5_six_qubit_boundary
#print axioms WHTensorNorm.mixed5_total_labels_7776
#print axioms WHTensorNorm.mixed5_sorted_tuple_count_756
#print axioms WHTensorNorm.mixed5_orbit_count_144
#print axioms WHTensorNorm.mixed5_newton_spectral_rescaled
#print axioms WHTensorNorm.mixed5_cert_upper_bound_abstract
#print axioms WHTensorNorm.mixed5_inverse_gram_exact
#print axioms WHTensorNorm.localInvGramDenomY_pos
#print axioms WHTensorNorm.mixed5_benchmarks_independent
#print axioms WHTensorNorm.mixed5_m_matrix_positivity
#print axioms WHTensorNorm.mixed5_neumann_tail_certification
#print axioms WHTensorNorm.mixed5_all_dimensions_partition
#print axioms WHTensorNorm.mixed6_trace_out_transfer
#print axioms WHTensorNorm.mixed5_newton_zero_dichotomy
#print axioms WHTensorNorm.mixed5_uniform_no_transition_contradiction
#print axioms WHTensorNorm.mixed5_strict_dim_exclusion
#print axioms WHTensorNorm.mixed5_bell_subspace_dim_le_one
#print axioms WHTensorNorm.mixed5_rigidity_theorem
#print axioms WHTensorNorm.mixed6_identical_tester_rank_forcing
#print axioms WHTensorNorm.mixed6_rigidity_theorem
#print axioms WHTensorNorm.mixed5_six_qubit_recursive_equality

-- v1.23.0: Heterogeneous all-copy PPT scaling, three exact chambers & negativity tradeoff (mixed-ppt-heterogeneous/mixed-ppt-chambers.tex)
#print axioms WHTensorNorm.sum_cWeight_fMoment
#print axioms WHTensorNorm.sum_signed_cWeight_fMoment
#print axioms WHTensorNorm.B_wt_allMinus
#print axioms WHTensorNorm.sum_rVec_W
#print axioms WHTensorNorm.sum_rVec_fMoment
#print axioms WHTensorNorm.fMoment_allMinus
#print axioms WHTensorNorm.thm1_ppt_lower_bound
#print axioms WHTensorNorm.thm1_ppt_upper_bound_invQ
#print axioms WHTensorNorm.split_moment_bound
#print axioms WHTensorNorm.thm1_ppt_upper_bound_split
#print axioms WHTensorNorm.thm1_relative_error_algebraic
#print axioms WHTensorNorm.thm2_chamber1_primal
#print axioms WHTensorNorm.thm2_chamber1_V_unique
#print axioms WHTensorNorm.sum_aWeight_fMoment
#print axioms WHTensorNorm.sum_signed_aWeight_fMoment
#print axioms WHTensorNorm.cWeight_eq_K_set_mul_aWeight
#print axioms WHTensorNorm.chamber2_residual_weights_nonneg
#print axioms WHTensorNorm.thm2_chamber2_dual
#print axioms WHTensorNorm.thm2_chamber2_k2_identity
#print axioms WHTensorNorm.pow_nat_chamber2_gap
#print axioms WHTensorNorm.pow_nat_chamber3_gap
#print axioms WHTensorNorm.cor3_five_site_ppt_limit
#print axioms WHTensorNorm.cor3_chamber_union_D_ge_bd2
#print axioms WHTensorNorm.thm3_negativity_tradeoff_endpoint
#print axioms WHTensorNorm.thm3_negativity_upper_bound

-- v1.23.0–v1.24.0: Unequal 5/6 optima & qutrit fourth-site slice (unequal-five-six.tex & uniform-qutrit-fourth.tex)
#print axioms WHTensorNorm.UnequalQutritFourth.hSep5_qutrit_fourth
#print axioms WHTensorNorm.UnequalQutritFourth.hSep6_qutrit_fourth
#print axioms WHTensorNorm.UnequalQutritFourth.unequal5_example_9_5_3_2
#print axioms WHTensorNorm.UnequalQutritFourth.unequal6_example_6_5_4_3_2
#print axioms WHTensorNorm.UnequalQutritFourth.choi_norm_5_qutrit_fourth
#print axioms WHTensorNorm.UnequalQutritFourth.choi_norm_6_qutrit_fourth
#print axioms WHTensorNorm.UnequalQutritFourth.trace_out_six_factor_identity
#print axioms WHTensorNorm.UnequalQutritFourth.trace_out_six_factor_transfer
#print axioms WHTensorNorm.UnequalQutritFourth.qutrit_fourth_orbit_sum
#print axioms WHTensorNorm.UnequalQutritFourth.qutrit_fourth_orbit_count
#print axioms WHTensorNorm.UnequalQutritFourth.s3_pow5_cardinality
#print axioms WHTensorNorm.UnequalQutritFourth.pencil_t_eq
#print axioms WHTensorNorm.UnequalQutritFourth.pencil_site_factor_b
#print axioms WHTensorNorm.UnequalQutritFourth.pencil_rescaling_identity
#print axioms WHTensorNorm.UnequalQutritFourth.haar_spectral_probe_identity
#print axioms WHTensorNorm.UnequalQutritFourth.haar_spectral_probe_nonneg
#print axioms WHTensorNorm.UnequalQutritFourth.haar_spectral_probe_inf_nonneg
#print axioms WHTensorNorm.UnequalQutritFourth.preconditioned_linf_contraction
#print axioms WHTensorNorm.UnequalQutritFourth.preconditioned_positivity_of_margin
#print axioms WHTensorNorm.UnequalQutritFourth.qutrit_fourth_integer_coverage
#print axioms WHTensorNorm.UnequalQutritFourth.qutrit_fourth_tail_y_bound
#print axioms WHTensorNorm.UnequalQutritFourth.sep_ppt_ratio_d3
#print axioms WHTensorNorm.UnequalQutritFourth.sep_ppt_ratio_d4
#print axioms WHTensorNorm.UnequalQutritFourth.sep_ppt_ratio_d5
#print axioms WHTensorNorm.UnequalQutritFourth.sep_ppt_ratio_d6
#print axioms WHTensorNorm.UnequalQutritFourth.ppt_over_sep_qutrit_fourth_formula
#print axioms WHTensorNorm.UnequalQutritFourth.ppt_over_sep_qutrit_fourth_lt_limit
#print axioms WHTensorNorm.UnequalQutritFourth.ppt_over_sep_qutrit_fourth_strict_mono

-- v1.25.0, v1.27.0, v1.28.0: Uniform fourth-site slices d = 4, 5, 6 (mixed-fourth-ququart/, mixed-fourth-dimension-five/, mixed-fourth-dimension-six/)
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep5_general_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep6_general_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_5_general_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_6_general_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep5_ququart_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep6_ququart_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_5_ququart_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_6_ququart_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep5_dim5_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep6_dim5_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_5_dim5_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_6_dim5_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep5_dim6_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.hSep6_dim6_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_5_dim6_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.choi_norm_6_dim6_fourth
#print axioms WHTensorNorm.UniformFourthSlicesD456.siteWeightD_e
#print axioms WHTensorNorm.UniformFourthSlicesD456.pencil_rescaling_general
#print axioms WHTensorNorm.UniformFourthSlicesD456.pencil_rescaling_d4
#print axioms WHTensorNorm.UniformFourthSlicesD456.pencil_rescaling_d5
#print axioms WHTensorNorm.UniformFourthSlicesD456.pencil_rescaling_d6
#print axioms WHTensorNorm.UniformFourthSlicesD456.strict_linf_contraction_margin
#print axioms WHTensorNorm.UniformFourthSlicesD456.fsum_add_split
#print axioms WHTensorNorm.UniformFourthSlicesD456.four_row_annihilator_elimination
#print axioms WHTensorNorm.UniformFourthSlicesD456.ququart_fourth_integer_coverage
#print axioms WHTensorNorm.UniformFourthSlicesD456.ququart_tail_half_split
#print axioms WHTensorNorm.UniformFourthSlicesD456.dim5_fourth_integer_coverage
#print axioms WHTensorNorm.UniformFourthSlicesD456.dim6_fourth_integer_coverage
#print axioms WHTensorNorm.UniformFourthSlicesD456.dim6_tail_three_segments
#print axioms WHTensorNorm.UniformFourthSlicesD456.pptOverSepQuquart_den_pos
#print axioms WHTensorNorm.UniformFourthSlicesD456.ppt_over_sep_ququart_formula
#print axioms WHTensorNorm.UniformFourthSlicesD456.ppt_over_sep_ququart_lt_limit
#print axioms WHTensorNorm.UniformFourthSlicesD456.ppt_over_sep_ququart_strict_mono

-- v1.26.0: Unequal optimizer rigidity, rectangular Bell obstruction & f = 2 singlet-slice criterion (mixed-unequal-optimizer-rigidity/)
#print axioms WHTensorNorm.UnequalOptimizerRigidity.newton_probe_zero_dichotomy
#print axioms WHTensorNorm.UnequalOptimizerRigidity.newton_purity_dichotomy
#print axioms WHTensorNorm.UnequalOptimizerRigidity.newton_forbids_rank_two
#print axioms WHTensorNorm.UnequalOptimizerRigidity.minor2x2_rankOne_eq_zero
#print axioms WHTensorNorm.UnequalOptimizerRigidity.minor2x2_sum_two_rankOne
#print axioms WHTensorNorm.UnequalOptimizerRigidity.vec_proportional_of_all_2x2_zero
#print axioms WHTensorNorm.UnequalOptimizerRigidity.product_sum_criterion
#print axioms WHTensorNorm.UnequalOptimizerRigidity.product_subspace_common_factor
#print axioms WHTensorNorm.UnequalOptimizerRigidity.bell_subspace_polarization
#print axioms WHTensorNorm.UnequalOptimizerRigidity.bell_subspace_orthogonal_rowspaces
#print axioms WHTensorNorm.UnequalOptimizerRigidity.rectangular_bell_rank_two_projection
#print axioms WHTensorNorm.UnequalOptimizerRigidity.variance_double_sum_identity
#print axioms WHTensorNorm.UnequalOptimizerRigidity.trace_out_transfer_equality_iff
#print axioms WHTensorNorm.UnequalOptimizerRigidity.exterior_square_schmidt_rank_gt_one
#print axioms WHTensorNorm.UnequalOptimizerRigidity.exterior_square_schmidt_rank_two
#print axioms WHTensorNorm.UnequalOptimizerRigidity.singlet_unit_circle_cs_identity
#print axioms WHTensorNorm.UnequalOptimizerRigidity.singlet_slice_upper_bound_and_equality

-- v1.29.0–v1.32.0: Five PPT chambers, paired PPT atlas, qubit endpoint & sharp 5-factor gap 96/89
#print axioms WHTensorNorm.lp_strong_duality_certificate
#print axioms WHTensorNorm.pairOrbitL_det_eq_four
#print axioms WHTensorNorm.fiveR4_sub_fiveR3
#print axioms WHTensorNorm.x_sub_fiveR4
#print axioms WHTensorNorm.five_chamber_thresholds_ordered
#print axioms WHTensorNorm.five_chamber_weights_pos
#print axioms WHTensorNorm.five_chamber_boundary_continuity
#print axioms WHTensorNorm.five_chamber_concrete_9_9_3_3
#print axioms WHTensorNorm.atlasSwitchF_diag
#print axioms WHTensorNorm.atlasSwitchF_diag_pos
#print axioms WHTensorNorm.paired_atlas_domain_exhaustion
#print axioms WHTensorNorm.paired_atlas_finite_exception_count
#print axioms WHTensorNorm.qubitR3_sub_qubitR2
#print axioms WHTensorNorm.x_sub_qubitR3
#print axioms WHTensorNorm.qubit_endpoint_thresholds_and_weights
#print axioms WHTensorNorm.qubit_endpoint_finite_count
#print axioms WHTensorNorm.qubit_isotropic_constraints_nonneg
#print axioms WHTensorNorm.bb222_lp_exact_tail
#print axioms WHTensorNorm.bb222_lp_exact_mid
#print axioms WHTensorNorm.bb222_lp_exact_b3
#print axioms WHTensorNorm.sharp_five_factor_extremal_33222
#print axioms WHTensorNorm.cubic_tail_monotone
#print axioms WHTensorNorm.five_factor_all_case_bounds_gt_96_89

-- v1.33.0–v1.35.0: Bell thresholds, exact two-core atlas & uniform gap 27/25
#print axioms WHTensorNorm.single_site_pt_trace_norm
#print axioms WHTensorNorm.single_site_abs_pt_sector_trace
#print axioms WHTensorNorm.antisym_chamber_below_saturation
#print axioms WHTensorNorm.sharp_six_factor_extremal_332222
#print axioms WHTensorNorm.six_factor_all_case_bounds_gt_27_25
#print axioms WHTensorNorm.two_core_cv_lt_four_iff
#print axioms WHTensorNorm.two_core_ratio_33_exact
#print axioms WHTensorNorm.two_core_saturation_dominance
#print axioms WHTensorNorm.block_split_transfer_lemma
#print axioms WHTensorNorm.block_split_transfer_boundary
#print axioms WHTensorNorm.single_site_cauchy_schwarz_transfer
#print axioms WHTensorNorm.haar_rank_r_compression_transfer
#print axioms WHTensorNorm.uniform_gap_tail_monotone
#print axioms WHTensorNorm.qubit_padding_preserves_27_25

-- v1.36.0–v1.38.0: finite-d purity bounds, two-copy PPT barrier, small-dim exact rates & 14/15-site gap
#print axioms WHTensorNorm.csw_d_ge4_aux
#print axioms WHTensorNorm.cswABC_pos_and_order
#print axioms WHTensorNorm.cswMu_eq_AB_ratio
#print axioms WHTensorNorm.cswObj_in_row_cone
#print axioms WHTensorNorm.cswDualU_exact_and_linf
#print axioms WHTensorNorm.cswMu_strict_improvements
#print axioms WHTensorNorm.cswSignedS_barrier
#print axioms WHTensorNorm.multisite_row_cone_duality
#print axioms WHTensorNorm.cswMu_regime1_d_ge_11
#print axioms WHTensorNorm.regime1_tail_and_mid_bounds
#print axioms WHTensorNorm.nonqubit_product_le_nine_eighths
#print axioms WHTensorNorm.regime2_qutrit_rich_gap
#print axioms WHTensorNorm.cswInf_single_site_identities
#print axioms WHTensorNorm.cswInf_all_n_feasible_and_sandwich
#print axioms WHTensorNorm.cswFinite_primal_barrier
#print axioms WHTensorNorm.unbounded_tail_compression_mono
#print axioms WHTensorNorm.gap14_certificates
#print axioms WHTensorNorm.qutrit_column_convention_corrected
#print axioms WHTensorNorm.csw_trace_row_identity
#print axioms WHTensorNorm.small_dim_abs_certificates
#print axioms WHTensorNorm.small_dim_abs_comparator_optimal
#print axioms WHTensorNorm.small_dim_primal_witness_all_d
#print axioms WHTensorNorm.exact_relaxation_rates_d4_d5
#print axioms WHTensorNorm.gap15_certificates

-- v1.39.0: ExactPurityExponent
#print axioms WHTensorNorm.cswExpH_pos
#print axioms WHTensorNorm.exact_rate_upper_small_branch
#print axioms WHTensorNorm.exact_rate_upper_large_branch
#print axioms WHTensorNorm.lemma1_multisite_row_cone_upper
#print axioms WHTensorNorm.parity_witness_large_branch_all_d
#print axioms WHTensorNorm.parity_witness_four_term_tensor_lower
#print axioms WHTensorNorm.exact_rate_strict_improvements_and_values

-- End-to-End Finite-Dimensional Matrix & Operator Bridges
#print axioms WHTensorNorm.matTrace_mul_comm
#print axioms WHTensorNorm.bipTrace_kron
#print axioms WHTensorNorm.bipMul_kron
#print axioms WHTensorNorm.bipTrace_pt_mul_pt
#print axioms WHTensorNorm.bipSwap_sq
#print axioms WHTensorNorm.bipSwap_pt
#print axioms WHTensorNorm.bipOmega_sq
#print axioms WHTensorNorm.bipSymProj_add_antisymProj
#print axioms WHTensorNorm.bipSymProj_trace
#print axioms WHTensorNorm.bipAntisymProj_trace
#print axioms WHTensorNorm.bipSymProj_idem
#print axioms WHTensorNorm.bipAntisymProj_idem
#print axioms WHTensorNorm.bipSymProj_mul_antisymProj
#print axioms WHTensorNorm.whChannel_trace
#print axioms WHTensorNorm.whChannel_id
#print axioms WHTensorNorm.whChannel_trans
#print axioms WHTensorNorm.whChannel_covariant_orth
#print axioms WHTensorNorm.whChannel_choi_eq_antisymProj
#print axioms WHTensorNorm.whChannel_expectation_choi_bridge
#print axioms WHTensorNorm.whChannel_output_purity_exact
#print axioms WHTensorNorm.whChannel_single_copy_purity_bound_and_attainment
#print axioms WHTensorNorm.whChannel_single_copy_op_norm_attainment
#print axioms WHTensorNorm.whChannelHetero2_on_kron
#print axioms WHTensorNorm.whChannelHetero2_trace
#print axioms WHTensorNorm.bellState_trace
#print axioms WHTensorNorm.bellState_pure
#print axioms WHTensorNorm.whChannel2_bell_state_attainment
#print axioms WHTensorNorm.whChannelHetero2_bell_attainment
#print axioms WHTensorNorm.iso_projectors_orthogonal
#print axioms WHTensorNorm.werner_pt_spectral_decomposition
#print axioms WHTensorNorm.werner_holevo_end_to_end_operator_bridge
