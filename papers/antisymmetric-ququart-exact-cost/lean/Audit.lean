import AntisymExactCost

/-!
# Axiom Audit for `AntisymExactCost`

Verifies that every main theorem across v1.0.0–v1.10.0 depends strictly on standard
Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all,
with zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

-- v1.0.0 §2: Hodge-real basis, chiral Clifford relations & 1,296 Gram tensor entries
#print axioms AntisymExactCost.hodgeV_skew
#print axioms AntisymExactCost.hodgeV_orthonormal
#print axioms AntisymExactCost.hodgeV_chiral_clifford_left
#print axioms AntisymExactCost.hodgeV_chiral_clifford_right
#print axioms AntisymExactCost.ququart_gram_tensor_all_1296
#print axioms AntisymExactCost.ququart_gram_alpha_beta_gamma
#print axioms AntisymExactCost.ququart_nfold_purity

-- v1.0.0 Theorem 1 & §3: Signed Gram Theorem & Polarized Werner-Holevo
#print axioms AntisymExactCost.deficit_amgm_lower
#print axioms AntisymExactCost.deficit_amgm_attained
#print axioms AntisymExactCost.four_mul_le_sq_add
#print axioms AntisymExactCost.pair_sq_le_two_sum_sq
#print axioms AntisymExactCost.signed_gram_group_assembly
#print axioms AntisymExactCost.signed_gram_theorem_upper
#print axioms AntisymExactCost.signed_gram_theorem_attained
#print axioms AntisymExactCost.adjInvPrefixSum_eq_prefixCap_small
#print axioms AntisymExactCost.prefixCap_odd_diag
#print axioms AntisymExactCost.prefixCap_even_diag
#print axioms AntisymExactCost.polarized_wh_identities
#print axioms AntisymExactCost.polarized_wh_high_polarization

-- v1.1.0 & v1.2.0: Dimension-Five Lift & All-Dimensional Exact 1-Ebit Cost
#print axioms AntisymExactCost.reverse_triangle_sq_2d
#print axioms AntisymExactCost.pair_norm_triangle_sq
#print axioms AntisymExactCost.group_cross_margin_ge
#print axioms AntisymExactCost.signed_strengthening_d4
#print axioms AntisymExactCost.ratioR_sub_ratioR2
#print axioms AntisymExactCost.ratioR2_lt_ratioR
#print axioms AntisymExactCost.five_sub_ratioR2
#print axioms AntisymExactCost.ratioR_sub_five_halves
#print axioms AntisymExactCost.five_halves_lt_ratioR
#print axioms AntisymExactCost.ququint_exact_purity
#print axioms AntisymExactCost.thresholds_d6_to_d9_exact
#print axioms AntisymExactCost.rank_swap_convex_comb
#print axioms AntisymExactCost.rank_swap_intersection
#print axioms AntisymExactCost.rank_six_kappa_bounds
#print axioms AntisymExactCost.all_dim_self_complementary_purity
#print axioms AntisymExactCost.arbitrary_companion_d6_to_d17_cert
#print axioms AntisymExactCost.mixed_dim_product_purity

-- v1.3.0: Exponential Strong-Converse LOCC Irreversibility & Large-Dimension Limit
#print axioms AntisymExactCost.schmidt_truncation_cs
#print axioms AntisymExactCost.formation_overlap_sq_bound
#print axioms AntisymExactCost.partial_transpose_trace_norm_eq
#print axioms AntisymExactCost.strict_locc_threshold_separation
#print axioms AntisymExactCost.two_copy_bell_overlap
#print axioms AntisymExactCost.large_dim_inverse_overlap_limit
#print axioms AntisymExactCost.floor_rate_superadditive

-- v1.4.0: Minimum LOCC Cost Locus for Antisymmetric Support States
#print axioms AntisymExactCost.slaterConst_eq_zero_iff
#print axioms AntisymExactCost.slaterConst_pos
#print axioms AntisymExactCost.compressed_swap_d3_all_81
#print axioms AntisymExactCost.d3_min_four_thirds
#print axioms AntisymExactCost.d3_overlap_cap
#print axioms AntisymExactCost.d3_stability_bound
#print axioms AntisymExactCost.d4_pairwise_deficit_lower
#print axioms AntisymExactCost.d4_weighted_cs_3
#print axioms AntisymExactCost.d4_dominant_pair_deficit
#print axioms AntisymExactCost.d4_off_pair_imag_bound
#print axioms AntisymExactCost.d4_hodge_stability_bound
#print axioms AntisymExactCost.d5_haar_deficit_elimination
#print axioms AntisymExactCost.ratioR2_add_15_div_5_sub
#print axioms AntisymExactCost.transport_branches_pos
#print axioms AntisymExactCost.d_ge_6_transport_lower
#print axioms AntisymExactCost.d_ge_6_constant_bound
#print axioms AntisymExactCost.skew_svd_simple_wedge_overlap
#print axioms AntisymExactCost.tilted_test_complete_square
#print axioms AntisymExactCost.quantitative_cost_excess_opt
#print axioms AntisymExactCost.d4_hodge_scope_example

-- v1.5.0: Linear Stability of the Antisymmetric Werner Entanglement-Cost Endpoint
#print axioms AntisymExactCost.plateauRadius_pos
#print axioms AntisymExactCost.plateauRadius_lt_one
#print axioms AntisymExactCost.quartic_radical_coeff_bounds
#print axioms AntisymExactCost.quartic_young_ineq
#print axioms AntisymExactCost.plateau_weight_bound
#print axioms AntisymExactCost.exact_norm_plateau_bound
#print axioms AntisymExactCost.standalone_B_third_identity
#print axioms AntisymExactCost.standalone_B_third_bound
#print axioms AntisymExactCost.standalone_B_third_sharp
#print axioms AntisymExactCost.two_site_obstruction_threshold
#print axioms AntisymExactCost.two_site_obstruction_strict
#print axioms AntisymExactCost.arbitrary_companion_upper_order
#print axioms AntisymExactCost.spectral_test_domination
#print axioms AntisymExactCost.complex_interpolation_exponents

-- v1.6.0: Coherent Type Correction for the Entanglement Cost of Werner and Isotropic States
#print axioms AntisymExactCost.tile_and_correct_rate_bound
#print axioms AntisymExactCost.subadditive_unnormalized_entropy
#print axioms AntisymExactCost.convex_combination_lower_boundary
#print axioms AntisymExactCost.twirl_probability_conservation
#print axioms AntisymExactCost.zero_sum_shift_conservation
#print axioms AntisymExactCost.unimodal_one_step_tv
#print axioms AntisymExactCost.shift_telescoping_3_2_1
#print axioms AntisymExactCost.correlated_four_site_seed_moments
#print axioms AntisymExactCost.type_corrected_abort_tv_bound
#print axioms AntisymExactCost.werner_chord_construction
#print axioms AntisymExactCost.werner_endpoint_slope_sandwich
#print axioms AntisymExactCost.werner_tangent_nonadditivity
#print axioms AntisymExactCost.polar_block_amgm_single
#print axioms AntisymExactCost.polar_block_amgm_contraction
#print axioms AntisymExactCost.isotropic_one_site_seed_exact
#print axioms AntisymExactCost.isotropic_slope_strict_gap

-- v1.7.0: Entanglement of Formation Is Additive for Any Pair of Isotropic States
#print axioms AntisymExactCost.two_factor_polar_amgm
#print axioms AntisymExactCost.l2_sq_affine_minorant
#print axioms AntisymExactCost.weighted_marginal_affine_minorant
#print axioms AntisymExactCost.rearrangement_swap_gain
#print axioms AntisymExactCost.rearrangement_inequality_fin
#print axioms AntisymExactCost.rotation_345_identities
#print axioms AntisymExactCost.diagonal_conditional_fidelity_identity
#print axioms AntisymExactCost.two_isotropic_conditional_convex_bound
#print axioms AntisymExactCost.two_isotropic_formation_additivity
#print axioms AntisymExactCost.weighted_energy_rearrangement
#print axioms AntisymExactCost.two_factor_log_sobolev_tensorization
#print axioms AntisymExactCost.two_factor_log_sobolev_sharp_product

-- v1.8.0: Optimal One-Copy Qubit Extraction and Formation at the Isotropic and Werner Separability Thresholds
#print axioms AntisymExactCost.iso_compressed_raw_concurrence
#print axioms AntisymExactCost.iso_normalized_concurrence_le
#print axioms AntisymExactCost.werner_z_sq_lower
#print axioms AntisymExactCost.werner_compressed_raw_concurrence
#print axioms AntisymExactCost.werner_normalized_concurrence_le
#print axioms AntisymExactCost.convex_zero_chord_bound
#print axioms AntisymExactCost.extraction_completeness_sum
#print axioms AntisymExactCost.two_plane_attainment_weight
#print axioms AntisymExactCost.iso_threshold_exact_constants
#print axioms AntisymExactCost.fixed_copy_isotropic_coeff
#print axioms AntisymExactCost.fixed_copy_werner_coeff
#print axioms AntisymExactCost.werner_seed_antisym_excess

-- v1.9.0: An Exponential Strong Converse for Every Isotropic Entanglement Dilution Problem
#print axioms AntisymExactCost.supporting_line_defect_and_intercept
#print axioms AntisymExactCost.kpow_sub_factor
#print axioms AntisymExactCost.sym_monomial_pair_antitone
#print axioms AntisymExactCost.scalar_dirichlet_q2468
#print axioms AntisymExactCost.hypercontractive_derivative_bound
#print axioms AntisymExactCost.schmidt_test_witness_y
#print axioms AntisymExactCost.schmidt_test_exponent_negative
#print axioms AntisymExactCost.hyperbolic_exponent_stationary
#print axioms AntisymExactCost.bell_diagonal_concurrence_range
#print axioms AntisymExactCost.binary_test_trace_distance_lower

-- v1.10.0: Exponential Strong Converses for Entanglement Dilution under Orthogonal Local Twirls
#print axioms AntisymExactCost.interior_replacement_simplex
#print axioms AntisymExactCost.exponent_curve_identities
#print axioms AntisymExactCost.cauchy_strip_derivative_bound
#print axioms AntisymExactCost.orthogonal_test_exponent_universal
#print axioms AntisymExactCost.strong_superadditivity_linear_witness

-- End-to-End Matrix, General-Dimension Abel, Arbitrary-Dimension Clifford & 6-Wedge Convex-Roof Bridges
#print axioms AntisymExactCost.cmatTrace_mul_comm
#print axioms AntisymExactCost.cmatTrace_adjoint_mul_self
#print axioms AntisymExactCost.matGram_hermitian
#print axioms AntisymExactCost.matCCross_imag_zero
#print axioms AntisymExactCost.matPC_eq_double_sum
#print axioms AntisymExactCost.matPE_eq_double_sum
#print axioms AntisymExactCost.mat_pC_add_pE_sub_cCross
#print axioms AntisymExactCost.cmatTrace_parallelogram
#print axioms AntisymExactCost.phased_superposition_output_sq_avg
#print axioms AntisymExactCost.phased_superposition_input_trace_sq_avg
#print axioms AntisymExactCost.matQij_div_bound_of_phased_norm
#print axioms AntisymExactCost.signed_gram_eq3_from_matrices
#print axioms AntisymExactCost.adjInvPrefixSum_eq_prefixCap_all
#print axioms AntisymExactCost.abel_1d_decomp
#print axioms AntisymExactCost.abel_2d_domination
#print axioms AntisymExactCost.fsum_adjInv_prefix_eq_prefixCap
#print axioms AntisymExactCost.rect_prefix_cap_of_row_col_norm
#print axioms AntisymExactCost.fsum_groupSum
#print axioms AntisymExactCost.groupSum_sq_le_two_sum_sq
#print axioms AntisymExactCost.adjInv_weighted_le_groupSum_sq
#print axioms AntisymExactCost.signed_gram_theorem_v100_end_to_end
#print axioms AntisymExactCost.clifford_trace_single_zero
#print axioms AntisymExactCost.clifford_trace_pair
#print axioms AntisymExactCost.clifford_trace_four
#print axioms AntisymExactCost.clifford_boundary_channel_gram
#print axioms AntisymExactCost.stdWedge_skew
#print axioms AntisymExactCost.stdWedge_orthogonal
#print axioms AntisymExactCost.stdWedge_reduced_purity_exact
#print axioms AntisymExactCost.ququart_convex_roof_exact_cost
