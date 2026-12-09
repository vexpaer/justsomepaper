import WHTensorNorm

/-!
# Axiom & Soundness Audit for `WHTensorNorm`

Verifies that every headline theorem across all 8 modules depends exclusively on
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
