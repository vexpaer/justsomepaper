import AlonDefant

-- Main Theorems (Paper Theorem 1 & Section 7)
#print axioms AlonDefant.alon_defant_conjecture_1_2
#print axioms AlonDefant.strict_replacement
#print axioms AlonDefant.vertex_deletion_robustness

-- End-to-End Concrete Graph-Level Bridges (Domination Chain, Triple Equality, Lonely/Social Partition, Slab Witness)
#print axioms AlonDefant.allVertices_nodup
#print axioms AlonDefant.mem_allVertices
#print axioms AlonDefant.isMinimalDominating_of_isMaximalIndependent
#print axioms AlonDefant.isIrredundant_of_isMinimalDominating
#print axioms AlonDefant.exists_maximal_independent_superset
#print axioms AlonDefant.alphaNumber_le_upperDominationNumber
#print axioms AlonDefant.upperDominationNumber_le_upperIrredundanceNumber
#print axioms AlonDefant.alon_defant_triple_equality
#print axioms AlonDefant.strict_replacement_lt_alphaNumber
#print axioms AlonDefant.maximum_irredundant_isIndependent
#print axioms AlonDefant.maximum_minimal_dominating_isIndependent
#print axioms AlonDefant.lonelyPart_isIndependent
#print axioms AlonDefant.lonely_social_partition_length
#print axioms AlonDefant.social_has_external_private_neighbor
#print axioms AlonDefant.social_external_private_neighbors_distinct
#print axioms AlonDefant.socialPart_le_complement_length
#print axioms AlonDefant.socialPart_add_length_le_allVertices
#print axioms AlonDefant.lonely_add_social_le_alphaNumber
#print axioms AlonDefant.slabVertices_isDominating
#print axioms AlonDefant.slabVertices_isMaximalIndependent
#print axioms AlonDefant.slabVertices_isMinimalDominating
#print axioms AlonDefant.alon_defant_end_to_end_graph_bridge

-- Core Supporting Lemmas (Paper Sections 2–4)
#print axioms AlonDefant.orthogonality_quotient_bound
#print axioms AlonDefant.rank_compress_le
#print axioms AlonDefant.exists_compressed_downset
#print axioms AlonDefant.exists_complete_downset_with_heavy
#print axioms AlonDefant.k3_x_k3_no_4_social

-- Exact Values & Mixed Open-Neighborhood Profile (Paper Sections 5–6 & mixed-profile.md)
#print axioms AlonDefant.ExactValuesAndProfile.volWeight_mul_costWeight_const
#print axioms AlonDefant.ExactValuesAndProfile.heavy_self_dual_upper_bound
#print axioms AlonDefant.ExactValuesAndProfile.heavyOptFamily_self_dual
#print axioms AlonDefant.ExactValuesAndProfile.heavyOptFamily_downset
#print axioms AlonDefant.ExactValuesAndProfile.heavy_exact_value_formula
#print axioms AlonDefant.ExactValuesAndProfile.prefix_dominates_any_subset_vol
#print axioms AlonDefant.ExactValuesAndProfile.prefix_dominates_any_subset_cost
#print axioms AlonDefant.ExactValuesAndProfile.ferrersDP_le_of_shape
#print axioms AlonDefant.ExactValuesAndProfile.ferrersDP_exists_shape
#print axioms AlonDefant.ExactValuesAndProfile.approx_shape_additive_guarantee
#print axioms AlonDefant.ExactValuesAndProfile.mixed_witness_K21_cube_K3

-- Quantitative Stability (stability.tex, v1.2.0, Sections 2–6)
#print axioms AlonDefant.fiber_singleton_reversal_ratio
#print axioms AlonDefant.two_step_dirichlet_minorization
#print axioms AlonDefant.spectral_poincare_stability
#print axioms AlonDefant.social_vertex_bound_small_d
#print axioms AlonDefant.social_vertex_bound_large_d
#print axioms AlonDefant.lonely_vertex_mass_lower_bound
#print axioms AlonDefant.sharpness_deficit_factorization
#print axioms AlonDefant.sharpness_pos_of_light
#print axioms AlonDefant.dominant_deficit_decomposition
#print axioms AlonDefant.dominant_deficit_components_nonneg
#print axioms AlonDefant.heavy_margin_stability
#print axioms AlonDefant.heavy_margin_free_stability
#print axioms AlonDefant.gap_free_obstruction_counterexample
#print axioms AlonDefant.balanced_bipartite_weight_self_dual
#print axioms AlonDefant.balanced_bipartite_cross_dual_classification
