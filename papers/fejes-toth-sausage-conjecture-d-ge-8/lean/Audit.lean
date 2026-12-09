import FejesTothSausageD8

/-!
# Axiom Audit for Fejes Tóth's Sausage Conjecture (`d ≥ 8`)

Prints the exact axiom footprint of every core domain theorem across all modules.
Every theorem must depend strictly on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
-/

-- Section 2: Lemma 2.1 (Local Voronoi Reduction)
#print axioms FejesTothSausageD8.lemma_local_voronoi_reduction
#print axioms FejesTothSausageD8.lemma_local_voronoi_reduction_eq

-- Section 2: Lemma 2.2 (Near-Neighbor Localization & Gabriel Property)
#print axioms FejesTothSausageD8.lemma_near_neighbor_localization
#print axioms FejesTothSausageD8.theorem_voronoi_ball_eq_near
#print axioms FejesTothSausageD8.parallelogram_midpoint_identity
#print axioms FejesTothSausageD8.lemma_gabriel_midpoint
#print axioms FejesTothSausageD8.lemma_gabriel_midpoint_strict
#print axioms FejesTothSausageD8.lemma_amgm_cosine_sq_core
#print axioms FejesTothSausageD8.gram_circumradius_ineq
#print axioms FejesTothSausageD8.lemma_circumradius_lower_bound
#print axioms FejesTothSausageD8.lemma_angle_cos_sq_upper_bound

-- Section 3 & Section 7: Theorem 3.1 (Theorem B) & Analytic Threshold d ≥ 8 (Sharp at d = 5, 6, 7)
#print axioms FejesTothSausageD8.threshold_base_d8
#print axioms FejesTothSausageD8.threshold_base_d9
#print axioms FejesTothSausageD8.theorem_analytic_threshold_all_d_ge_8
#print axioms FejesTothSausageD8.theorem_threshold_sharp_d5_d6_d7
#print axioms FejesTothSausageD8.theorem_unimodal_min_at_endpoints
#print axioms FejesTothSausageD8.lemma_sin_sq_theta_min
#print axioms FejesTothSausageD8.lemma_left_endpoint_sq_identity
#print axioms FejesTothSausageD8.lemma_left_endpoint_ge_four_thirds
#print axioms FejesTothSausageD8.theorem_left_endpoint_strictly_above_ratio
#print axioms FejesTothSausageD8.theorem_B_near_neighbor_cap_bound

-- Section 4: Theorem 4.1 (Theorem CD — Moreau Wall-Free Exterior Lemma)
#print axioms FejesTothSausageD8.theorem_CD_wall_free_exterior

-- Section 5: Lemmas 5.1, 5.2 & Theorem 5.3 (Theorem E' & TP₂/MLR)
#print axioms FejesTothSausageD8.lemma_nearest_point_on_far_segment
#print axioms FejesTothSausageD8.lemma_telescoping_star_disjoint
#print axioms FejesTothSausageD8.lemma_telescoping_solid_angle_sum
#print axioms FejesTothSausageD8.lemma_inscribed_cylinder_ball_bound
#print axioms FejesTothSausageD8.lemma_cylinder_lower_bound
#print axioms FejesTothSausageD8.theorem_Eprime_ratio_equivalence
#print axioms FejesTothSausageD8.lemma_tp2_mlr_log_derivative_pos
#print axioms FejesTothSausageD8.theorem_mlr_implies_expectation_le

-- Section 6: Main Theorem 1.1 & Exact Equality Rigidity
#print axioms FejesTothSausageD8.theorem_local_sausage_bound_d_ge_8
#print axioms FejesTothSausageD8.theorem_main_sausage_d_ge_8
#print axioms FejesTothSausageD8.theorem_equality_collinear_equal_spacing
