/-
Audit.lean

Axiom audit script printing `#print axioms` for every headline theorem across
all modules of ERHCriticalLine. All theorems must depend strictly on the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) or be
axiom-free.
-/

import ERHCriticalLine

-- Section 1 & 2: Theorem 1.1 & Proposition 2.1
#print axioms ERHCriticalLine.FinGroup.center_quotient_iff_Nc_le
#print axioms ERHCriticalLine.FinGroup.ind_Nc_fixed_iff_HNc_invariant
#print axioms ERHCriticalLine.FinGroup.cm_core_ceiling_le_half
#print axioms ERHCriticalLine.FinGroup.cm_core_ceiling_eq_half_iff
#print axioms ERHCriticalLine.FinGroup.GaloisAction.galois_equivariance_B
#print axioms ERHCriticalLine.FinGroup.GaloisAction.forced_offdiag_nonzero
#print axioms ERHCriticalLine.FinGroup.GaloisAction.diagonal_B_implies_c_central
#print axioms ERHCriticalLine.FinGroup.GaloisAction.coupling_graph_contains_Nc_cosets
#print axioms ERHCriticalLine.d4_Nc_order_and_index
#print axioms ERHCriticalLine.s3_Nc_order_and_index

-- Section 3: Lemma 3.1, Bridge II, Lemma 3.2, Bridge IV, Table 2 & Corollary 1.3
#print axioms ERHCriticalLine.StarCommRing.lambda_star_schwarz_reflection
#print axioms ERHCriticalLine.StarCommRing.levinson_conrey_two_re_identity
#print axioms ERHCriticalLine.StarCommRing.bridge2_root_number_cancel
#print axioms ERHCriticalLine.StarCommRing.local_diag_cancel_u1_eq_v1
#print axioms ERHCriticalLine.StarCommRing.local_diag_cancel_u2_eq_v2
#print axioms ERHCriticalLine.StarCommRing.local_diag_k1_match
#print axioms ERHCriticalLine.local_diag_convergence_abscissa
#print axioms ERHCriticalLine.bridge4_mollifier_lengths
#print axioms ERHCriticalLine.cheb_Q_symmetry
#print axioms ERHCriticalLine.cheb_Q_zero_and_one
#print axioms ERHCriticalLine.table2_cheb_certificates_exact_half
#print axioms ERHCriticalLine.cor13_strictly_breaks_cm_ceiling
#print axioms ERHCriticalLine.cor13_D4_breaks_50_percent
#print axioms ERHCriticalLine.cor13_S3_breaks_third_ceiling
#print axioms ERHCriticalLine.cor13_dihedral_p_breaks_ceiling

-- Section 4: Lemma 4.1, Lemma 4.2, Proposition 4.3(c), Theorem 1.4 & Corollary 1.5
#print axioms ERHCriticalLine.two_parameter_rank_trace_ineq
#print axioms ERHCriticalLine.two_parameter_rank_trace_equality
#print axioms ERHCriticalLine.rank_trace_recovers_cauchy_schwarz
#print axioms ERHCriticalLine.cauchy_root_bound_gl3
#print axioms ERHCriticalLine.cauchy_root_bound_gl4
#print axioms ERHCriticalLine.prime_power_exponent_bound
#print axioms ERHCriticalLine.hypothesis_H_exponent_bound
#print axioms ERHCriticalLine.gl234_prime_power_exponents
#print axioms ERHCriticalLine.coeff_offline_pair_strict_margin
#print axioms ERHCriticalLine.gl_m_distinct_zero_proportion_core
#print axioms ERHCriticalLine.gl_m_distinct_zero_strict_asymptotic_bound
#print axioms ERHCriticalLine.taylor_terms_strictly_decreasing
#print axioms ERHCriticalLine.prop43c_R_star_certified_brackets
#print axioms ERHCriticalLine.theorem14_certified_gl1234_bounds
#print axioms ERHCriticalLine.cor15_certified_non_cm_dedekind_distinct

-- Section 5: Theorem 1.6 (a, b, c)
#print axioms ERHCriticalLine.theorem16a_exact_sharpness
#print axioms ERHCriticalLine.theorem16b_sylvester_levinson_bound
#print axioms ERHCriticalLine.theorem16b_certified_threshold_and_grc_crossing
#print axioms ERHCriticalLine.theorem16c_cauchy_schwarz_product_weil
#print axioms ERHCriticalLine.theorem16c_degree_weights_attain_equality
#print axioms ERHCriticalLine.theorem16c_certified_alpha2_jump

-- Section 6: Benchmarks (K_1 and K_{23})
#print axioms ERHCriticalLine.f0_fourier_expansion_exact
#print axioms ERHCriticalLine.f0_matches_dedekind_splitting
#print axioms ERHCriticalLine.f23_fourier_expansion_exact
#print axioms ERHCriticalLine.f23_matches_dedekind_splitting
#print axioms ERHCriticalLine.f23_hecke_multiplicativity_checks
