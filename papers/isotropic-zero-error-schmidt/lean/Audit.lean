import IsotropicZeroErrorSchmidt

/-!
# Axiom & Soundness Audit (`Audit.lean`)

Verifies that every main theorem in `IsotropicZeroErrorSchmidt` depends strictly
on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`, or a subset /
axiom-free) with zero custom axioms, zero `sorryAx`, and zero `Lean.ofReduceBool`.
-/

-- Theorems 2, 3 & Corollary 4 (§2)
#print axioms IsotropicZeroErrorSchmidt.factorCapacity_eq_dF
#print axioms IsotropicZeroErrorSchmidt.isotropicSingletFraction_coherenceFromFidelity
#print axioms IsotropicZeroErrorSchmidt.coherenceFromFidelity_isotropicSingletFraction
#print axioms IsotropicZeroErrorSchmidt.tiltedProb_ge_r
#print axioms IsotropicZeroErrorSchmidt.tiltedProb_le_one
#print axioms IsotropicZeroErrorSchmidt.bernoulli_size_tilt_product_identity
#print axioms IsotropicZeroErrorSchmidt.imbalance_sum_zero
#print axioms IsotropicZeroErrorSchmidt.transport_imbalance_matching
#print axioms IsotropicZeroErrorSchmidt.transport_quotient_autocorrelation_exact
#print axioms IsotropicZeroErrorSchmidt.transport_shell_conservation
#print axioms IsotropicZeroErrorSchmidt.randomized_rounding_affine_invariance
#print axioms IsotropicZeroErrorSchmidt.overhead_support_lt_two_Q
#print axioms IsotropicZeroErrorSchmidt.ceil_lt_two_Q
#print axioms IsotropicZeroErrorSchmidt.equal_dim_divisible_threshold
#print axioms IsotropicZeroErrorSchmidt.common_base_divisible_threshold

-- Theorems 5, 6, 7 (§§3–5)
#print axioms IsotropicZeroErrorSchmidt.fsum_weighted_cauchy_schwarz
#print axioms IsotropicZeroErrorSchmidt.subsetSum_prod
#print axioms IsotropicZeroErrorSchmidt.deleted_vertex_gap_from_resolvent
#print axioms IsotropicZeroErrorSchmidt.deleted_vertex_full_fidelity_lt_one
#print axioms IsotropicZeroErrorSchmidt.full_threshold_necessity_core
#print axioms IsotropicZeroErrorSchmidt.full_threshold_fourier_norm_identity
#print axioms IsotropicZeroErrorSchmidt.full_threshold_boundary_seed_zero_at_origin
#print axioms IsotropicZeroErrorSchmidt.full_threshold_boundary_seed_pos_away_from_origin
#print axioms IsotropicZeroErrorSchmidt.full_threshold_identical_copy_formula
#print axioms IsotropicZeroErrorSchmidt.low_rank_moment_recovery
#print axioms IsotropicZeroErrorSchmidt.low_rank_feasibility_iff

-- Theorem 1 (§§1 & 6)
#print axioms IsotropicZeroErrorSchmidt.star3_eigenvector
#print axioms IsotropicZeroErrorSchmidt.star3_rayleigh_upper_bound
#print axioms IsotropicZeroErrorSchmidt.quarter_disk_cauchy_schwarz_iff
#print axioms IsotropicZeroErrorSchmidt.quarter_circle_seed_moments
#print axioms IsotropicZeroErrorSchmidt.two_qubit_identical_rank3_transition

-- Theorem 8 (§8)
#print axioms IsotropicZeroErrorSchmidt.three_copy_coherence_quartic_iff
#print axioms IsotropicZeroErrorSchmidt.three_copy_triangle_witness_exact
#print axioms IsotropicZeroErrorSchmidt.triangle_rayleigh_upper_bound
#print axioms IsotropicZeroErrorSchmidt.krawtchouk_seed_transform
#print axioms IsotropicZeroErrorSchmidt.three_copy_lower_endpoint_cert
#print axioms IsotropicZeroErrorSchmidt.three_copy_lower_endpoint_identities
#print axioms IsotropicZeroErrorSchmidt.pauli_layer_inequality_case1
#print axioms IsotropicZeroErrorSchmidt.pauli_layer_inequality_case2
#print axioms IsotropicZeroErrorSchmidt.three_copy_upper_endpoint_cert

-- Theorems 9, 10, 11 (§§9–11)
#print axioms IsotropicZeroErrorSchmidt.parity_sum_identity
#print axioms IsotropicZeroErrorSchmidt.parity_diff_identity
#print axioms IsotropicZeroErrorSchmidt.parity_hyperbola_identity
#print axioms IsotropicZeroErrorSchmidt.rank4_plane_mixture_conservation
#print axioms IsotropicZeroErrorSchmidt.dual_code_fourier_incidence
#print axioms IsotropicZeroErrorSchmidt.rank8_high_distance_contraction_int
#print axioms IsotropicZeroErrorSchmidt.rank16_high_distance_contraction_int
