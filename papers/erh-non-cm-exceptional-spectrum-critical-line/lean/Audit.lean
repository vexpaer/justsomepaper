import ExceptionalSpectrum

/-!
# Axiom Audit for `ExceptionalSpectrum`

Every `#print axioms` check below must report ONLY standard Lean 4 kernel axioms
(empty, or a subset of `[propext, Classical.choice, Quot.sound]`), with zero
`sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms ExceptionalSpectrum.barrier_hierarchy_KS
#print axioms ExceptionalSpectrum.parametric_barrier_hierarchy
#print axioms ExceptionalSpectrum.stage1_gap_closure_KS
#print axioms ExceptionalSpectrum.stage2_gap_closure_KS
#print axioms ExceptionalSpectrum.stage2_H0_cancellation
#print axioms ExceptionalSpectrum.stage2_case1_D_exp_neg
#print axioms ExceptionalSpectrum.stage2_case1_theta_monotone
#print axioms ExceptionalSpectrum.stage2_nu_clears_case2
#print axioms ExceptionalSpectrum.gelbart_jacquet_KS
#print axioms ExceptionalSpectrum.Q.cauchy_schwarz_aux
#print axioms ExceptionalSpectrum.taylor_monomial_factorization_nat
#print axioms ExceptionalSpectrum.levinsonQ_boundaries_and_symmetry
#print axioms ExceptionalSpectrum.published_certificates_well_conditioned
#print axioms ExceptionalSpectrum.stage1M22_Q_certified
#print axioms ExceptionalSpectrum.stage2M22_Q_certified
#print axioms ExceptionalSpectrum.stage2M26_Q_certified
#print axioms ExceptionalSpectrum.paper4_below_sylvester_threshold
#print axioms ExceptionalSpectrum.stage1_crosses_sylvester_threshold
#print axioms ExceptionalSpectrum.stage2_crosses_sylvester_threshold
#print axioms ExceptionalSpectrum.stage2_kappa_gap_closure_gt
#print axioms ExceptionalSpectrum.theorem_D_gabriel_parameter_exists
#print axioms ExceptionalSpectrum.not_exists_rat_sq_eq_two
#print axioms ExceptionalSpectrum.minPolyK1i_pos
#print axioms ExceptionalSpectrum.D4.rho_hom
#print axioms ExceptionalSpectrum.D4.rho_faithful
#print axioms ExceptionalSpectrum.S3.rho_hom
#print axioms ExceptionalSpectrum.S3.rho_faithful
#print axioms ExceptionalSpectrum.theoremA_unconditional_mollifier_core
#print axioms ExceptionalSpectrum.theoremB_chebyshev_and_critical_line
#print axioms ExceptionalSpectrum.theoremC_distinct_zeros_threshold_crossing
#print axioms ExceptionalSpectrum.theoremD_selberg_zero_density
#print axioms ExceptionalSpectrum.theoremE_non_cm_dedekind_core
