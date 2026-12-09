import PPTBell

/-!
# Axiom Audit for `PPTBell`

Checks that all headline theorems across all six modules depend exclusively on
standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- Module 1: RatBasic
#print axioms PPTBell.fsum_cauchy_schwarz
#print axioms PPTBell.OrderedField.exists_le_of_fsum_le

-- Module 2: OrderedLog
#print axioms PPTBell.OrderedFieldWithLog.log_bounds_shift
#print axioms PPTBell.OrderedFieldWithLog.commuting_dual_lower_bound

-- Module 3: SingleSystemReduction (Theorem 1, Theorem 2, Proposition 1, Corollary 1)
#print axioms PPTBell.BipartiteOperatorSpace.twirled_ppt_iff_kappa_feasible
#print axioms PPTBell.BipartiteOperatorSpace.kappa_feasible_mono
#print axioms PPTBell.BipartiteOperatorSpace.uniform_bell_bound_witness
#print axioms PPTBell.theorem1_log_gap_at_one
#print axioms PPTBell.regularization_gap_bound
#print axioms PPTBell.regularization_gap_lt
#print axioms PPTBell.bell_additivity_sandwich

-- Module 4: Stabilization (Theorem 3, Proposition 2, Theorem 4)
#print axioms PPTBell.BipartiteInnerProductSpace.dual_support_bound
#print axioms PPTBell.BipartiteInnerProductSpace.dual_rains_case
#print axioms PPTBell.BipartiteInnerProductSpace.rains_stabilization_iff
#print axioms PPTBell.BipartiteInnerProductSpace.strict_monotonicity_mixture_feasible
#print axioms PPTBell.block3_kernel_cancellation
#print axioms PPTBell.frobenius_defect_bound
#print axioms PPTBell.quadratic_lower_scaling

-- Module 5: WernerClosedForm (Theorem 5 & sharpness of Theorem 1)
#print axioms PPTBell.werner_x_le_uInf
#print axioms PPTBell.werner_x_le_uFin
#print axioms PPTBell.werner_uFin_le_uInf_iff
#print axioms PPTBell.werner_optimizer_feasible
#print axioms PPTBell.binary_kl_lower_bound
#print axioms PPTBell.werner_optimal_interior
#print axioms PPTBell.werner_optimal_symmetry_boundary
#print axioms PPTBell.werner_optimal_upper_boundary
#print axioms PPTBell.werner_antisymmetric_lower_bound
#print axioms PPTBell.werner_sharpness_identity

-- Module 6: QutritCertificates (Theorem 6, Proposition 3, Proposition 4, Remark 1)
#print axioms PPTBell.sylvester_sos_identity
#print axioms PPTBell.psd3_of_strict_sylvester
#print axioms PPTBell.Sym3Q.isPSD3_of_isStrictPDB
#print axioms PPTBell.avgLog_bounds_of_checkAllShiftsB
#print axioms PPTBell.cert1_rains_state_and_upper
#print axioms PPTBell.cert2_kappa_dual_lower
#print axioms PPTBell.cert3_kappa_primal_upper
#print axioms PPTBell.cert4_bell2_dual_lower
#print axioms PPTBell.cert5_bell2_primal_upper
#print axioms PPTBell.cert6_ppt_dual_lower
#print axioms PPTBell.qutrit_four_way_strict_separation
#print axioms PPTBell.cert7_boundary_example
#print axioms PPTBell.cert8_positive_binegativity_rank4
#print axioms PPTBell.cert9_simultaneous_singularity
