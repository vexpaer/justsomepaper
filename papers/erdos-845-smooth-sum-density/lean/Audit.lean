import Erdos845

/-!
# Axiom Audit for Erdős Problem #845 Formalization

Verifies that all main theorems and core lemmas depend strictly on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, or fewer — no `sorryAx`, no `Lean.ofReduceBool`,
no custom axioms).
-/

#print axioms Erdos845.canonicalRep_valid
#print axioms Erdos845.canonicalVal_le_of_comb
#print axioms Erdos845.exists_pqRep_ge_iff
#print axioms Erdos845.maxLeastTerm_spec
#print axioms Erdos845.thm_uniform
#print axioms Erdos845.thm_uniform_3smooth
#print axioms Erdos845.thm_uniform_odd_p
#print axioms Erdos845.total_smooth_le_A_lt_n0
#print axioms Erdos845.cutoff_sound
#print axioms Erdos845.seed_ratio_sound
#print axioms Erdos845.high_ratio_sound
#print axioms Erdos845.alexeev_upper_rep
#print axioms Erdos845.alexeev_maxLeastTerm
#print axioms Erdos845.alexeev_no_smaller_ratio
#print axioms Erdos845.thm_alexeev_exact_ratio
#print axioms Erdos845.ext_total_smooth_le_A_lt_n0
#print axioms Erdos845.ext_cutoff_sound
#print axioms Erdos845.buildRows_sound
#print axioms Erdos845.ext_lower_ratio_sound
#print axioms Erdos845.ext_upper_ratio_sound
#print axioms Erdos845.extremal_upper_rep
#print axioms Erdos845.extremal_maxLeastTerm_le
#print axioms Erdos845.extremal_no_smaller_ratio
#print axioms Erdos845.thm_extremal_exact_ratio
#print axioms Erdos845.thm_threshold_ordering
#print axioms Erdos845.thm_knot_disjointness_18_5
