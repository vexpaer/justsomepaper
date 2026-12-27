import Erdos845

/-!
# Axiom Audit for Erdős Problem #845 Formalization (v2.6.0)

Verifies that all main theorems and core lemmas across all 14 modules depend strictly on
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or fewer — no `sorryAx`,
no `Lean.ofReduceBool`, no custom axioms).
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
#print axioms Erdos845.scaledWeight_dense
#print axioms Erdos845.lem_bank
#print axioms Erdos845.gamma_lt_min_q_div_qH
#print axioms Erdos845.thm_macroscopic_obstruction_cover
#print axioms Erdos845.thm_optimal_spread_main
#print axioms Erdos845.thm_optimal_spread_3smooth
#print axioms Erdos845.thm_optimal_spread_odd_p
#print axioms Erdos845.thm_algebraic_jump_noncancellation
#print axioms Erdos845.thm_closed_jump_noncancellation
#print axioms Erdos845.thm_strict_lattice_no_unit
#print axioms Erdos845.thm_golden_not_rational
#print axioms Erdos845.thm_below_golden_gap
#print axioms Erdos845.thm_strict_guard_preservation_pos
#print axioms Erdos845.thm_strict_guard_preservation_neg
#print axioms Erdos845.lem_guards_left
#print axioms Erdos845.lem_guards_right
#print axioms Erdos845.thm_last_resonance_bracket
-- Subcritical (subcritical.tex)
#print axioms Erdos845.Subcritical.annulus_unique_p_exp
#print axioms Erdos845.Subcritical.annulus_sum_injective
#print axioms Erdos845.Subcritical.annulus_distinct_sums_nodup
#print axioms Erdos845.Subcritical.exists_unique_pow2_in_halfopen
#print axioms Erdos845.Subcritical.digit_mean_identity
#print axioms Erdos845.Subcritical.digit_variance_identity
-- AtomicSpectrum & Finite-Scale (complete-atomic-spectrum.tex v2.3.0 & finite-scale.tex v2.4.0)
#print axioms Erdos845.AtomicSpectrum.sharp_family_basic_bounds
#print axioms Erdos845.AtomicSpectrum.phase_room_ineq
#print axioms Erdos845.AtomicSpectrum.unique_digit_mod_p
#print axioms Erdos845.AtomicSpectrum.bottom_test_kills_above
#print axioms Erdos845.AtomicSpectrum.full_row_step_surjective
#print axioms Erdos845.AtomicSpectrum.physical_window_bridge_coin_inside
#print axioms Erdos845.AtomicSpectrum.residue_class_transfer_bound
-- WideRadix (wide-radix.tex v2.5.0)
#print axioms Erdos845.WideRadix.short_block_survival
#print axioms Erdos845.WideRadix.long_block_second_row_full
#print axioms Erdos845.WideRadix.long_block_survival
#print axioms Erdos845.WideRadix.deterministic_continuation_all_blocks
#print axioms Erdos845.WideRadix.threshold_quadratic_iff
#print axioms Erdos845.WideRadix.binary_exact_touching_q5
#print axioms Erdos845.WideRadix.binary_wide_radix_classification
#print axioms Erdos845.WideRadix.log_density_geom_identity
#print axioms Erdos845.WideRadix.eventual_uniform_band_exceeds_gap
-- BinaryExceptions (binary-exceptions.tex v2.6.0)
#print axioms Erdos845.BinaryExceptions.q3_bad_long_forces_next_short
#print axioms Erdos845.BinaryExceptions.q3_lock_inductive
#print axioms Erdos845.BinaryExceptions.K3.c_mul_g_eq
#print axioms Erdos845.BinaryExceptions.dfsCover_sound
#print axioms Erdos845.BinaryExceptions.q3_upper_cells_valid
#print axioms Erdos845.BinaryExceptions.q3_upper_targets_tile_and_cover
#print axioms Erdos845.BinaryExceptions.q3_upper_all_4096_residues_lock
#print axioms Erdos845.BinaryExceptions.q3_lower_tiling_exact
#print axioms Erdos845.BinaryExceptions.q3_lower_all_23_open_cells_valid_and_die
#print axioms Erdos845.BinaryExceptions.q3_lower_all_22_wall_points_valid_and_die
#print axioms Erdos845.BinaryExceptions.q7_root_and_analytic_inequalities
#print axioms Erdos845.BinaryExceptions.q7_mod32_obstruction
#print axioms Erdos845.BinaryExceptions.q7_block_floor_transitions
#print axioms Erdos845.BinaryExceptions.q15_root_and_analytic_inequalities
#print axioms Erdos845.BinaryExceptions.q15_block_floor_transitions
#print axioms Erdos845.BinaryExceptions.erdos845_v260_end_to_end_master
