/-
  MoistThermalSW/MainTheorems.lean
  Top-level summary & axiom audit for Round 43:
  Cotter-Holm-Street (arXiv:2606.26353v1, 2026) Moist Thermal Rotating Shallow Water Model.
-/

import MoistThermalSW.Theorem4Dispersion

namespace MoistThermalSW

-- Axiom audit: verify all main theorems depend only on core Lean axioms
#print axioms legendre_transform_energy
#print axioms local_energy_balance_true
#print axioms printed_energy_nonconservation
#print axioms potential_energy_Db_indefinite
#print axioms potential_energy_Ds_hessian_classification

#print axioms total_moisture_lagrangian_invariant
#print axioms dry_air_lagrangian_invariant
#print axioms saturated_phase_change_closure
#print axioms thermodynamic_singularity_obstruction

#print axioms charPolyAxi_eq
#print axioms advective_eigenvectors
#print axioms gravity_wave_eigenvectors
#print axioms symmetrizerS_exists_of_cEffSq_pos
#print axioms spd_symmetrizer_necessity
#print axioms jordan_obstruction_at_zero
#print axioms complex_roots_when_cEffSq_neg
#print axioms moist_latent_heat_destabilization

#print axioms dispersionPoly_eq
#print axioms geostrophic_balance_nullspace
#print axioms inertio_gravity_eigenvector
#print axioms neutral_stability_of_nonneg
#print axioms rotating_hadamard_threshold

end MoistThermalSW
