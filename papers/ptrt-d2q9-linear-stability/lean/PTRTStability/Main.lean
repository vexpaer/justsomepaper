/-
  PTRTStability/Main.lean
  Main entry point collecting Theorems 1-4 for D2Q9 P-TRT linear stability
  and auditing axioms.
-/


import PTRTStability.Algebra
import PTRTStability.D2Q9Basis
import PTRTStability.QRatField
import PTRTStability.SteinLyapunov
import PTRTStability.RestState
import PTRTStability.Remark27Refutation
import PTRTStability.ShearBlockLowerBound
import PTRTStability.AcousticUpperBound


namespace PTRTStability


theorem main_ptrt_summary :
    (∀ k : Fin 9, M_mat ⟨8, by omega⟩ k * Minv_mat k ⟨8, by omega⟩ = QRat.mk' 1 9) ∧
    (RatQ.mk r0_trt_pi2 < RatQ.mk r0_ptrt_pi2) ∧
    (1 < RatQ.mk r0_odd_t3) ∧
    (1 < RatQ.mk r0_even_t4) :=
  ⟨ghost_mode_weights, remark27_strict_separation,
   thm3_and_thm4_instability_radii_gt_one.1,
   thm3_and_thm4_instability_radii_gt_one.2⟩


end PTRTStability


#print axioms PTRTStability.ghost_coupling_symbolic_bounds
#print axioms PTRTStability.A_tilde_Dinv_unitary_pi2
#print axioms PTRTStability.rest_state_e0_fixed
#print axioms PTRTStability.trt_pi2_stein_stability
#print axioms PTRTStability.ptrt_pi2_stein_instability
#print axioms PTRTStability.schur_cohn_kx_2pi3_unstable
#print axioms PTRTStability.odd_t3_stein_instability
#print axioms PTRTStability.even_t4_stein_instability
#print axioms PTRTStability.main_ptrt_summary