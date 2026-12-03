module

public import C1SectionGeometry
public import FlowLinearApprox

@[expose] public section

open Filter Set Topology

namespace KiteDynamics

/-- A rotating collision-free kite has a fixed-time map on the fixed
impulse section. Its derivative at the equilibrium is the exponential
of the physical section derivative, not an assumed linear flow. -/
theorem c1_local_flow_time_exp {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω) :
    ∃ T > (0:ℝ), ∃ φ : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ),
      (∀ t ∈ Icc 0 T, φ 0 t = 0) ∧
      (∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), φ p 0 = p ∧
        ∀ t ∈ Icc 0 T, HasDerivAt (φ p) (c1SectionField m k l (φ p t)) t) ∧
      HasFDerivAt (fun p => φ p T)
        (NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0)) 0 := by
  have hs : ContDiffAt ℝ 1 (c1SectionField m k l) 0 :=
    c1_section_field_smooth (by simp) (by simpa using hz) 1
  exact local_flow_time_exp (c1_rotating_kite_section_equilibrium hm hz hrot) hs

end KiteDynamics
