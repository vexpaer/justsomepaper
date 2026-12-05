import C1HopfPhysicalTwist
import C1HopfAnalyticStandard

namespace KiteDynamics

/-- The exact physical analytic normal form supplies the coefficients of
its radial quartic model. On the normalized strip |j/h| ≤ 1, the model's
physical-time first-return angle has strictly positive fixed-energy twist
for all sufficiently small positive energies.

This theorem is deliberately about the quartic normal-form model. The
transfer of this twist to the full Hamiltonian with its sixth-order
remainder, and the invariant-curve stability theorem, remain separate. -/
theorem c1_hopf_physical_normal_form_quartic_twist :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      ∃ a b d : ℝ, 0 < a ∧
        ∃ lo mid hi : ℝ × ℝ → ℝ,
          lo (0,0) = -1 ∧ mid (0,0) = 0 ∧ hi (0,0) = 1 ∧
          ∃ ε > 0, ∀ e j : ℝ,
            j < 0 →
            0 < c1_hopf_radial_energy e (Real.sqrt s) d j →
            Real.sqrt (c1_hopf_radial_energy e (Real.sqrt s) d j) < ε →
            j / c1_hopf_radial_energy e (Real.sqrt s) d j ∈ Set.Icc (-1 : ℝ) 1 →
            c1_hopf_physical_turning_data lo mid hi
              (c1_hopf_physical_q a b
                (c1_hopf_physical_s a
                  (c1_hopf_radial_energy e (Real.sqrt s) d j)) j) ∧
            0 < deriv (c1_hopf_physical_return lo mid hi a b d (Real.sqrt s) e) j := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  have hω : 0 < Real.sqrt (c1ReducedTrace k l / 2) :=
    Real.sqrt_pos.2 hs
  obtain ⟨lo,mid,hi,hlo,hmid,hhi,ε,hε,htwist⟩ :=
    c1_hopf_actual_quartic_return_twist hpos hω b d 1
  refine ⟨k,l,hk,hl,hwin,hF,hs,a,b,d,hpos,lo,mid,hi,hlo,hmid,hhi,ε,hε,?_⟩
  exact htwist

end KiteDynamics
