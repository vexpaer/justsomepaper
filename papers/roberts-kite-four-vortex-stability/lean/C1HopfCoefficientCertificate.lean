module

public import C1RoundedIntervals
public import C1LogFreeJet
public import C1ResidualCertificate
public import C1CubicWindow
public import C1PoissonBracket

@[expose] public section

namespace KiteDynamics
open Matrix MvPolynomial Finset C1Intervals
open scoped BigOperators

noncomputable section

def c1CubicCoords (χ : C1Poly) (i : Fin 10) : ℝ :=
  χ.coeff (c1CubicExponent (c1CubicOdd i))

def c1CubicRhsLogFree (k l : ℝ) (i : Fin 10) : ℝ :=
  (homogeneousComponent 3 (c1LogFreeEnergy (kiteCirculation k l) k l)).coeff
    (c1CubicExponent (c1CubicEven i))

private theorem c1_odd_image_certificate :
    (univ : Finset (Fin 10)).image c1CubicOdd = c1CubicIndices true := by decide

private theorem c1_odd_injective_certificate : Function.Injective c1CubicOdd := by
  intro i j h
  have H : ∀ i j : Fin 10, c1CubicOdd i = c1CubicOdd j → i = j := by decide
  exact H i j h

/-- The finite system solved by the true cubic generator has precisely this
log-free right hand side, in the certified ten-element monomial orders. -/
theorem c1_cubic_true_coefficient_system {k l : ℝ} {χ : C1Poly}
    (hχ : χ.IsHomogeneous 3) (hr : c1ReflectionSubst χ = -χ)
    (h : c1Homological (c1PhysicalMatrix k l) χ = c1EnergyHomogeneous (kiteCirculation k l) k l 3) :
    c1PhysicalCubicMatrix k l *ᵥ c1CubicCoords χ = c1CubicRhsLogFree k l := by
  classical
  ext i
  have ha := congrArg (fun Q : C1Poly => Q.coeff (c1CubicExponent (c1CubicEven i))) h
  change (c1Homological (c1PhysicalMatrix k l) χ).coeff _ =
    (c1EnergyHomogeneous (kiteCirculation k l) k l 3).coeff _ at ha
  conv_lhs at ha => rw [← c1_odd_cubic_reconstruct hχ hr]
  rw [c1_cubic_matrix_eval,← c1_odd_image_certificate,
    sum_image (fun _ _ _ _ e => c1_odd_injective_certificate e)] at ha
  rw [c1_energy_homogeneous_log_free _ _ _ (by decide : 0 < 3)] at ha
  simpa only [c1PhysicalCubicMatrix,c1CubicCoords,c1CubicRhsLogFree,
    mulVec,dotProduct,of_apply,mul_comm] using ha

/-- A verified residual, once supplied, encloses the coefficients of the
same cubic generator used in the true analytic quartic pullback. -/
theorem c1_cubic_true_coefficient_enclosure {k l : ℝ} {χ : C1Poly}
    (hz : CollisionFree (kite k l)) (hm : kiteCirculation k l+3 ≠ 0) (hm₀ : kiteCirculation k l ≠ 0)
    (hχ : χ.IsHomogeneous 3) (hr : c1ReflectionSubst χ = -χ)
    (h : c1Bracket (kiteCirculation k l) χ (c1EnergyHomogeneous (kiteCirculation k l) k l 2) =
      c1EnergyHomogeneous (kiteCirculation k l) k l 3)
    (B : Matrix (Fin 10) (Fin 10) ℝ) (x₀ : Fin 10 → ℝ)
    {ρ δ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hδ : 0 ≤ δ)
    (hrows : ∀ i, (∑ j, |(1-B*c1PhysicalCubicMatrix k l) i j|) ≤ ρ)
    (hres : ∀ i, |(B *ᵥ (c1CubicRhsLogFree k l-c1PhysicalCubicMatrix k l *ᵥ x₀)) i| ≤ δ)
    (i : Fin 10) :
    x₀ i - δ/(1-ρ) ≤ c1CubicCoords χ i ∧ c1CubicCoords χ i ≤ x₀ i + δ/(1-ρ) := by
  have hsys := c1_cubic_true_coefficient_system hχ hr
    ((c1_homological_eq_bracket hz hm hm₀ χ).trans h)
  exact c1_linear_solution_component_error _ B _ _ x₀ hρ₀ hρ hδ hrows hres hsys i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
/-- A concrete check of the rounded evaluator against the physical frequency
on the full Hopf root bracket, without floating-point arithmetic. -/
theorem c1_hopf_frequency_rounded {k l : ℝ} (hk : k ∈ c1K) (hl : hopfWindowL.contains l)
    (hF : kiteCurve k l = 0) :
    (41362257/100000000 : ℝ) < c1ReducedTrace k l / 2 ∧
      c1ReducedTrace k l / 2 < (41362259/100000000 : ℝ) := by
  have hK := c1_root_in_hopf_window hk hl hF
  let E : Expr := c1TraceExpr / 2
  have he : E.eval k l = c1ReducedTrace k l / 2 := by
    change c1TraceExpr.eval k l * ((2:ℚ):ℝ)⁻¹ = _
    norm_num [c1ReducedTrace,div_eq_mul_inv]
  have hlo := certRoundedPos_sound (e := E - Expr.lit (41362257/100000000)) hK hl
    (by decide +kernel)
  have hhi := certRoundedPos_sound (e := Expr.lit (41362259/100000000) - E) hK hl
    (by decide +kernel)
  simp only [Expr.eval_sub,he,Expr.eval,Rat.cast_div,Rat.cast_ofNat] at hlo hhi
  exact ⟨sub_pos.mp hlo,sub_pos.mp hhi⟩

end
end KiteDynamics
