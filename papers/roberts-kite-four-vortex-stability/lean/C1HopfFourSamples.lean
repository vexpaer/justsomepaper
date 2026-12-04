module

public import C1HopfAverage
public import C1JetIntervalTable

@[expose] public section

namespace KiteDynamics
open Finset MvPolynomial MeasureTheory intervalIntegral Matrix
open scoped Real BigOperators Topology

noncomputable section

/-- The four-sample numerator for a homogeneous quartic on the Hopf plane.
All samples are taken at unscaled vectors; no square root is needed. -/
def c1HopfSampleNumerator (Q : C1Poly) (s : ℝ) (v w : C1Phase) : ℝ :=
  (3*s^2-s)*eval v Q + (3-s)*eval w Q +
    (s/2)*(eval (v+w) Q + eval (v-w) Q)

/-- The exact normalized average can be computed from four evaluations
rather than the 256 entries of a fourth-derivative tensor. -/
theorem c1_hopf_quartic_average_four_samples {Q : C1Poly} (h : Q.IsHomogeneous 4)
    {s : ℝ} (hs : 0 < s) (v w : C1Phase) :
    (∫ t in 0..2*π, eval (c1HopfEllipse s v w t) Q) / (2*π) =
      c1HopfSampleNumerator Q s v w / (8*s^2) := by
  rw [c1_hopf_quartic_average h hs, c1HopfSampleNumerator]
  simp_rw [c1_quartic_tensor_eval h]
  simp only [mul_add, mul_sum, ←Finset.sum_add_distrib]
  simp_rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,c1HopfCovariance]
  field_simp [hs.ne']
  ring

/-- The sign of the actual normalized average is the sign of the rational
four-sample numerator, since its denominator is strictly positive. -/
theorem c1_hopf_quartic_average_pos_iff {Q : C1Poly} (h : Q.IsHomogeneous 4)
    {s : ℝ} (hs : 0 < s) (v w : C1Phase) :
    0 < (∫ t in 0..2*π, eval (c1HopfEllipse s v w t) Q) / (2*π) ↔
      0 < c1HopfSampleNumerator Q s v w := by
  rw [c1_hopf_quartic_average_four_samples h hs]
  exact div_pos_iff_of_pos_right (by positivity)

end

open C1Intervals Matrix
open scoped BigOperators

def c1HopfWExpr (i : Fin 4) : Expr :=
  let A := c1LinearizationExpr .k .l
  A i 0 * hopfNColumnExpr 0 + A i 1 * hopfNColumnExpr 1 +
    A i 2 * hopfNColumnExpr 2 + A i 3 * hopfNColumnExpr 3

theorem c1_hopf_w_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l)) (i : Fin 4) :
    (c1PhysicalMatrix k l *ᵥ
      (c1HopfNilpotent (c1PhysicalMatrix k l) (c1ReducedTrace k l / 2) *ᵥ c1Basis 0)) i =
      (c1HopfWExpr i).eval k l := by
  let A := c1PhysicalMatrix k l
  let v := c1HopfNilpotent A (c1ReducedTrace k l / 2) *ᵥ c1Basis 0
  have hv (j : Fin 4) : (hopfNColumnExpr j).eval k l = v j :=
    (c1_hopf_v_expr_eval hz j).symm
  have ha (j : Fin 4) : (c1LinearizationExpr .k .l i j).eval k l = A i j :=
    (c1_physical_matrix_eq k l hz i j).symm
  change (∑ j, A i j * v j) = _
  simp only [c1HopfWExpr,Expr.eval_add,Expr.eval_mul,ha,hv,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change A i 0*v 0 + (A i 1*v 1 + (A i 2*v 2 + A i 3*v 3)) = _
  ring

def c1HopfSampleExpr (j i : Fin 4) : Expr :=
  ![hopfNColumnExpr i,c1HopfWExpr i,
    hopfNColumnExpr i+c1HopfWExpr i,hopfNColumnExpr i-c1HopfWExpr i] j

noncomputable def c1HopfPhysicalSample (k l : ℝ) : Fin 4 → C1Phase :=
  let A := c1PhysicalMatrix k l
  let s := c1ReducedTrace k l / 2
  let v := c1HopfNilpotent A s *ᵥ c1Basis 0
  let w := A *ᵥ v
  ![v,w,v+w,v-w]

/-- Four rational-expression sample directions agree with the actual
physical nilpotent-plane axes and their sum and difference. -/
theorem c1_hopf_sample_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l)) (j i : Fin 4) :
    (c1HopfSampleExpr j i).eval k l = c1HopfPhysicalSample k l j i := by
  fin_cases j <;> simp [c1HopfSampleExpr,c1HopfPhysicalSample,Expr.eval_add,Expr.eval_sub,
    ←c1_hopf_v_expr_eval hz,←c1_hopf_w_expr_eval hz]

theorem c1_hopf_sample_interval_sound {K L : Box} {k l : ℝ} (hk : K.contains k) (hl : L.contains l)
    (hz : CollisionFree (kite k l)) (j i : Fin 4) :
    C1BoxSound ((c1HopfSampleExpr j i).encloseRounded K L) (c1HopfPhysicalSample k l j i) := by
  rw [←c1_hopf_sample_expr_eval hz]
  exact fun _ h => Expr.encloseRounded_sound hk hl h


/-- The physical cubic generator exists on the Hopf bracket and its actual
monomial coefficients are certified. The generator is the same one used
by the analytic symmetric midpoint pullback. -/
theorem c1_hopf_cubic_generator_checked {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) :
    ∃ χ : C1Poly, χ.IsHomogeneous 3 ∧ c1ReflectionSubst χ = -χ ∧
      c1Bracket (kiteCirculation k l) χ (c1EnergyHomogeneous (kiteCirculation k l) k l 2) =
        c1EnergyHomogeneous (kiteCirculation k l) k l 3 ∧
      ∀ i, c1HopfCubicCenter i - (2/1000000000 : ℝ) ≤ c1CubicCoords χ i ∧
        c1CubicCoords χ i ≤ c1HopfCubicCenter i + (2/1000000000 : ℝ) := by
  have hmass := c1_hopf_physical_circulation_bracket hk hwin hF
  have hm : kiteCirculation k l + 3 ≠ 0 := by linarith only [hmass.1]
  have hm₀ : kiteCirculation k l ≠ 0 := by linarith only [hmass.2]
  obtain ⟨χ,hχ,hr,hb,Φ,h0,ha,hd,hform,hjet⟩ := c1_midpoint_quartic_on_window hk hl hF hm hm₀
  exact ⟨χ,hχ,hr,hb,c1_hopf_cubic_enclosure_checked hk hl hwin hF hχ hr hb⟩

end KiteDynamics
