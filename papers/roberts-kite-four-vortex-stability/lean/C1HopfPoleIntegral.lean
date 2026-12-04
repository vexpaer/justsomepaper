import C1HopfTurningRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KiteDynamics

set_option maxHeartbeats 800000

open scoped Interval
open Real

private theorem c1_pole_denom_pos {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t : ℝ) :
    0 < y * cos t ^ 2 + z * sin t ^ 2 := by
  have hp := sin_sq_add_cos_sq t
  rcases (sq_nonneg (cos t)).eq_or_lt with hc | hc
  · have hs : sin t ^ 2 = 1 := by linarith
    rw [← hc, hs]
    simpa using hz
  · exact add_pos_of_pos_of_nonneg (mul_pos hy hc) (mul_nonneg hz.le (sq_nonneg _))

private theorem c1_pole_integral_quarter {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ t in 0..π/4, 1 / (A^2 * cos t ^ 2 + B^2 * sin t ^ 2)) =
      arctan (B / A) / (A*B) := by
  let F : ℝ → ℝ := fun t => arctan (B/A * tan t) / (A*B)
  have hD := c1_pole_denom_pos (pow_pos hA 2) (pow_pos hB 2)
  have E : Continuous (fun t : ℝ => 1 / (A^2 * cos t ^ 2 + B^2 * sin t ^ 2)) := by
    exact continuous_const.div ((continuous_const.mul (continuous_cos.pow 2)).add
      (continuous_const.mul (continuous_sin.pow 2))) (fun t => (hD t).ne')
  have hπ := pi_pos
  have hInterval : (0 : ℝ) ≤ π / 4 := by linarith
  have H : ∀ t ∈ Set.uIcc (0 : ℝ) (π/4),
      HasDerivAt F (1/(A^2*cos t^2+B^2*sin t^2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hInterval] at ht
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdt : HasDerivAt (fun u : ℝ => B/A * tan u) (B/A*(1/cos t^2)) t :=
      (hasDerivAt_tan hc.ne').const_mul (B/A)
    have har := hasDerivAt_arctan (B/A * tan t)
    have hchain := HasDerivAt.comp t (h := fun u : ℝ => B/A * tan u)
      (h₂ := Real.arctan) har hdt
    have hd : HasDerivAt F
        ((1/(1+(B/A*tan t)^2)) * (B/A*(1/cos t^2)) / (A*B)) t := by
      simpa only [F, Function.comp_apply] using hchain.div_const (A*B)
    refine hd.congr_deriv ?_
    symm
    have hs :
        1 + (B/A * tan t)^2 =
          (A^2*cos t^2+B^2*sin t^2)/(A*cos t)^2 := by
      rw [tan_eq_sin_div_cos]
      field_simp [hA.ne', hc.ne']
    rw [hs]
    field_simp [hA.ne', hB.ne', hc.ne', (hD t).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (E.intervalIntegrable _ _)]
  simp [F, tan_pi_div_four]

/-- The centrifugal pole integral, with both turning-point scales positive.
Splitting at π/4 avoids an improper primitive at π/2. -/
theorem c1_hopf_pole_integral {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    (∫ t in 0..π/2, 1 / (y * cos t ^ 2 + z * sin t ^ 2)) =
      π / (2 * sqrt (y*z)) := by
  let f : ℝ → ℝ := fun t => 1/(y*cos t^2+z*sin t^2)
  have E : Continuous f :=
    continuous_const.div ((continuous_const.mul (continuous_cos.pow 2)).add
      (continuous_const.mul (continuous_sin.pow 2))) (fun t => (c1_pole_denom_pos hy hz t).ne')
  have hq := c1_pole_integral_quarter (sqrt_pos.2 hy) (sqrt_pos.2 hz)
  have hr := c1_pole_integral_quarter (sqrt_pos.2 hz) (sqrt_pos.2 hy)
  rw [sq_sqrt hy.le, sq_sqrt hz.le] at hq
  rw [sq_sqrt hz.le, sq_sqrt hy.le] at hr
  have hflip :
      (∫ t in 0..π/4, f (π/2 - t)) = ∫ t in π/4..π/2, f t := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hq' : (∫ t in 0..π/4, f t) = arctan (sqrt z / sqrt y) / (sqrt y * sqrt z) := hq
  have hr' : (∫ t in π/4..π/2, f t) = arctan (sqrt y / sqrt z) / (sqrt z * sqrt y) := by
    rw [← hflip]
    simpa only [f, sin_pi_div_two_sub, cos_pi_div_two_sub, add_comm] using hr
  change (∫ t in 0..π/2, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (E.intervalIntegrable 0 (π/4))
      (E.intervalIntegrable (π/4) (π/2)),
    hq', hr']
  have hrec : sqrt y / sqrt z = (sqrt z / sqrt y)⁻¹ := by rw [inv_div]
  rw [hrec, arctan_inv_of_pos (div_pos (sqrt_pos.2 hz) (sqrt_pos.2 hy)), sqrt_mul hy.le]
  have hprod := mul_ne_zero (sqrt_pos.2 hy).ne' (sqrt_pos.2 hz).ne'
  rw [mul_comm (sqrt z) (sqrt y)]
  field_simp [hprod]
  ring


/-- The change of variable between the two positive turning points. -/
noncomputable def c1_hopf_turning_interp (y z t : ℝ) : ℝ :=
  y * cos t ^ 2 + z * sin t ^ 2

/-- The centrifugal term is an exact signed π plus an integral without a
small turning-root denominator. This is for the polar truncation only. -/
theorem c1_hopf_pole_integral_split {x y z a s j : ℝ}
    (hx : x < 0) (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) (hs : 0 < s)
    (hj : j ≠ 0) (hprod : x*y*z = -(j^2/(2*a*s^3))) :
    let U := c1_hopf_turning_interp y z
    let k := (2*s / sqrt (2*a*s^3)) * j / s
    k * (∫ t in 0..π/2, 1 / (U t * sqrt (U t-x))) =
      π * (j / |j|) +
        k * (∫ t in 0..π/2, -1 / (sqrt (U t-x) * sqrt (-x) *
          (sqrt (U t-x) + sqrt (-x)))) := by
  dsimp only
  let U := c1_hopf_turning_interp y z
  let k := (2*s / sqrt (2*a*s^3)) * j / s
  let pole : ℝ → ℝ := fun t => (1 / sqrt (-x)) * (1 / U t)
  let reg : ℝ → ℝ := fun t => -1 / (sqrt (U t-x) * sqrt (-x) *
    (sqrt (U t-x) + sqrt (-x)))
  change k * (∫ t in 0..π/2, 1 / (U t * sqrt (U t-x))) =
    π * (j / |j|) + k * (∫ t in 0..π/2, reg t)
  have posU : ∀ t, 0 < U t := c1_pole_denom_pos hy hz
  have contU : Continuous U :=
    (continuous_const.mul (continuous_cos.pow 2)).add
      (continuous_const.mul (continuous_sin.pow 2))
  have posS : ∀ t, 0 < sqrt (U t-x) :=
    fun t => sqrt_pos.2 (sub_pos.mpr (hx.trans (posU t)))
  have posX : 0 < sqrt (-x) := sqrt_pos.2 (neg_pos.mpr hx)
  have contS : Continuous (fun t => sqrt (U t-x)) :=
    continuous_sqrt.comp (contU.sub continuous_const)
  have contP : Continuous pole :=
    continuous_const.mul (continuous_const.div contU (fun t => (posU t).ne'))
  have contR : Continuous reg :=
    continuous_const.div ((contS.mul continuous_const).mul (contS.add continuous_const))
      (fun t => mul_ne_zero (mul_ne_zero (posS t).ne' posX.ne') (add_pos (posS t) posX).ne')
  have eqInt :
      (∫ t in 0..π/2, 1 / (U t * sqrt (U t-x))) =
        (∫ t in 0..π/2, pole t) + (∫ t in 0..π/2, reg t) := by
    rw [← intervalIntegral.integral_add (contP.intervalIntegrable _ _) (contR.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have E := c1_hopf_turning_regular_part hx (posU t)
    change _ = pole t + reg t
    change _ = reg t at E
    rw [← E]
    dsimp [pole]
    field_simp [(posU t).ne', (posS t).ne', posX.ne']
    ring
  have eqPole : k * (∫ t in 0..π/2, pole t) = π * (j / |j|) := by
    unfold pole
    rw [intervalIntegral.integral_const_mul]
    change k * ((1 / sqrt (-x)) * (∫ t in 0..π/2, 1 / (y*cos t^2+z*sin t^2))) = _
    rw [c1_hopf_pole_integral hy hz, sqrt_mul hy.le]
    have E := c1_hopf_turning_signed_factor hx hy hz ha hs hj hprod
    rw [← E, sqrt_mul hy.le]
    unfold k
    ring
  rw [eqInt, mul_add, eqPole]

end KiteDynamics
