import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace KiteDynamics

/-- Cubic obtained by scaling the polar radial equation at fixed positive radial energy. -/
def c1_hopf_turning_cubic (α β u : ℝ) : ℝ := u ^ 3 + α * u ^ 2 - u + β

/-- A uniform bracket for each turning root. The inner positive root is comparable to
the centrifugal parameter, even as that parameter tends to zero. -/
theorem c1_hopf_turning_roots {α β : ℝ}
    (hαl : -(1/8 : ℝ) ≤ α) (hαu : α ≤ 1/8)
    (hβl : 0 < β) (hβu : β ≤ 1/16) :
    ∃ u0 um up : ℝ,
      -(3/2 : ℝ) < u0 ∧ u0 < -(1/2 : ℝ) ∧
      β / 2 < um ∧ um < 2 * β ∧
      (1/2 : ℝ) < up ∧ up < 3/2 ∧
      c1_hopf_turning_cubic α β u0 = 0 ∧
      c1_hopf_turning_cubic α β um = 0 ∧
      c1_hopf_turning_cubic α β up = 0 := by
  let f := c1_hopf_turning_cubic α β
  have hf : Continuous f := by
    unfold f c1_hopf_turning_cubic
    fun_prop
  have h0l : f (-(3/2)) < 0 := by dsimp [f, c1_hopf_turning_cubic]; linarith
  have h0u : 0 < f (-(1/2)) := by dsimp [f, c1_hopf_turning_cubic]; linarith
  have h2l : f (1/2) < 0 := by dsimp [f, c1_hopf_turning_cubic]; linarith
  have h2u : 0 < f (3/2) := by dsimp [f, c1_hopf_turning_cubic]; linarith
  have hs := sq_nonneg β
  have hsq : β ^ 2 ≤ β / 16 := by
    nlinarith [mul_nonneg hβl.le (sub_nonneg.mpr hβu)]
  have hcu : β ^ 3 ≤ β / 256 := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hβu)]
  have hcl : 0 ≤ β ^ 3 := pow_nonneg hβl.le _
  have hacl := mul_nonneg hs (sub_nonneg.mpr hαl)
  have hacu := mul_nonneg hs (sub_nonneg.mpr hαu)
  have h1l : 0 < f (β / 2) := by
    dsimp [f, c1_hopf_turning_cubic]
    nlinarith
  have h1u : f (2 * β) < 0 := by
    dsimp [f, c1_hopf_turning_cubic]
    nlinarith
  have ivt {l r : ℝ} (hlr : l ≤ r) (hl : f l < 0) (hr : 0 < f r) :
      ∃ x, l < x ∧ x < r ∧ f x = 0 := by
    obtain ⟨x, hx, h⟩ := intermediate_value_Icc hlr hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f l) (f r) from ⟨hl.le, hr.le⟩)
    exact ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith), h⟩
  have ivt' {l r : ℝ} (hlr : l ≤ r) (hl : 0 < f l) (hr : f r < 0) :
      ∃ x, l < x ∧ x < r ∧ f x = 0 := by
    obtain ⟨x, hx, h⟩ := intermediate_value_Icc' hlr hf.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f r) (f l) from ⟨hr.le, hl.le⟩)
    exact ⟨x, lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith), h⟩
  obtain ⟨u0, hl₀, hu0, hz₀⟩ := ivt (by norm_num) h0l h0u
  obtain ⟨um, hlm, hum, hzm⟩ := ivt' (by linarith) h1l h1u
  obtain ⟨up, hlp, hup, hzp⟩ := ivt (by norm_num) h2l h2u
  exact ⟨u0, um, up, hl₀, hu0, hlm, hum, hlp, hup, hz₀, hzm, hzp⟩

/-- Three distinct real turning roots determine the Vieta coefficients and the whole cubic. -/
theorem c1_hopf_turning_factor {α β x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : c1_hopf_turning_cubic α β x = 0) (hy : c1_hopf_turning_cubic α β y = 0)
    (hz : c1_hopf_turning_cubic α β z = 0) :
    x + y + z = -α ∧ x*y + x*z + y*z = -1 ∧ x*y*z = -β ∧
      ∀ u, c1_hopf_turning_cubic α β u = (u-x)*(u-y)*(u-z) := by
  unfold c1_hopf_turning_cubic at hx hy hz ⊢
  have hxz := hxy.trans hyz
  have aux {p q : ℝ} (hpq : p < q)
      (hp : p^3 + α*p^2 - p + β = 0) (hq : q^3 + α*q^2 - q + β = 0) :
      q^2 + p*q + p^2 + α*(q+p) - 1 = 0 := by
    have hprod : (q-p)*(q^2 + p*q + p^2 + α*(q+p) - 1) = 0 := by
      linear_combination hq - hp
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hpq.ne')
  have A := aux hxy hx hy
  have B := aux hxz hx hz
  have hsum' : (z-y)*(x+y+z+α) = 0 := by linear_combination B - A
  have hsum : x+y+z = -α := by
    have H := (mul_eq_zero.mp hsum').resolve_left (sub_ne_zero.mpr hyz.ne')
    linarith
  have hpair : x*y + x*z + y*z = -1 := by
    linear_combination - A + (x+y)*hsum
  have htriple : x*y*z = -β := by
    linear_combination hx - x^2*hsum + x*hpair
  refine ⟨hsum, hpair, htriple, ?_⟩
  intro u
  linear_combination u^2*hsum - u*hpair + htriple


/-- The positive-energy polar radial equation, after scaling rho = s*u. -/
theorem c1_hopf_turning_scaled {a b h s j u : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hscale : h = a * s^2) :
    8*h*(s*u) - 8*a*(s*u)^3 - 8*b*j*(s*u)^2 - 4*j^2 =
      -(8*a*s^3) * c1_hopf_turning_cubic (b*j/(a*s)) (j^2/(2*a*s^3)) u := by
  subst h
  unfold c1_hopf_turning_cubic
  field_simp [ha.ne', hs.ne']
  ring

/-- Vieta's product removes the small centrifugal parameter from the singular
part of the angular advance. The remaining factor is exactly the sign of j. -/
theorem c1_hopf_turning_signed_factor {x y z a s j : ℝ}
    (hx : x < 0) (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) (hs : 0 < s)
    (hj : j ≠ 0) (hprod : x*y*z = -(j^2/(2*a*s^3))) :
    ((2*s / Real.sqrt (2*a*s^3)) * j) /
      (2*s * Real.sqrt (-x) * Real.sqrt (y*z)) = j / |j| := by
  have hD : 0 < 2*a*s^3 := by positivity
  have hV : 0 < -x := neg_pos.mpr hx
  have hW : 0 < y*z := mul_pos hy hz
  have hS : Real.sqrt (2*a*s^3) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have hP : Real.sqrt (-x) * Real.sqrt (y*z) = |j| / Real.sqrt (2*a*s^3) := by
    rw [← Real.sqrt_mul hV.le]
    have hv : (-x) * (y*z) = j^2/(2*a*s^3) := by linear_combination -hprod
    rw [hv, Real.sqrt_div (sq_nonneg j), Real.sqrt_sq_eq_abs]
  rw [mul_assoc (2*s), hP]
  field_simp [hs.ne', hS, abs_ne_zero.mpr hj]


/-- Exact rationalization of the subtraction in the angular integral. No division
by u remains on the right; it can be evaluated all the way down to u = 0. -/
theorem c1_hopf_turning_regular_part {x u : ℝ} (hx : x < 0) (hu : 0 < u) :
    (1 / Real.sqrt (u-x) - 1 / Real.sqrt (-x)) / u =
      -1 / (Real.sqrt (u-x) * Real.sqrt (-x) *
        (Real.sqrt (u-x) + Real.sqrt (-x))) := by
  have hv : 0 < Real.sqrt (u-x) := Real.sqrt_pos.2 (by linarith)
  have hw : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have he := Real.sq_sqrt (show 0 ≤ u-x by linarith)
  have hf := Real.sq_sqrt (show 0 ≤ -x by linarith)
  field_simp [hv.ne', hw.ne', hu.ne', (add_pos hv hw).ne']
  nlinarith

/-- The factored cubic allows only these roots, and its slope is nonzero
at each of them. This is the hypothesis needed for local implicit roots. -/
theorem c1_hopf_turning_simple {α β x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : c1_hopf_turning_cubic α β x = 0) (hy : c1_hopf_turning_cubic α β y = 0)
    (hz : c1_hopf_turning_cubic α β z = 0) :
    (∀ u, c1_hopf_turning_cubic α β u = 0 ↔ u = x ∨ u = y ∨ u = z) ∧
      0 < 3*x^2 + 2*α*x - 1 ∧ 3*y^2 + 2*α*y - 1 < 0 ∧
      0 < 3*z^2 + 2*α*z - 1 := by
  obtain ⟨hs, hp, _, hf⟩ := c1_hopf_turning_factor hxy hyz hx hy hz
  have hxz := hxy.trans hyz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    rw [hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]
  · have E : 3*x^2+2*α*x-1 = (x-y)*(x-z) := by
      linear_combination 2*x*hs - hp
    rw [E]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (sub_neg.mpr hxz)
  · have E : 3*y^2+2*α*y-1 = (y-x)*(y-z) := by
      linear_combination 2*y*hs - hp
    rw [E]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr hyz)
  · have E : 3*z^2+2*α*z-1 = (z-x)*(z-y) := by
      linear_combination 2*z*hs - hp
    rw [E]
    exact mul_pos (sub_pos.mpr hxz) (sub_pos.mpr hyz)

end KiteDynamics
