import Mathlib

/-!
# Orthogonal Two-Body Sectors — Pure Real-Algebraic Core (Sections 1–4)

Unconditional, calculus-free real-algebraic core for
`papers/isotropic-zero-error-schmidt/rank-five-orthogonal-residual-sectors`
(`main 2319786e` / `197ce2db` / `8ae674a0`, `28.90`):

1. **Section 1 (`z_star_purity_endpoint_min`)**: Concavity/endpoint reduction of the
   two-body `Z₁Z₂` purity lower bound for `h ≤ 1/4` to `min B₀ B_h`.
2. **Section 2 (`w_star_endpoint_min`)**: Concavity/endpoint reduction of the orthogonal
   single-single double-flip bound `√(8ab) - 2√2 δ` for `h ≤ 1, m₂ ≥ 3`.
3. **Section 3 (`coupled_ellipse_triangle_bound`, `coupled_ellipse_cubic_bound`)**:
   Coupled ellipse triangle bound `q ≥ 1 - 2√2 h` and strict cubic exclusion test.
4. **Section 4 (`shared_axis_paired_ineq`, `shared_axis_triangle_bound`,
   `shared_axis_sharper_ineq`, `shared_axis_test1_paired`, `shared_axis_test2_sharper`,
   `shared_axis_test3_coupled_kappa0`)**:
   Shared Pauli-axis and imbalance-sensitive cross-error inequalities and all three
   candidate-dependent strict endpoint exclusion tests.
-/

namespace IsotropicZeroErrorSchmidt.OrthogonalSectors

/-! ## Helper: Elementary Rational Convexity Identity -/

/-- For `c > 0`, `b ≥ 0`, `0 ≤ δ ≤ h`, the convex function `φ(δ) = δ² / (c + b δ)` satisfies
`φ(δ) ≤ (δ / h) · φ(h)`, i.e. `δ² / (c + b δ) ≤ δ · h / (c + b h)`. -/
lemma sq_div_affine_secant {c b h δ : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) :
    δ ^ 2 / (c + b * δ) ≤ δ * h / (c + b * h) := by
  have h1 : 0 < c + b * δ := by nlinarith
  have h2 : 0 < c + b * h := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : δ * h * (c + b * δ) - δ ^ 2 * (c + b * h) = c * δ * (h - δ) := by ring
  have hnn : 0 ≤ c * δ * (h - δ) := mul_nonneg (mul_nonneg hc.le hδ0) (sub_nonneg.mpr hδh)
  linarith only [hdiff, hnn]

/-! ## Section 1: `Z₁Z₂` Two-Body Purity Endpoint Reduction (`h ≤ 1/4`) -/

/-- **Section 1 endpoint reduction**: For `0 ≤ h ≤ 1/4`, `0 ≤ δ ≤ h`, `0 ≤ p ≤ h - δ`,
`0 ≤ d`, the two-body purity expression
`1 - 4p + 6p² + 2 max(0, d/2 - δ)² - (m3 + 2δ)² - (m4 + 2δ)²` is bounded below by
`min B₀ B_h`, where
`B₀ = 1 - 4h + 6h² + d²/2 - m3² - m4²` and
`B_h = 1 + 2 max(0, d/2 - h)² - (m3 + 2h)² - (m4 + 2h)²`. -/
theorem z_star_purity_endpoint_min {h δ p d m3 m4 : ℝ}
    (hh0 : 0 ≤ h) (hh14 : h ≤ 1 / 4) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h)
    (_hp0 : 0 ≤ p) (hph : p ≤ h - δ) (hd0 : 0 ≤ d) :
    min (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m3 ^ 2 - m4 ^ 2)
        (1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m3 + 2 * h) ^ 2 - (m4 + 2 * h) ^ 2) ≤
      1 - 4 * p + 6 * p ^ 2 + 2 * (max 0 (d / 2 - δ)) ^ 2 - (m3 + 2 * δ) ^ 2 - (m4 + 2 * δ) ^ 2 := by
  have hp_step :
      1 - 4 * (h - δ) + 6 * (h - δ) ^ 2 ≤ 1 - 4 * p + 6 * p ^ 2 := by
    have hfac :
        (1 - 4 * p + 6 * p ^ 2) - (1 - 4 * (h - δ) + 6 * (h - δ) ^ 2) =
          (h - δ - p) * (4 - 6 * (p + (h - δ))) := by ring
    nlinarith
  set B0 : ℝ := 1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m3 ^ 2 - m4 ^ 2
  set Bh : ℝ := 1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m3 + 2 * h) ^ 2 - (m4 + 2 * h) ^ 2
  set gδ : ℝ :=
    1 - 4 * (h - δ) + 6 * (h - δ) ^ 2 + 2 * (max 0 (d / 2 - δ)) ^ 2 -
      (m3 + 2 * δ) ^ 2 - (m4 + 2 * δ) ^ 2
  suffices hmin : min B0 Bh ≤ gδ by linarith
  by_cases hh_zero : h = 0
  · subst hh_zero
    have hδ_zero : δ = 0 := by linarith
    subst hδ_zero
    have hmax : max (0 : ℝ) (d / 2 - 0) = d / 2 := by rw [sub_zero, max_eq_right (by linarith)]
    refine le_trans (min_le_left _ _) ?_
    simp only [B0, gδ, hmax]
    ring_nf; linarith
  have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
  suffices hconv : (h - δ) * B0 + δ * Bh ≤ h * gδ by
    have hle1 : min B0 Bh ≤ B0 := min_le_left _ _
    have hle2 : min B0 Bh ≤ Bh := min_le_right _ _
    have hmul : h * min B0 Bh ≤ h * gδ := by nlinarith
    exact le_of_mul_le_mul_left hmul hh_pos
  by_cases hdh : h ≤ d / 2
  · have hmax_h : max (0 : ℝ) (d / 2 - h) = d / 2 - h := max_eq_right (by linarith)
    have hmax_δ : max (0 : ℝ) (d / 2 - δ) = d / 2 - δ := max_eq_right (by linarith)
    simp only [B0, Bh, gδ, hmax_h, hmax_δ]
    have hid :
        h * (1 - 4 * (h - δ) + 6 * (h - δ) ^ 2 + 2 * (d / 2 - δ) ^ 2 -
              (m3 + 2 * δ) ^ 2 - (m4 + 2 * δ) ^ 2) -
          ((h - δ) * (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m3 ^ 2 - m4 ^ 2) +
            δ * (1 + 2 * (d / 2 - h) ^ 2 - (m3 + 2 * h) ^ 2 - (m4 + 2 * h) ^ 2)) = 0 := by ring
    linarith
  · have hdh' : d / 2 < h := lt_of_not_ge hdh
    have hmax_h : max (0 : ℝ) (d / 2 - h) = 0 := max_eq_left (by linarith)
    by_cases hδd : δ ≤ d / 2
    · have hmax_δ : max (0 : ℝ) (d / 2 - δ) = d / 2 - δ := max_eq_right (by linarith)
      simp only [B0, Bh, gδ, hmax_h, hmax_δ]
      have hid :
          h * (1 - 4 * (h - δ) + 6 * (h - δ) ^ 2 + 2 * (d / 2 - δ) ^ 2 -
                (m3 + 2 * δ) ^ 2 - (m4 + 2 * δ) ^ 2) -
            ((h - δ) * (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m3 ^ 2 - m4 ^ 2) +
              δ * (1 + 2 * (0 : ℝ) ^ 2 - (m3 + 2 * h) ^ 2 - (m4 + 2 * h) ^ 2)) =
            2 * δ * (h - d / 2) ^ 2 := by ring
      nlinarith
    · have hδd' : d / 2 < δ := lt_of_not_ge hδd
      have hmax_δ : max (0 : ℝ) (d / 2 - δ) = 0 := max_eq_left (by linarith)
      simp only [B0, Bh, gδ, hmax_h, hmax_δ]
      have hid :
          h * (1 - 4 * (h - δ) + 6 * (h - δ) ^ 2 + 2 * (0 : ℝ) ^ 2 -
                (m3 + 2 * δ) ^ 2 - (m4 + 2 * δ) ^ 2) -
            ((h - δ) * (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m3 ^ 2 - m4 ^ 2) +
              δ * (1 + 2 * (0 : ℝ) ^ 2 - (m3 + 2 * h) ^ 2 - (m4 + 2 * h) ^ 2)) =
            2 * (h - δ) * (δ * h - (d / 2) ^ 2) := by ring
      have hprod : (d / 2) ^ 2 ≤ δ * h := by nlinarith
      nlinarith

/-! ## Section 2: Orthogonal Double-Flip Endpoint Reduction (`h ≤ 1, m₂ ≥ 3`) -/

/-- **Section 2 endpoint reduction**: For `0 ≤ h ≤ 1`, `0 ≤ d`, `d/2 + h ≤ 1`, `0 ≤ δ ≤ h`,
`0 ≤ p ≤ h - δ`, `a + b + p = 1`, `|a - b| ≤ d/2 + δ`, we have
`min (√(2(1-h)² - d²/2)) (√(2(1 - (d/2 + h)²)) - 2√2 h) ≤ √(8ab) - 2√2 δ`. -/
theorem w_star_endpoint_min {h d δ p a b : ℝ}
    (hh0 : 0 ≤ h) (_hh1 : h ≤ 1) (hd0 : 0 ≤ d) (hdh1 : d / 2 + h ≤ 1)
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (_hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (habp : a + b + p = 1) (hdiff : |a - b| ≤ d / 2 + δ) :
    min (Real.sqrt (2 * (1 - h) ^ 2 - d ^ 2 / 2))
        (Real.sqrt (2 * (1 - (d / 2 + h) ^ 2)) - 2 * Real.sqrt 2 * h) ≤
      Real.sqrt (8 * a * b) - 2 * Real.sqrt 2 * δ := by
  set L0 : ℝ := 2 * (1 - h) ^ 2 - d ^ 2 / 2
  set Lh : ℝ := 2 * (1 - (d / 2 + h) ^ 2)
  set Lδ : ℝ := 2 * ((1 - h + δ) ^ 2 - (d / 2 + δ) ^ 2)
  have h8ab : Lδ ≤ 8 * a * b := by
    have h1 : 8 * a * b = 2 * ((1 - p) ^ 2 - (a - b) ^ 2) := by
      have : a + b = 1 - p := by linarith
      nlinarith
    have h2 : (a - b) ^ 2 ≤ (d / 2 + δ) ^ 2 := by
      have hsq : |a - b| ^ 2 ≤ (d / 2 + δ) ^ 2 := by nlinarith [abs_nonneg (a - b)]
      simpa [sq_abs] using hsq
    have h3 : (1 - h + δ) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith
    dsimp only [Lδ]; linarith only [h1, h2, h3]
  have hL0_nn : 0 ≤ L0 := by
    have : L0 = 2 * (1 - h - d / 2) * (1 - h + d / 2) := by simp only [L0]; ring
    nlinarith
  have hLh_nn : 0 ≤ Lh := by
    have : Lh = 2 * (1 - (d / 2 + h)) * (1 + (d / 2 + h)) := by simp only [Lh]; ring
    nlinarith
  have hsqrt_le : Real.sqrt Lδ ≤ Real.sqrt (8 * a * b) := Real.sqrt_le_sqrt h8ab
  by_cases hh_zero : h = 0
  · subst hh_zero
    have hδ_zero : δ = 0 := by linarith
    subst hδ_zero
    have hEq : Lδ = L0 := by simp only [Lδ, L0]; ring
    rw [hEq] at hsqrt_le
    refine le_trans (min_le_left _ _) ?_
    linarith
  have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
  have hLδ_aff : h * Lδ = (h - δ) * L0 + δ * Lh := by
    simp only [Lδ, L0, Lh]; ring
  have hsqrt_conc : (h - δ) * Real.sqrt L0 + δ * Real.sqrt Lh ≤ h * Real.sqrt Lδ := by
    have hLδ_nn : 0 ≤ Lδ := by nlinarith
    have hlhs_nn : 0 ≤ (h - δ) * Real.sqrt L0 + δ * Real.sqrt Lh := by positivity
    have hrhs_nn : 0 ≤ h * Real.sqrt Lδ := by positivity
    have hsq : ((h - δ) * Real.sqrt L0 + δ * Real.sqrt Lh) ^ 2 ≤ (h * Real.sqrt Lδ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLδ_nn]
      have hsq0 : Real.sqrt L0 ^ 2 = L0 := Real.sq_sqrt hL0_nn
      have hsqh : Real.sqrt Lh ^ 2 = Lh := Real.sq_sqrt hLh_nn
      have hsq_diff : 0 ≤ (Real.sqrt L0 - Real.sqrt Lh) ^ 2 := sq_nonneg _
      have hcross : 2 * Real.sqrt L0 * Real.sqrt Lh ≤ L0 + Lh := by nlinarith
      have hexp :
          ((h - δ) * Real.sqrt L0 + δ * Real.sqrt Lh) ^ 2 =
            (h - δ) ^ 2 * L0 + δ ^ 2 * Lh + (h - δ) * δ * (2 * Real.sqrt L0 * Real.sqrt Lh) := by
        nlinarith [hsq0, hsqh]
      have hbound :
          (h - δ) ^ 2 * L0 + δ ^ 2 * Lh + (h - δ) * δ * (L0 + Lh) =
            h * ((h - δ) * L0 + δ * Lh) := by ring
      have hprod : (h - δ) * δ * (2 * Real.sqrt L0 * Real.sqrt Lh) ≤ (h - δ) * δ * (L0 + Lh) :=
        mul_le_mul_of_nonneg_left hcross (mul_nonneg (by linarith only [hδh]) hδ0)
      have hhL : h * ((h - δ) * L0 + δ * Lh) = h ^ 2 * Lδ := by linear_combination -h * hLδ_aff
      linarith only [hexp, hbound, hprod, hhL]
    nlinarith
  have hcomb :
      (h - δ) * Real.sqrt L0 + δ * (Real.sqrt Lh - 2 * Real.sqrt 2 * h) ≤
        h * (Real.sqrt Lδ - 2 * Real.sqrt 2 * δ) := by linarith
  have hle1 : min (Real.sqrt L0) (Real.sqrt Lh - 2 * Real.sqrt 2 * h) ≤ Real.sqrt L0 :=
    min_le_left _ _
  have hle2 :
      min (Real.sqrt L0) (Real.sqrt Lh - 2 * Real.sqrt 2 * h) ≤
        Real.sqrt Lh - 2 * Real.sqrt 2 * h := min_le_right _ _
  have hmul :
      h * min (Real.sqrt L0) (Real.sqrt Lh - 2 * Real.sqrt 2 * h) ≤
        h * (Real.sqrt Lδ - 2 * Real.sqrt 2 * δ) := by nlinarith
  have hres := le_of_mul_le_mul_left hmul hh_pos
  linarith

/-! ## Section 3: Coupled Ellipse & Cubic Bound -/

set_option maxHeartbeats 800000 in
/-- **Section 3 triangle bound**: From `(1 - p)² ≤ (z + e₁)² + (w / √2 + e₂)²`,
`z² + w² ≤ q²`, `e₁ = p + 2δ`, `e₂ = 2δ`, `0 ≤ δ ≤ h`, `0 ≤ p ≤ h - δ`, we get
`1 - 2√2 h ≤ q`. -/
theorem coupled_ellipse_triangle_bound {h δ p z w q : ℝ}
    (_hh0 : 0 ≤ h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hq0 : 0 ≤ q) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (hell : (1 - p) ^ 2 ≤ (z + (p + 2 * δ)) ^ 2 + (w / Real.sqrt 2 + 2 * δ) ^ 2) :
    1 - 2 * Real.sqrt 2 * h ≤ q := by
  set e1 : ℝ := p + 2 * δ
  set e2 : ℝ := 2 * δ
  have he1_nn : 0 ≤ e1 := by positivity
  have he2_nn : 0 ≤ e2 := by positivity
  have hcs :
      (z + e1) ^ 2 + (w / Real.sqrt 2 + e2) ^ 2 ≤
        (q + Real.sqrt (e1 ^ 2 + e2 ^ 2)) ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiv_sq : (w / Real.sqrt 2) ^ 2 = w ^ 2 / 2 := by
      rw [div_pow, hsq2]
    have hcross : z * e1 + (w / Real.sqrt 2) * e2 ≤ q * Real.sqrt (e1 ^ 2 + e2 ^ 2) := by
      have hlhs_nn : 0 ≤ z * e1 + (w / Real.sqrt 2) * e2 := by positivity
      have hrhs_nn : 0 ≤ q * Real.sqrt (e1 ^ 2 + e2 ^ 2) := by positivity
      have hsq :
          (z * e1 + (w / Real.sqrt 2) * e2) ^ 2 ≤
            (q * Real.sqrt (e1 ^ 2 + e2 ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : (z * e1 + (w / Real.sqrt 2) * e2) ^ 2 ≤
            (z ^ 2 + (w / Real.sqrt 2) ^ 2) * (e1 ^ 2 + e2 ^ 2) := by
          have : 0 ≤ (z * e2 - (w / Real.sqrt 2) * e1) ^ 2 := sq_nonneg _
          nlinarith
        have h2 : z ^ 2 + (w / Real.sqrt 2) ^ 2 ≤ q ^ 2 := by
          rw [hdiv_sq]; nlinarith
        nlinarith [sq_nonneg e1, sq_nonneg e2]
      nlinarith
    have hsq_e : Real.sqrt (e1 ^ 2 + e2 ^ 2) ^ 2 = e1 ^ 2 + e2 ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hdiv_sq, hsq_e]
  have h1p : 1 - p ≤ q + Real.sqrt (e1 ^ 2 + e2 ^ 2) := by
    have hrhs_nn : 0 ≤ q + Real.sqrt (e1 ^ 2 + e2 ^ 2) := by positivity
    nlinarith
  have he1_le : e1 ≤ h + δ := by simp only [e1]; linarith
  have hsqrt_le : Real.sqrt (e1 ^ 2 + e2 ^ 2) ≤ (h - δ) + 2 * Real.sqrt 2 * δ := by
    have hrhs_nn : 0 ≤ (h - δ) + 2 * Real.sqrt 2 * δ := by
      have : 0 ≤ 2 * Real.sqrt 2 * δ := by positivity
      linarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : e1 ^ 2 + e2 ^ 2 ≤ ((h - δ) + 2 * Real.sqrt 2 * δ) ^ 2 := by
      have h1 : e1 ^ 2 + e2 ^ 2 ≤ (h + δ) ^ 2 + (2 * δ) ^ 2 := by
        simp only [e2]; nlinarith
      have h2 : ((h - δ) + 2 * Real.sqrt 2 * δ) ^ 2 - ((h + δ) ^ 2 + (2 * δ) ^ 2) =
          4 * (Real.sqrt 2 - 1) * δ * (h - δ) := by
        linear_combination 4 * δ ^ 2 * hsq2
      have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith only [Real.sqrt_nonneg 2, hsq2]
      have ht1 : 0 ≤ 4 * (Real.sqrt 2 - 1) * δ * (h - δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs2_ge)) hδ0) (sub_nonneg.mpr hδh)
      linarith only [h1, h2, ht1]
    exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩
  have h2 : 1 - 2 * Real.sqrt 2 * h ≤ 1 - h + δ - ((h - δ) + 2 * Real.sqrt 2 * δ) := by
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Section 3 coupled ellipse cubic exclusion**:
Under `0 < h`, `0 ≤ δ ≤ h`, `0 ≤ p ≤ h - δ`, `0 ≤ z, w, q`, `z² + w² ≤ q²`,
`(1 - p)² ≤ (z + p + 2δ)² + (w / √2 + 2δ)²`,
if `q < 1 - 2h` and `(q + 2h)² + 4 h² (1 + q / (q + 4h)) < 1`, then `False`. -/
theorem coupled_ellipse_cubic_bound {h δ p z w q : ℝ}
    (hh_pos : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hq0 : 0 ≤ q) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (hell : (1 - p) ^ 2 ≤ (z + (p + 2 * δ)) ^ 2 + (w / Real.sqrt 2 + 2 * δ) ^ 2)
    (hq_lt : q < 1 - 2 * h)
    (hcub : (q + 2 * h) ^ 2 + 4 * h ^ 2 * (1 + q / (q + 4 * h)) < 1) :
    False := by
  set e1 : ℝ := p + 2 * δ
  set e2 : ℝ := 2 * δ
  have he1_ge : e2 ≤ e1 := by simp only [e1, e2]; linarith
  have he1_le : e1 ≤ h + δ := by simp only [e1]; linarith
  have hquad_e1 :
      (1 - p) ^ 2 ≤ (q + e1) ^ 2 + e2 ^ 2 * (1 + q / (q + 2 * e1)) := by
    by_cases hq_zero : q = 0
    · subst hq_zero
      have hz_zero : z = 0 := by nlinarith
      have hw_zero : w = 0 := by nlinarith
      subst hz_zero; subst hw_zero
      simp only [zero_div, add_zero, mul_one, zero_add] at hell ⊢
      simpa [e1, e2] using hell
    have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    have hden_pos : 0 < q + 2 * e1 := by linarith
    have hz_le_q : z ≤ q := by nlinarith
    have hz_sharp : 2 * q * z ≤ 2 * q ^ 2 - w ^ 2 := by
      have : (q + z) * (q - z) = q ^ 2 - z ^ 2 := by ring
      nlinarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiv_sq : (w / Real.sqrt 2) ^ 2 = w ^ 2 / 2 := by rw [div_pow, hsq2]
    have h2e2 : 2 * (w / Real.sqrt 2) * e2 = Real.sqrt 2 * e2 * w := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2_ne]; linear_combination -w * e2 * hsq2
    have hexp :
        (z + e1) ^ 2 + (w / Real.sqrt 2 + e2) ^ 2 ≤
          (q + e1) ^ 2 + e2 ^ 2 - (1 / 2 + e1 / q) * w ^ 2 + Real.sqrt 2 * e2 * w := by
      have he1z : 2 * e1 * z ≤ 2 * e1 * q - (e1 / q) * w ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hz_sharp (show 0 ≤ e1 by linarith)
        have : (e1 / q) * w ^ 2 = e1 * w ^ 2 / q := by ring
        rw [this, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hq_pos]
        nlinarith
      nlinarith [hdiv_sq, h2e2, hzw]
    have hcomp :
        -(1 / 2 + e1 / q) * w ^ 2 + Real.sqrt 2 * e2 * w ≤ e2 ^ 2 * (q / (q + 2 * e1)) := by
      have h1 : 1 / 2 + e1 / q = (q + 2 * e1) / (2 * q) := by field_simp
      rw [h1]
      have hcs :
          0 ≤ ((q + 2 * e1) * w - Real.sqrt 2 * q * e2) ^ 2 := sq_nonneg _
      have hcs' :
          0 ≤ (q + 2 * e1) ^ 2 * w ^ 2 - 2 * Real.sqrt 2 * q * e2 * (q + 2 * e1) * w +
                2 * q ^ 2 * e2 ^ 2 := by
        have hid : (q + 2 * e1) ^ 2 * w ^ 2 - 2 * Real.sqrt 2 * q * e2 * (q + 2 * e1) * w +
            2 * q ^ 2 * e2 ^ 2 = ((q + 2 * e1) * w - Real.sqrt 2 * q * e2) ^ 2 +
            (2 - (Real.sqrt 2) ^ 2) * q ^ 2 * e2 ^ 2 := by ring
        rw [hid, hsq2]; linarith only [hcs]
      have hdiv :
          Real.sqrt 2 * e2 * w - (q + 2 * e1) / (2 * q) * w ^ 2 ≤
            e2 ^ 2 * (q / (q + 2 * e1)) := by
        rw [sub_le_iff_le_add]
        have hden2 : 0 < 2 * q * (q + 2 * e1) := by positivity
        rw [← mul_le_mul_iff_right₀ hden2]
        have hL : Real.sqrt 2 * e2 * w * (2 * q * (q + 2 * e1)) =
            2 * Real.sqrt 2 * q * e2 * (q + 2 * e1) * w := by ring
        have hR : (e2 ^ 2 * (q / (q + 2 * e1)) + (q + 2 * e1) / (2 * q) * w ^ 2) *
              (2 * q * (q + 2 * e1)) =
            2 * q ^ 2 * e2 ^ 2 + (q + 2 * e1) ^ 2 * w ^ 2 := by
          field_simp
        linarith
      linarith
    have hfin : (q + e1) ^ 2 + e2 ^ 2 + e2 ^ 2 * (q / (q + 2 * e1)) =
        (q + e1) ^ 2 + e2 ^ 2 * (1 + q / (q + 2 * e1)) := by ring
    linarith
  have hmono :
      (q + e1) ^ 2 + e2 ^ 2 * (1 + q / (q + 2 * e1)) ≤
        (q + (h + δ)) ^ 2 + e2 ^ 2 * (1 + q / (q + 2 * (h + δ))) := by
    by_cases hq_zero : q = 0
    · subst hq_zero
      simp only [zero_div, add_zero, mul_one, zero_add]
      nlinarith
    have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    have hden1 : 0 < q + 2 * e1 := by linarith
    have hden_hd : 0 < q + 2 * (h + δ) := by linarith
    have hdiff :
        ((q + (h + δ)) ^ 2 + e2 ^ 2 * (1 + q / (q + 2 * (h + δ)))) -
          ((q + e1) ^ 2 + e2 ^ 2 * (1 + q / (q + 2 * e1))) =
        ((h + δ) - e1) *
          ((2 * q + (h + δ) + e1) -
            2 * e2 ^ 2 * q / ((q + 2 * (h + δ)) * (q + 2 * e1))) := by
      field_simp; ring
    rw [← sub_nonneg, hdiff]
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have h1 : 4 * e2 ^ 2 ≤ (q + 2 * (h + δ)) * (q + 2 * e1) := by nlinarith
    nlinarith
  have h1p_sq : (1 - h + δ) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith
  have hδ_ineq :
      (1 - h + δ) ^ 2 ≤
        (q + h + δ) ^ 2 + 4 * δ ^ 2 * (1 + q / (q + 2 * h + 2 * δ)) := by
    have he2sq : e2 ^ 2 = 4 * δ ^ 2 := by simp only [e2]; ring
    have h1 : q + (h + δ) = q + h + δ := by ring
    have h2 : q + 2 * (h + δ) = q + 2 * h + 2 * δ := by ring
    rw [he2sq, h1, h2] at hmono
    linarith
  have hsec := sq_div_affine_secant (c := q + 2 * h) (b := 2) (h := h) (δ := δ)
    (by linarith) (by norm_num) hδ0 hδh
  have hsec_mul :
      4 * q * (δ ^ 2 / (q + 2 * h + 2 * δ)) ≤ 4 * q * (δ * h / (q + 4 * h)) := by
    have : q + 2 * h + 2 * h = q + 4 * h := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hsec (by positivity)
  have hF0 : 0 < (1 - 2 * h - q) * (1 + q) := by nlinarith
  have hFh :
      0 < (1 - 2 * h - q) * (1 + q + 2 * h) - 4 * h ^ 2 - 4 * q * (h ^ 2 / (q + 4 * h)) := by
    have hEq :
        1 - ((q + 2 * h) ^ 2 + 4 * h ^ 2 * (1 + q / (q + 4 * h))) =
          (1 - 2 * h - q) * (1 + q + 2 * h) - 4 * h ^ 2 - 4 * q * (h ^ 2 / (q + 4 * h)) := by
      ring
    linarith
  have hFδ_le :
      (1 - 2 * h - q) * (1 + q + 2 * δ) - 4 * δ ^ 2 -
          4 * q * (δ ^ 2 / (q + 2 * h + 2 * δ)) ≤ 0 := by
    have hEq :
        (1 - h + δ) ^ 2 - ((q + h + δ) ^ 2 + 4 * δ ^ 2 * (1 + q / (q + 2 * h + 2 * δ))) =
          (1 - 2 * h - q) * (1 + q + 2 * δ) - 4 * δ ^ 2 -
            4 * q * (δ ^ 2 / (q + 2 * h + 2 * δ)) := by ring
    linarith
  have hcomb :
      (h - δ) * ((1 - 2 * h - q) * (1 + q)) +
        δ * ((1 - 2 * h - q) * (1 + q + 2 * h) - 4 * h ^ 2 - 4 * q * (h ^ 2 / (q + 4 * h))) ≤
      h * ((1 - 2 * h - q) * (1 + q + 2 * δ) - 4 * δ ^ 2 -
            4 * q * (δ ^ 2 / (q + 2 * h + 2 * δ))) := by
    have hsec_h : h * (4 * q * (δ ^ 2 / (q + 2 * h + 2 * δ))) ≤
        h * (4 * q * (δ * h / (q + 4 * h))) :=
      mul_le_mul_of_nonneg_left hsec_mul (le_of_lt hh_pos)
    have h1 : δ * (4 * q * (h ^ 2 / (q + 4 * h))) = h * (4 * q * (δ * h / (q + 4 * h))) := by ring
    have h2 : 4 * h * δ ^ 2 ≤ 4 * δ * h ^ 2 := by
      have h0 : 0 ≤ 4 * h * δ * (h - δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hh_pos)) hδ0) (sub_nonneg.mpr hδh)
      linarith only [h0]
    have hlin :
        (h - δ) * ((1 - 2 * h - q) * (1 + q)) + δ * ((1 - 2 * h - q) * (1 + q + 2 * h)) =
          h * ((1 - 2 * h - q) * (1 + q + 2 * δ)) := by ring
    linarith only [hsec_h, h1, h2, hlin]
  have hpos_lhs :
      0 < (h - δ) * ((1 - 2 * h - q) * (1 + q)) +
        δ * ((1 - 2 * h - q) * (1 + q + 2 * h) - 4 * h ^ 2 - 4 * q * (h ^ 2 / (q + 4 * h))) := by
    by_cases hδ_zero : δ = 0
    · subst hδ_zero
      simp only [sub_zero, zero_mul, add_zero]
      exact mul_pos hh_pos hF0
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      have h1 : 0 ≤ (h - δ) * ((1 - 2 * h - q) * (1 + q)) :=
        mul_nonneg (sub_nonneg.mpr hδh) (le_of_lt hF0)
      have h2 : 0 < δ * ((1 - 2 * h - q) * (1 + q + 2 * h) - 4 * h ^ 2 - 4 * q * (h ^ 2 / (q + 4 * h))) :=
        mul_pos hδ_pos hFh
      linarith only [h1, h2]
  have hrhs_le :
      h * ((1 - 2 * h - q) * (1 + q + 2 * δ) - 4 * δ ^ 2 -
            4 * q * (δ ^ 2 / (q + 2 * h + 2 * δ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh_pos) hFδ_le
  linarith only [hcomb, hpos_lhs, hrhs_le]

/-! ## Section 4: Shared Pauli Axis & Imbalance-Sensitive Cross Errors -/

/-- **Section 4 paired inequality**: From `r² + T² = R₀²`, `0 ≤ s ≤ 1`, `r ≤ Z`,
`W ≥ T √s - E`, `W ≥ T √(2-s) - 2E`, we get `T² ≤ (W + 3E/2)² + E²/4` and
`R₀² ≤ Z² + (W + 3E/2)² + E²/4`. -/
theorem shared_axis_paired_ineq {R0 r T W E Z s : ℝ}
    (hr0 : 0 ≤ r) (hT0 : 0 ≤ T) (hW0 : 0 ≤ W) (hE0 : 0 ≤ E) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hrT : r ^ 2 + T ^ 2 = R0 ^ 2) (hrZ : r ≤ Z)
    (hW1 : T * Real.sqrt s - E ≤ W) (hW2 : T * Real.sqrt (2 - s) - 2 * E ≤ W) :
    T ^ 2 ≤ (W + 3 * E / 2) ^ 2 + E ^ 2 / 4 ∧
      R0 ^ 2 ≤ Z ^ 2 + (W + 3 * E / 2) ^ 2 + E ^ 2 / 4 := by
  have h1 : (T * Real.sqrt s) ^ 2 ≤ (W + E) ^ 2 := by
    have : 0 ≤ T * Real.sqrt s := by positivity
    nlinarith
  have h2 : (T * Real.sqrt (2 - s)) ^ 2 ≤ (W + 2 * E) ^ 2 := by
    have : 0 ≤ T * Real.sqrt (2 - s) := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt hs0] at h1
  rw [mul_pow, Real.sq_sqrt (by linarith)] at h2
  have hT_bd : T ^ 2 ≤ (W + 3 * E / 2) ^ 2 + E ^ 2 / 4 := by nlinarith
  have hr_sq : r ^ 2 ≤ Z ^ 2 := by nlinarith
  exact ⟨hT_bd, by linarith⟩

set_option maxHeartbeats 800000 in
/-- **Section 4 triangle bound**: From `R₀² ≤ (z + p + 2δ)² + (w/√2 + 3E/2)² + E²/4`,
`z² + w² ≤ q²`, `0 ≤ E ≤ δ ≤ h ≤ 1`, `0 ≤ p ≤ h - δ`, we get
`min (1 - 2h) (√(1 - h²/4) - 5h/2) ≤ q`. -/
theorem shared_axis_triangle_bound {h δ p z w q E : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h)
    (hp0 : 0 ≤ p) (hph : p ≤ h - δ) (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hq0 : 0 ≤ q)
    (hE0 : 0 ≤ E) (hEδ : E ≤ δ) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (hpair : (1 - p) ^ 2 ≤ (z + (p + 2 * δ)) ^ 2 + (w / Real.sqrt 2 + 3 * E / 2) ^ 2 + E ^ 2 / 4) :
    min (1 - 2 * h) (Real.sqrt (1 - h ^ 2 / 4) - 5 * h / 2) ≤ q := by
  set e1 : ℝ := p + 2 * δ
  set e2 : ℝ := 3 * δ / 2
  have hpair' : (1 - p) ^ 2 - δ ^ 2 / 4 ≤ (z + e1) ^ 2 + (w / Real.sqrt 2 + e2) ^ 2 := by
    have hE_sq : E ^ 2 ≤ δ ^ 2 := by nlinarith
    have hW_le : (w / Real.sqrt 2 + 3 * E / 2) ^ 2 ≤ (w / Real.sqrt 2 + e2) ^ 2 := by
      have : 0 ≤ w / Real.sqrt 2 := by positivity
      simp only [e2]; nlinarith
    linarith
  have hcs :
      (z + e1) ^ 2 + (w / Real.sqrt 2 + e2) ^ 2 ≤ (q + Real.sqrt (e1 ^ 2 + e2 ^ 2)) ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiv_sq : (w / Real.sqrt 2) ^ 2 = w ^ 2 / 2 := by rw [div_pow, hsq2]
    have hcross : z * e1 + (w / Real.sqrt 2) * e2 ≤ q * Real.sqrt (e1 ^ 2 + e2 ^ 2) := by
      have hlhs_nn : 0 ≤ z * e1 + (w / Real.sqrt 2) * e2 := by positivity
      have hrhs_nn : 0 ≤ q * Real.sqrt (e1 ^ 2 + e2 ^ 2) := by positivity
      have hsq :
          (z * e1 + (w / Real.sqrt 2) * e2) ^ 2 ≤ (q * Real.sqrt (e1 ^ 2 + e2 ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 : (z * e1 + (w / Real.sqrt 2) * e2) ^ 2 ≤
            (z ^ 2 + (w / Real.sqrt 2) ^ 2) * (e1 ^ 2 + e2 ^ 2) := by
          have : 0 ≤ (z * e2 - (w / Real.sqrt 2) * e1) ^ 2 := sq_nonneg _
          nlinarith
        have h2 : z ^ 2 + (w / Real.sqrt 2) ^ 2 ≤ q ^ 2 := by rw [hdiv_sq]; nlinarith
        nlinarith [sq_nonneg e1, sq_nonneg e2]
      nlinarith
    have hsq_e : Real.sqrt (e1 ^ 2 + e2 ^ 2) ^ 2 = e1 ^ 2 + e2 ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hdiv_sq, hsq_e]
  have hrad_le : Real.sqrt ((1 - h + δ) ^ 2 - δ ^ 2 / 4) ≤ q + Real.sqrt (e1 ^ 2 + e2 ^ 2) := by
    have h1 : (1 - h + δ) ^ 2 - δ ^ 2 / 4 ≤ (1 - p) ^ 2 - δ ^ 2 / 4 := by nlinarith
    have hrhs_nn : 0 ≤ q + Real.sqrt (e1 ^ 2 + e2 ^ 2) := by positivity
    exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, by linarith⟩
  have he_le : Real.sqrt (e1 ^ 2 + e2 ^ 2) ≤ (h - δ) + 5 * δ / 2 := by
    have hrhs_nn : 0 ≤ (h - δ) + 5 * δ / 2 := by linarith
    have hsq : e1 ^ 2 + e2 ^ 2 ≤ ((h - δ) + 5 * δ / 2) ^ 2 := by
      have he1_nn : 0 ≤ e1 := by dsimp only [e1]; linarith only [hp0, hδ0]
      have h1 : e1 ≤ h + δ := by dsimp only [e1]; linarith only [hph]
      have h1sq : e1 ^ 2 ≤ (h + δ) ^ 2 := by nlinarith only [he1_nn, h1]
      have h2sq : e2 ^ 2 ≤ (3 * δ / 2) ^ 2 := le_refl _
      have hid : ((h - δ) + 5 * δ / 2) ^ 2 - ((h + δ) ^ 2 + (3 * δ / 2) ^ 2) = δ * (h - δ) := by ring
      have hnn : 0 ≤ δ * (h - δ) := mul_nonneg hδ0 (sub_nonneg.mpr hδh)
      linarith only [h1sq, h2sq, hid, hnn]
    exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩
  by_cases hh_zero : h = 0
  · subst hh_zero
    have hδ_zero : δ = 0 := by linarith
    subst hδ_zero
    have h1 : Real.sqrt ((1 - 0 + 0) ^ 2 - 0 ^ 2 / 4) = 1 := by norm_num
    refine le_trans (min_le_left _ _) ?_
    linarith
  have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
  have hconc :
      (h - δ) * (1 - h) + δ * Real.sqrt (1 - h ^ 2 / 4) ≤
        h * Real.sqrt ((1 - h + δ) ^ 2 - δ ^ 2 / 4) := by
    have hnn_in : 0 ≤ (1 - h + δ) ^ 2 - δ ^ 2 / 4 := by nlinarith
    have hnn_end : 0 ≤ 1 - h ^ 2 / 4 := by nlinarith
    have hlhs_nn : 0 ≤ (h - δ) * (1 - h) + δ * Real.sqrt (1 - h ^ 2 / 4) := by
      have : 0 ≤ (h - δ) * (1 - h) := by nlinarith
      have : 0 ≤ δ * Real.sqrt (1 - h ^ 2 / 4) := by positivity
      linarith
    have hrhs_nn : 0 ≤ h * Real.sqrt ((1 - h + δ) ^ 2 - δ ^ 2 / 4) := by positivity
    have hsq :
        ((h - δ) * (1 - h) + δ * Real.sqrt (1 - h ^ 2 / 4)) ^ 2 ≤
          (h * Real.sqrt ((1 - h + δ) ^ 2 - δ ^ 2 / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn_in]
      have hsq_e : Real.sqrt (1 - h ^ 2 / 4) ^ 2 = 1 - h ^ 2 / 4 := Real.sq_sqrt hnn_end
      have hsr_le : Real.sqrt (1 - h ^ 2 / 4) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      have hident :
          h ^ 2 * ((1 - h + δ) ^ 2 - δ ^ 2 / 4) =
            (h - δ) ^ 2 * (1 - h) ^ 2 + δ ^ 2 * (1 - h ^ 2 / 4) +
              2 * (h - δ) * δ * (1 - h) := by ring
      have hsimp :
          (h - δ) ^ 2 * (1 - h) ^ 2 + δ ^ 2 * (1 - h ^ 2 / 4) +
              2 * (h - δ) * δ * (1 - h) * Real.sqrt (1 - h ^ 2 / 4) ≤
            (h - δ) ^ 2 * (1 - h) ^ 2 + δ ^ 2 * (1 - h ^ 2 / 4) +
              2 * (h - δ) * δ * (1 - h) := by
        have hcoef : 0 ≤ 2 * (h - δ) * δ * (1 - h) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hδh)) hδ0) (sub_nonneg.mpr hh1)
        nlinarith only [hcoef, hsr_le]
      have hexp :
          ((h - δ) * (1 - h) + δ * Real.sqrt (1 - h ^ 2 / 4)) ^ 2 =
            (h - δ) ^ 2 * (1 - h) ^ 2 + δ ^ 2 * (1 - h ^ 2 / 4) +
              2 * (h - δ) * δ * (1 - h) * Real.sqrt (1 - h ^ 2 / 4) := by
        linear_combination δ ^ 2 * hsq_e
      linarith only [hexp, hsimp, hident]
    nlinarith
  have hlin :
      (h - δ) * (1 - 2 * h) + δ * (Real.sqrt (1 - h ^ 2 / 4) - 5 * h / 2) ≤
        h * (Real.sqrt ((1 - h + δ) ^ 2 - δ ^ 2 / 4) - ((h - δ) + 5 * δ / 2)) := by
    have : (h - δ) * (1 - h) - h * (h - δ) - h * (5 * δ / 2) =
        (h - δ) * (1 - 2 * h) - δ * (5 * h / 2) := by ring
    linarith
  have hle1 : min (1 - 2 * h) (Real.sqrt (1 - h ^ 2 / 4) - 5 * h / 2) ≤ 1 - 2 * h :=
    min_le_left _ _
  have hle2 :
      min (1 - 2 * h) (Real.sqrt (1 - h ^ 2 / 4) - 5 * h / 2) ≤
        Real.sqrt (1 - h ^ 2 / 4) - 5 * h / 2 := min_le_right _ _
  have hmul :
      h * min (1 - 2 * h) (Real.sqrt (1 - h ^ 2 / 4) - 5 * h / 2) ≤
        h * (Real.sqrt ((1 - h + δ) ^ 2 - δ ^ 2 / 4) - ((h - δ) + 5 * δ / 2)) := by nlinarith
  have hres := le_of_mul_le_mul_left hmul hh_pos
  linarith

set_option maxHeartbeats 800000 in
/-- **Section 4 sharper shared-axis relation**:
Under `R₀ = 1 - p`, `r² + T² = R₀²`, `Z = z + p + 2δ`, `Z ≥ r + (R₀ - r) s`,
`w / √2 ≥ T √(2 - s) - 2E`, `0 ≤ δ ≤ h`, `0 ≤ p ≤ h - δ`, `0 ≤ E ≤ δ`, `w ≤ q`,
if `q < 1 - 2h`, then `R₀ / 2 ≤ Z` and `R₀² ≤ Z² + (w / 2 + √2 E)²`. -/
theorem shared_axis_sharper_ineq {h δ p z w q R0 r T E s : ℝ}
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (hz0 : 0 ≤ z) (_hw0 : 0 ≤ w) (hq0 : 0 ≤ q) (hwq : w ≤ q)
    (hr0 : 0 ≤ r) (hrR : r ≤ R0) (hT0 : 0 ≤ T) (hE0 : 0 ≤ E) (hEδ : E ≤ δ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hR0 : R0 = 1 - p) (hrT : r ^ 2 + T ^ 2 = R0 ^ 2)
    (hZ : r + (R0 - r) * s ≤ z + p + 2 * δ)
    (hW2 : T * Real.sqrt (2 - s) - 2 * E ≤ w / Real.sqrt 2)
    (hq_lt : q < 1 - 2 * h) :
    R0 / 2 ≤ z + p + 2 * δ ∧
      R0 ^ 2 ≤ (z + p + 2 * δ) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2 := by
  set Z : ℝ := z + p + 2 * δ
  have hh_lt : h < 1 / 2 := by linarith
  have hR0_ge : 1 - h + δ ≤ R0 := by linarith
  have hR0_nn : 0 ≤ R0 := by linarith
  have hZ_ge : R0 / 2 ≤ Z := by
    by_contra hlt
    have hlt' : Z < R0 / 2 := lt_of_not_ge hlt
    set U : ℝ := R0 - r
    set D0 : ℝ := R0 - Z
    have hU0 : 0 ≤ U := by linarith
    have hUR : U ≤ R0 := by linarith
    have hD0_ge : R0 / 2 < D0 := by linarith
    have hUs : D0 ≤ U * (1 - s) := by simp only [U, D0]; linarith
    have hUD : D0 ≤ U := by nlinarith
    have hT2s : (2 * R0 - U) * (U + D0) ≤ T ^ 2 * (2 - s) := by
      have hT2 : T ^ 2 = (2 * R0 - U) * U := by simp only [U]; nlinarith
      rw [hT2]
      have h1 : U + D0 ≤ U * (2 - s) := by linarith
      nlinarith
    have h32 : 3 / 2 * R0 ^ 2 ≤ (2 * R0 - U) * (U + D0) := by
      by_cases hU2Z : U ≤ 2 * Z
      · have hid : (2 * R0 - U) * (U + D0) - 2 * (R0 ^ 2 - Z ^ 2) = (U - D0) * (2 * Z - U) := by
          simp only [D0]; ring
        nlinarith
      · have hid : (2 * R0 - U) * (U + D0) - (2 * R0 ^ 2 - R0 * Z) = (R0 - U) * (U - Z) := by
          simp only [D0]; ring
        nlinarith
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hw_ge : Real.sqrt 3 * R0 - 2 * Real.sqrt 2 * E ≤ w := by
      have h1 : Real.sqrt 3 * R0 ≤ Real.sqrt 2 * (T * Real.sqrt (2 - s)) := by
        have hlhs_nn : 0 ≤ Real.sqrt 3 * R0 := by positivity
        have hrhs_nn : 0 ≤ Real.sqrt 2 * (T * Real.sqrt (2 - s)) := by positivity
        have hsq : (Real.sqrt 3 * R0) ^ 2 ≤ (Real.sqrt 2 * (T * Real.sqrt (2 - s))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hsq3, hsq2, Real.sq_sqrt (by linarith only [hs1])]
          linarith only [h32, hT2s]
        nlinarith
      have h2 : Real.sqrt 2 * (w / Real.sqrt 2) = w := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hs2_ne]
      have h3 := mul_le_mul_of_nonneg_left hW2 (Real.sqrt_nonneg 2)
      rw [mul_sub, h2] at h3
      linarith
    have hs3_ge : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3, hsq3]
    have hs2_le : Real.sqrt 2 ≤ (142 : ℝ) / 100 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
    have hcontra : 1 - 2 * h < w := by nlinarith
    linarith
  refine ⟨hZ_ge, ?_⟩
  by_cases hZR : R0 ≤ Z
  · have : R0 ^ 2 ≤ Z ^ 2 := by nlinarith
    nlinarith [sq_nonneg (w / 2 + Real.sqrt 2 * E)]
  · have hZR' : Z < R0 := lt_of_not_ge hZR
    set U : ℝ := R0 - r
    set D0 : ℝ := R0 - Z
    have hU0 : 0 ≤ U := by linarith
    have hUR : U ≤ R0 := by linarith
    have hUs : D0 ≤ U * (1 - s) := by simp only [U, D0]; linarith
    have hUD : D0 ≤ U := by nlinarith
    have hT2s : (2 * R0 - U) * (U + D0) ≤ T ^ 2 * (2 - s) := by
      have hT2 : T ^ 2 = (2 * R0 - U) * U := by simp only [U]; nlinarith
      rw [hT2]
      have h1 : U + D0 ≤ U * (2 - s) := by linarith
      nlinarith
    have hquad : 2 * (R0 ^ 2 - Z ^ 2) ≤ (2 * R0 - U) * (U + D0) := by
      have hid : (2 * R0 - U) * (U + D0) - 2 * (R0 ^ 2 - Z ^ 2) = (U - D0) * (2 * Z - U) := by
        simp only [D0]; ring
      nlinarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hW_sq : T ^ 2 * (2 - s) ≤ 2 * (w / 2 + Real.sqrt 2 * E) ^ 2 := by
      have h1 : 0 ≤ T * Real.sqrt (2 - s) := by positivity
      have h2 : T * Real.sqrt (2 - s) ≤ w / Real.sqrt 2 + 2 * E := by linarith
      have h3 : (T * Real.sqrt (2 - s)) ^ 2 ≤ (w / Real.sqrt 2 + 2 * E) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h3
      have hEq : (w / Real.sqrt 2 + 2 * E) ^ 2 = 2 * (w / 2 + Real.sqrt 2 * E) ^ 2 := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hmul : Real.sqrt 2 * (w / 2 + Real.sqrt 2 * E) = w / Real.sqrt 2 + 2 * E := by
          have h1 : w / Real.sqrt 2 = Real.sqrt 2 * (w / 2) := by
            rw [div_eq_iff hs2_ne]; linear_combination -(w / 2) * hsq2
          rw [h1]; linear_combination E * hsq2
        rw [← hmul, mul_pow, hsq2]
      linarith
    linarith

/-- Helper: From `0 ≤ κ ≤ |d/2 - r|`, `E² + (d/2 - r)² ≤ δ²`, `0 ≤ δ ≤ h`, `0 < h`,
we get `κ ≤ h` and `E² ≤ ((h² - κ²) / h²) * δ²`. -/
lemma imb_error_sq_le {h δ E κ dr : ℝ}
    (hh_pos : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h)
    (hκ0 : 0 ≤ κ) (hκ_le : κ ≤ |dr|) (hE_imb : E ^ 2 + dr ^ 2 ≤ δ ^ 2) :
    κ ≤ h ∧ E ^ 2 ≤ ((h ^ 2 - κ ^ 2) / h ^ 2) * δ ^ 2 := by
  have hκsq : κ ^ 2 ≤ dr ^ 2 := by
    have : κ ^ 2 ≤ |dr| ^ 2 := by nlinarith
    simpa [sq_abs] using this
  have hEκ : E ^ 2 + κ ^ 2 ≤ δ ^ 2 := by linarith
  have hκh : κ ≤ h := by nlinarith
  refine ⟨hκh, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < h ^ 2)]
  have h1 : E ^ 2 * h ^ 2 ≤ (δ ^ 2 - κ ^ 2) * h ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hEκ]) (sq_nonneg h)
  have h2 : 0 ≤ κ ^ 2 * (h ^ 2 - δ ^ 2) :=
    mul_nonneg (sq_nonneg κ) (by nlinarith only [hδ0, hδh])
  linarith only [h1, h2]

set_option maxHeartbeats 1600000 in
/-- **Section 4 Test 1 (Paired imbalance-sensitive endpoint test)**:
Under `0 < h`, `0 ≤ δ ≤ h`, `0 ≤ p ≤ h - δ`, `0 ≤ z, w, q`, `z² + w² ≤ q²`,
`r ≤ 1`, `r ≤ z + p + 2δ`, `d_lo ≤ d`, `0 ≤ E`, `E² + (d/2 - r)² ≤ δ²`,
`(1 - p)² ≤ (z + p + 2δ)² + (w / √2 + 3E/2)² + E²/4`,
for any `0 ≤ J < 1 - 2h`, setting `κ = max 0 (max (d_lo/2 - 1) (d_lo/2 - J - 2h))`
and `G = max 0 (h² - κ²)`, if
`(16 * (J + 2h)² + 40 * G) * (J + 4h) + 36 * G * J < 16 * (J + 4h)`, then `J < q`. -/
theorem shared_axis_test1_paired {h δ p z w q r d d_lo E J : ℝ}
    (hh_pos : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hq0 : 0 ≤ q) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (_hr1 : r ≤ 1) (hrZ : r ≤ z + p + 2 * δ) (hd_lo : d_lo ≤ d)
    (hE0 : 0 ≤ E) (hE_imb : E ^ 2 + (d / 2 - r) ^ 2 ≤ δ ^ 2)
    (hpair : (1 - p) ^ 2 ≤ (z + (p + 2 * δ)) ^ 2 + (w / Real.sqrt 2 + 3 * E / 2) ^ 2 + E ^ 2 / 4)
    (hJ0 : 0 ≤ J) (hJ_lt : J < 1 - 2 * h)
    (htest :
      let κ := max 0 (max (d_lo / 2 - 1) (d_lo / 2 - J - 2 * h))
      let G := max 0 (h ^ 2 - κ ^ 2)
      (16 * (J + 2 * h) ^ 2 + 40 * G) * (J + 4 * h) + 36 * G * J < 16 * (J + 4 * h)) :
    J < q := by
  by_contra hq_le
  have hq_le' : q ≤ J := not_lt.mp hq_le
  set κ : ℝ := max 0 (max (d_lo / 2 - 1) (d_lo / 2 - J - 2 * h))
  set G : ℝ := max 0 (h ^ 2 - κ ^ 2)
  set e1 : ℝ := p + 2 * δ
  have he1_nn : 0 ≤ e1 := by simp only [e1]; linarith
  have hzwJ : z ^ 2 + w ^ 2 ≤ J ^ 2 := by nlinarith only [hzw, hq0, hq_le']
  have hz_le_J : z ≤ J := by nlinarith only [hzwJ, hz0, hJ0, sq_nonneg w]
  have hκ0 : 0 ≤ κ := le_max_left _ _
  have hκ_le : κ ≤ |d / 2 - r| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (le_abs_self _)
  have ⟨hκh, hE_sq⟩ := imb_error_sq_le hh_pos hδ0 hδh hκ0 hκ_le hE_imb
  have hG_eq : G = h ^ 2 - κ ^ 2 := max_eq_right (by nlinarith)
  have hG_nn : 0 ≤ G := le_max_left _ _
  have hE_le_δ : E ≤ δ := by nlinarith [sq_nonneg (d / 2 - r)]
  -- Step 1: Complete square in w using z ≤ J - w²/(2J)
  have hquad_e1 :
      (1 - p) ^ 2 ≤ (J + e1) ^ 2 + E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * e1)) := by
    by_cases hJ_zero : J = 0
    · subst hJ_zero
      have hz0' : z = 0 := by nlinarith
      have hw0' : w = 0 := by nlinarith
      subst hz0'; subst hw0'
      simp only [zero_div, add_zero, mul_one, zero_add] at hpair ⊢
      have : (0 / Real.sqrt 2 + 3 * E / 2) ^ 2 + E ^ 2 / 4 = E ^ 2 / 4 + 9 / 4 * E ^ 2 := by ring
      linarith
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ_zero)
    have hden_pos : 0 < J + 2 * e1 := by linarith
    have hz_sharp : 2 * J * z ≤ 2 * J ^ 2 - w ^ 2 := by
      have hsq : 0 ≤ (J - z) ^ 2 := sq_nonneg (J - z)
      linarith only [hsq, hzwJ]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiv_sq : (w / Real.sqrt 2) ^ 2 = w ^ 2 / 2 := by rw [div_pow, hsq2]
    have h2e : 2 * (w / Real.sqrt 2) * (3 * E / 2) = 3 * Real.sqrt 2 / 2 * E * w := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hdiv : w / Real.sqrt 2 = Real.sqrt 2 * (w / 2) := by
        rw [div_eq_iff hs2_ne]; linear_combination -(w / 2) * hsq2
      rw [hdiv]; ring
    have he1z : 2 * e1 * z ≤ 2 * e1 * J - (e1 / J) * w ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hz_sharp (show 0 ≤ e1 by linarith)
      have : (e1 / J) * w ^ 2 = e1 * w ^ 2 / J := by ring
      rw [this, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hJ_pos]
      linarith only [hmul]
    have hexp :
        (z + e1) ^ 2 + (w / Real.sqrt 2 + 3 * E / 2) ^ 2 + E ^ 2 / 4 ≤
          (J + e1) ^ 2 + 5 / 2 * E ^ 2 - (1 / 2 + e1 / J) * w ^ 2 + 3 * Real.sqrt 2 / 2 * E * w := by
      have hlin :
          (z + e1) ^ 2 + (w / Real.sqrt 2 + 3 * E / 2) ^ 2 + E ^ 2 / 4 -
            ((J + e1) ^ 2 + 5 / 2 * E ^ 2 - (1 / 2 + e1 / J) * w ^ 2 + 3 * Real.sqrt 2 / 2 * E * w) =
          (z ^ 2 + w ^ 2 - J ^ 2) + (2 * e1 * z - (2 * e1 * J - e1 / J * w ^ 2)) := by
        linear_combination hdiv_sq + h2e
      linarith only [hlin, hzwJ, he1z]
    have hcomp :
        -(1 / 2 + e1 / J) * w ^ 2 + 3 * Real.sqrt 2 / 2 * E * w ≤
          9 / 4 * E ^ 2 * (J / (J + 2 * e1)) := by
      have h1 : 1 / 2 + e1 / J = (J + 2 * e1) / (2 * J) := by field_simp
      rw [h1]
      have hcs : 0 ≤ (2 * (J + 2 * e1) * w - 3 * Real.sqrt 2 * J * E) ^ 2 := sq_nonneg _
      have hcs' :
          0 ≤ 4 * (J + 2 * e1) ^ 2 * w ^ 2 - 12 * Real.sqrt 2 * J * E * (J + 2 * e1) * w +
                18 * J ^ 2 * E ^ 2 := by
        have hid :
            4 * (J + 2 * e1) ^ 2 * w ^ 2 - 12 * Real.sqrt 2 * J * E * (J + 2 * e1) * w +
              18 * J ^ 2 * E ^ 2 =
            (2 * (J + 2 * e1) * w - 3 * Real.sqrt 2 * J * E) ^ 2 +
              (18 - 9 * (Real.sqrt 2) ^ 2) * J ^ 2 * E ^ 2 := by ring
        rw [hid, hsq2]; linarith only [hcs]
      rw [show -((J + 2 * e1) / (2 * J)) * w ^ 2 + 3 * Real.sqrt 2 / 2 * E * w =
          3 * Real.sqrt 2 / 2 * E * w - (J + 2 * e1) / (2 * J) * w ^ 2 by ring,
        sub_le_iff_le_add]
      have hden2 : 0 < 8 * J * (J + 2 * e1) := by positivity
      rw [← mul_le_mul_iff_right₀ hden2]
      have hL : 3 * Real.sqrt 2 / 2 * E * w * (8 * J * (J + 2 * e1)) =
          12 * Real.sqrt 2 * J * E * (J + 2 * e1) * w := by ring
      have hR : (9 / 4 * E ^ 2 * (J / (J + 2 * e1)) + (J + 2 * e1) / (2 * J) * w ^ 2) *
            (8 * J * (J + 2 * e1)) =
          18 * J ^ 2 * E ^ 2 + 4 * (J + 2 * e1) ^ 2 * w ^ 2 := by field_simp; ring
      linarith
    have hfin : (J + e1) ^ 2 + 5 / 2 * E ^ 2 + 9 / 4 * E ^ 2 * (J / (J + 2 * e1)) =
        (J + e1) ^ 2 + E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * e1)) := by ring
    linarith
  -- Step 2: Monotonicity in e1 ≤ h + δ
  have hmono :
      (J + e1) ^ 2 + E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * e1)) ≤
        (J + (h + δ)) ^ 2 + E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * (h + δ))) := by
    by_cases hJ_zero : J = 0
    · subst hJ_zero; simp only [zero_div, add_zero, mul_one, zero_add]
      nlinarith only [he1_nn, hph, hδ0, hp0]
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ_zero)
    have hden1 : 0 < J + 2 * e1 := by linarith
    have hden2 : 0 < J + 2 * (h + δ) := by linarith
    have hne1 : J + 2 * e1 ≠ 0 := ne_of_gt hden1
    have hne2 : J + 2 * (h + δ) ≠ 0 := ne_of_gt hden2
    have hdiff :
        ((J + (h + δ)) ^ 2 + E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * (h + δ)))) -
          ((J + e1) ^ 2 + E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * e1))) =
        ((h + δ) - e1) *
          ((2 * J + (h + δ) + e1) -
            9 / 2 * E ^ 2 * J / ((J + 2 * (h + δ)) * (J + 2 * e1))) := by
      field_simp [hne1, hne2]; ring
    rw [← sub_nonneg, hdiff]
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have h1 : 16 * E ^ 2 ≤ (J + 2 * (h + δ)) * (J + 2 * e1) := by
      have ha : 4 * E ≤ J + 2 * (h + δ) := by linarith
      have hb : 4 * E ≤ J + 2 * e1 := by simp only [e1]; linarith
      have hab : (4 * E) * (4 * E) ≤ (J + 2 * (h + δ)) * (J + 2 * e1) :=
        mul_le_mul ha hb (by linarith) (by linarith)
      have hsq16 : (4 * E) * (4 * E) = 16 * E ^ 2 := by ring
      linarith only [hsq16, hab]
    have hprod_nn : 0 ≤ (J + 2 * (h + δ)) * (J + 2 * e1) := by positivity
    have h9_le : 9 / 2 * E ^ 2 ≤ 16 * E ^ 2 := by
      have : 0 ≤ E ^ 2 := sq_nonneg E
      linarith
    calc 9 / 2 * E ^ 2 * J
        ≤ 16 * E ^ 2 * J := mul_le_mul_of_nonneg_right h9_le hJ0
      _ ≤ (J + 2 * (h + δ)) * (J + 2 * e1) * J := mul_le_mul_of_nonneg_right h1 hJ0
      _ = J * ((J + 2 * (h + δ)) * (J + 2 * e1)) := by ring
      _ ≤ (2 * J + (h + δ) + e1) * ((J + 2 * (h + δ)) * (J + 2 * e1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
  -- Step 3: Substitute E² ≤ (G / h²) δ² and use concavity in δ ∈ [0, h]
  have hE_G : E ^ 2 ≤ (G / h ^ 2) * δ ^ 2 := by rw [hG_eq]; exact hE_sq
  have h1p_sq : (1 - h + δ) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith only [hph, hJ_lt, hJ0, hh_pos, hδ0]
  have hδ_ineq :
      (1 - h + δ) ^ 2 ≤
        (J + h + δ) ^ 2 + (5 / 2) * (G / h ^ 2) * δ ^ 2 +
          (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ)) := by
    have hden_pos : 0 < J + 2 * h + 2 * δ := by linarith
    have hcoef_nn : 0 ≤ 5 / 2 + 9 / 4 * (J / (J + 2 * h + 2 * δ)) := by positivity
    have hsub :
        E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * (h + δ))) ≤
          ((G / h ^ 2) * δ ^ 2) * (5 / 2 + 9 / 4 * (J / (J + 2 * h + 2 * δ))) := by
      have hL : E ^ 2 / 4 + 9 / 4 * E ^ 2 * (1 + J / (J + 2 * (h + δ))) =
          E ^ 2 * (5 / 2 + 9 / 4 * (J / (J + 2 * h + 2 * δ))) := by
        have : J + 2 * (h + δ) = J + 2 * h + 2 * δ := by ring
        rw [this]; ring
      rw [hL]
      exact mul_le_mul_of_nonneg_right hE_G hcoef_nn
    have hR :
        ((G / h ^ 2) * δ ^ 2) * (5 / 2 + 9 / 4 * (J / (J + 2 * h + 2 * δ))) =
          (5 / 2) * (G / h ^ 2) * δ ^ 2 +
            (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ)) := by ring
    have hJhd : J + (h + δ) = J + h + δ := by ring
    linarith
  have hsec := sq_div_affine_secant (c := J + 2 * h) (b := 2) (h := h) (δ := δ)
    (by linarith) (by norm_num) hδ0 hδh
  have hsec_mul :
      (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ)) ≤
        (9 / 4) * (G / h ^ 2) * J * (δ * h / (J + 4 * h)) := by
    have : J + 2 * h + 2 * h = J + 4 * h := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hsec (by positivity)
  have hF0 : 0 < (1 - 2 * h - J) * (1 + J) := mul_pos (by linarith) (by linarith)
  have hFh :
      0 < (1 - 2 * h - J) * (1 + J + 2 * h) - (5 / 2) * G -
            (9 / 4) * G * J / (J + 4 * h) := by
    have hden : 0 < J + 4 * h := by linarith
    have h1 :
        ((1 - 2 * h - J) * (1 + J + 2 * h) - (5 / 2) * G - (9 / 4) * G * J / (J + 4 * h)) *
          (16 * (J + 4 * h)) =
        16 * (J + 4 * h) - ((16 * (J + 2 * h) ^ 2 + 40 * G) * (J + 4 * h) + 36 * G * J) := by
      field_simp; ring
    have hpos : 0 < 16 * (J + 4 * h) := by positivity
    nlinarith only [htest, h1, hpos]
  have hFδ_le :
      (1 - 2 * h - J) * (1 + J + 2 * δ) - (5 / 2) * (G / h ^ 2) * δ ^ 2 -
          (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ)) ≤ 0 := by
    have hEq :
        (1 - h + δ) ^ 2 -
          ((J + h + δ) ^ 2 + (5 / 2) * (G / h ^ 2) * δ ^ 2 +
            (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ))) =
        (1 - 2 * h - J) * (1 + J + 2 * δ) - (5 / 2) * (G / h ^ 2) * δ ^ 2 -
          (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ)) := by ring
    linarith only [hEq, hδ_ineq]
  have hcomb :
      (h - δ) * ((1 - 2 * h - J) * (1 + J)) +
        δ * ((1 - 2 * h - J) * (1 + J + 2 * h) - (5 / 2) * G - (9 / 4) * G * J / (J + 4 * h)) ≤
      h * ((1 - 2 * h - J) * (1 + J + 2 * δ) - (5 / 2) * (G / h ^ 2) * δ ^ 2 -
            (9 / 4) * (G / h ^ 2) * J * (δ ^ 2 / (J + 2 * h + 2 * δ))) := by
    have h1 : δ * ((9 / 4) * G * J / (J + 4 * h)) =
        h * ((9 / 4) * (G / h ^ 2) * J * (δ * h / (J + 4 * h))) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      field_simp [hh_ne]
    have h2 : h * ((5 / 2) * (G / h ^ 2) * δ ^ 2) ≤ δ * ((5 / 2) * G) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      have : h * ((5 / 2) * (G / h ^ 2) * δ ^ 2) = (5 / 2) * G * (δ ^ 2 / h) := by
        field_simp [hh_ne]
      rw [this]
      have hδ2h : δ ^ 2 / h ≤ δ := by rw [div_le_iff₀ hh_pos]; nlinarith only [hδ0, hδh]
      nlinarith only [hδ2h, hG_nn]
    have hlin :
        (h - δ) * ((1 - 2 * h - J) * (1 + J)) + δ * ((1 - 2 * h - J) * (1 + J + 2 * h)) =
          h * ((1 - 2 * h - J) * (1 + J + 2 * δ)) := by ring
    have hsec_h := mul_le_mul_of_nonneg_left hsec_mul (le_of_lt hh_pos)
    linarith only [hsec_h, h1, h2, hlin]
  have hpos_lhs :
      0 < (h - δ) * ((1 - 2 * h - J) * (1 + J)) +
        δ * ((1 - 2 * h - J) * (1 + J + 2 * h) - (5 / 2) * G - (9 / 4) * G * J / (J + 4 * h)) := by
    by_cases hδ_zero : δ = 0
    · subst hδ_zero; simp only [sub_zero, zero_mul, add_zero]; exact mul_pos hh_pos hF0
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (le_of_lt hF0)) (mul_pos hδ_pos hFh)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh_pos) hFδ_le
  linarith only [hcomb, hpos_lhs, hneg]

set_option maxHeartbeats 1600000 in
/-- **Section 4 Test 2 (Sharper shared-axis endpoint test)**:
Under `0 < h`, `0 ≤ δ ≤ h`, `0 ≤ p ≤ h - δ`, `0 ≤ z, w, q`, `z² + w² ≤ q²`,
`r ≤ 1`, `r ≤ z + p + 2δ`, `d_lo ≤ d`, `0 ≤ E`, `E² + (d/2 - r)² ≤ δ²`,
and the sharper shared-axis relation `(1 - p)² ≤ (z + p + 2δ)² + (w / 2 + √2 E)²`,
for any `0 ≤ J < 1 - 2h`, setting `κ = max 0 (max (d_lo/2 - 1) (d_lo/2 - J - 2h))`
and `G = max 0 (h² - κ²)`, if
`[2 * ((J + 2h)² - 1) + 4 * G] * (3 * J + 8 * h) + 4 * G * J < 0`
(in integer units with `g = 2hD`, `G_int = g² - km²`:
`[2 * ((j + g)² - D²) + G_int] * (3j + 4g) + G_int * j < 0`), then `J < q`. -/
theorem shared_axis_test2_sharper {h δ p z w q r d d_lo E J : ℝ}
    (hh_pos : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hq0 : 0 ≤ q) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (_hr1 : r ≤ 1) (hrZ : r ≤ z + p + 2 * δ) (hd_lo : d_lo ≤ d)
    (hE0 : 0 ≤ E) (hE_imb : E ^ 2 + (d / 2 - r) ^ 2 ≤ δ ^ 2)
    (hsharp : (1 - p) ^ 2 ≤ (z + (p + 2 * δ)) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2)
    (hJ0 : 0 ≤ J) (hJ_lt : J < 1 - 2 * h)
    (htest :
      let κ := max 0 (max (d_lo / 2 - 1) (d_lo / 2 - J - 2 * h))
      let G := max 0 (h ^ 2 - κ ^ 2)
      (2 * ((J + 2 * h) ^ 2 - 1) + 4 * G) * (3 * J + 8 * h) + 4 * G * J < 0) :
    J < q := by
  by_contra hq_le
  have hq_le' : q ≤ J := not_lt.mp hq_le
  set κ : ℝ := max 0 (max (d_lo / 2 - 1) (d_lo / 2 - J - 2 * h))
  set G : ℝ := max 0 (h ^ 2 - κ ^ 2)
  set e1 : ℝ := p + 2 * δ
  have he1_nn : 0 ≤ e1 := by simp only [e1]; linarith
  have hzwJ : z ^ 2 + w ^ 2 ≤ J ^ 2 := by nlinarith only [hzw, hq0, hq_le']
  have hz_le_J : z ≤ J := by nlinarith only [hzwJ, hz0, hJ0, sq_nonneg w]
  have hκ0 : 0 ≤ κ := le_max_left _ _
  have hκ_le : κ ≤ |d / 2 - r| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (le_abs_self _)
  have ⟨hκh, hE_sq⟩ := imb_error_sq_le hh_pos hδ0 hδh hκ0 hκ_le hE_imb
  have hG_eq : G = h ^ 2 - κ ^ 2 := max_eq_right (by nlinarith)
  have hG_nn : 0 ≤ G := le_max_left _ _
  have hE_le_δ : E ≤ δ := by nlinarith [sq_nonneg (d / 2 - r)]
  -- Step 1: Complete square in w
  have hquad_e1 :
      (1 - p) ^ 2 ≤ (J + e1) ^ 2 + 2 * E ^ 2 * (1 + J / (3 * J + 4 * e1)) := by
    by_cases hJ_zero : J = 0
    · subst hJ_zero
      have hz0' : z = 0 := by nlinarith
      have hw0' : w = 0 := by nlinarith
      subst hz0'; subst hw0'
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [zero_div, add_zero, mul_one, zero_add] at hsharp ⊢
      have : (Real.sqrt 2 * E) ^ 2 = 2 * E ^ 2 := by rw [mul_pow, hsq2]
      linarith
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ_zero)
    have hden_pos : 0 < 3 * J + 4 * e1 := by linarith
    have hz_sharp : 2 * J * z ≤ 2 * J ^ 2 - w ^ 2 := by
      have hsq : 0 ≤ (J - z) ^ 2 := sq_nonneg (J - z)
      linarith only [hsq, hzwJ]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have he1z : 2 * e1 * z ≤ 2 * e1 * J - (e1 / J) * w ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hz_sharp (show 0 ≤ e1 by linarith)
      have : (e1 / J) * w ^ 2 = e1 * w ^ 2 / J := by ring
      rw [this, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hJ_pos]
      linarith only [hmul]
    have hexp :
        (z + e1) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2 ≤
          (J + e1) ^ 2 + 2 * E ^ 2 - (3 / 4 + e1 / J) * w ^ 2 + Real.sqrt 2 * E * w := by
      have hsq_rhs : (w / 2 + Real.sqrt 2 * E) ^ 2 = w ^ 2 / 4 + Real.sqrt 2 * E * w + 2 * E ^ 2 := by
        linear_combination E ^ 2 * hsq2
      have hlin :
          (z + e1) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2 -
            ((J + e1) ^ 2 + 2 * E ^ 2 - (3 / 4 + e1 / J) * w ^ 2 + Real.sqrt 2 * E * w) =
          (z ^ 2 + w ^ 2 - J ^ 2) + (2 * e1 * z - (2 * e1 * J - e1 / J * w ^ 2)) := by
        linear_combination hsq_rhs
      linarith only [hlin, hzwJ, he1z]
    have hcomp :
        -(3 / 4 + e1 / J) * w ^ 2 + Real.sqrt 2 * E * w ≤
          2 * E ^ 2 * (J / (3 * J + 4 * e1)) := by
      have h1 : 3 / 4 + e1 / J = (3 * J + 4 * e1) / (4 * J) := by field_simp
      rw [h1]
      have hcs : 0 ≤ ((3 * J + 4 * e1) * w - 2 * Real.sqrt 2 * J * E) ^ 2 := sq_nonneg _
      have hcs' :
          0 ≤ (3 * J + 4 * e1) ^ 2 * w ^ 2 - 4 * Real.sqrt 2 * J * E * (3 * J + 4 * e1) * w +
                8 * J ^ 2 * E ^ 2 := by
        have hid :
            (3 * J + 4 * e1) ^ 2 * w ^ 2 - 4 * Real.sqrt 2 * J * E * (3 * J + 4 * e1) * w +
              8 * J ^ 2 * E ^ 2 =
            ((3 * J + 4 * e1) * w - 2 * Real.sqrt 2 * J * E) ^ 2 +
              (8 - 4 * (Real.sqrt 2) ^ 2) * J ^ 2 * E ^ 2 := by ring
        rw [hid, hsq2]; linarith only [hcs]
      rw [show -((3 * J + 4 * e1) / (4 * J)) * w ^ 2 + Real.sqrt 2 * E * w =
          Real.sqrt 2 * E * w - (3 * J + 4 * e1) / (4 * J) * w ^ 2 by ring,
        sub_le_iff_le_add]
      have hden2 : 0 < 4 * J * (3 * J + 4 * e1) := by positivity
      rw [← mul_le_mul_iff_right₀ hden2]
      have hL : Real.sqrt 2 * E * w * (4 * J * (3 * J + 4 * e1)) =
          4 * Real.sqrt 2 * J * E * (3 * J + 4 * e1) * w := by ring
      have hne_den : 3 * J + 4 * e1 ≠ 0 := ne_of_gt hden_pos
      have hne_J : J ≠ 0 := ne_of_gt hJ_pos
      have hR : (2 * E ^ 2 * (J / (3 * J + 4 * e1)) + (3 * J + 4 * e1) / (4 * J) * w ^ 2) *
            (4 * J * (3 * J + 4 * e1)) =
          8 * J ^ 2 * E ^ 2 + (3 * J + 4 * e1) ^ 2 * w ^ 2 := by
        field_simp [hne_den, hne_J]; ring
      linarith
    have hfin : (J + e1) ^ 2 + 2 * E ^ 2 + 2 * E ^ 2 * (J / (3 * J + 4 * e1)) =
        (J + e1) ^ 2 + 2 * E ^ 2 * (1 + J / (3 * J + 4 * e1)) := by ring
    linarith
  -- Step 2: Monotonicity in e1 ≤ h + δ
  have hmono :
      (J + e1) ^ 2 + 2 * E ^ 2 * (1 + J / (3 * J + 4 * e1)) ≤
        (J + (h + δ)) ^ 2 + 2 * E ^ 2 * (1 + J / (3 * J + 4 * (h + δ))) := by
    by_cases hJ_zero : J = 0
    · subst hJ_zero; simp only [zero_div, add_zero, mul_one, zero_add]
      nlinarith only [he1_nn, hph, hδ0, hp0]
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ_zero)
    have hden1 : 0 < 3 * J + 4 * e1 := by linarith
    have hden2 : 0 < 3 * J + 4 * (h + δ) := by linarith
    have hne1 : 3 * J + 4 * e1 ≠ 0 := ne_of_gt hden1
    have hne2 : 3 * J + 4 * (h + δ) ≠ 0 := ne_of_gt hden2
    have hdiff :
        ((J + (h + δ)) ^ 2 + 2 * E ^ 2 * (1 + J / (3 * J + 4 * (h + δ)))) -
          ((J + e1) ^ 2 + 2 * E ^ 2 * (1 + J / (3 * J + 4 * e1))) =
        ((h + δ) - e1) *
          ((2 * J + (h + δ) + e1) -
            8 * E ^ 2 * J / ((3 * J + 4 * (h + δ)) * (3 * J + 4 * e1))) := by
      field_simp [hne1, hne2]; ring
    rw [← sub_nonneg, hdiff]
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have h1 : 64 * E ^ 2 ≤ (3 * J + 4 * (h + δ)) * (3 * J + 4 * e1) := by
      have ha : 8 * E ≤ 3 * J + 4 * (h + δ) := by linarith
      have hb : 8 * E ≤ 3 * J + 4 * e1 := by simp only [e1]; linarith
      have hab : (8 * E) * (8 * E) ≤ (3 * J + 4 * (h + δ)) * (3 * J + 4 * e1) :=
        mul_le_mul ha hb (by linarith) (by linarith)
      have hsq64 : (8 * E) * (8 * E) = 64 * E ^ 2 := by ring
      linarith only [hsq64, hab]
    have hprod_nn : 0 ≤ (3 * J + 4 * (h + δ)) * (3 * J + 4 * e1) := by positivity
    have h8_le : 8 * E ^ 2 ≤ 64 * E ^ 2 := by
      have : 0 ≤ E ^ 2 := sq_nonneg E
      linarith
    calc 8 * E ^ 2 * J
        ≤ 64 * E ^ 2 * J := mul_le_mul_of_nonneg_right h8_le hJ0
      _ ≤ (3 * J + 4 * (h + δ)) * (3 * J + 4 * e1) * J := mul_le_mul_of_nonneg_right h1 hJ0
      _ = J * ((3 * J + 4 * (h + δ)) * (3 * J + 4 * e1)) := by ring
      _ ≤ (2 * J + (h + δ) + e1) * ((3 * J + 4 * (h + δ)) * (3 * J + 4 * e1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
  -- Step 3: Substitute E² ≤ (G / h²) δ² and use concavity in δ ∈ [0, h]
  have hE_G : E ^ 2 ≤ (G / h ^ 2) * δ ^ 2 := by rw [hG_eq]; exact hE_sq
  have h1p_sq : (1 - h + δ) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith only [hph, hJ_lt, hJ0, hh_pos, hδ0]
  have hδ_ineq :
      (1 - h + δ) ^ 2 ≤
        (J + h + δ) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 +
          2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ)) := by
    have hden_pos : 0 < 3 * J + 4 * h + 4 * δ := by linarith
    have hcoef_nn : 0 ≤ 2 * (1 + J / (3 * J + 4 * h + 4 * δ)) := by positivity
    have hsub :
        2 * E ^ 2 * (1 + J / (3 * J + 4 * (h + δ))) ≤
          ((G / h ^ 2) * δ ^ 2) * (2 * (1 + J / (3 * J + 4 * h + 4 * δ))) := by
      have hL : 2 * E ^ 2 * (1 + J / (3 * J + 4 * (h + δ))) =
          E ^ 2 * (2 * (1 + J / (3 * J + 4 * h + 4 * δ))) := by
        have : 3 * J + 4 * (h + δ) = 3 * J + 4 * h + 4 * δ := by ring
        rw [this]; ring
      rw [hL]
      exact mul_le_mul_of_nonneg_right hE_G hcoef_nn
    have hR :
        ((G / h ^ 2) * δ ^ 2) * (2 * (1 + J / (3 * J + 4 * h + 4 * δ))) =
          2 * (G / h ^ 2) * δ ^ 2 +
            2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ)) := by ring
    have hJhd : J + (h + δ) = J + h + δ := by ring
    linarith
  have hsec := sq_div_affine_secant (c := 3 * J + 4 * h) (b := 4) (h := h) (δ := δ)
    (by linarith) (by norm_num) hδ0 hδh
  have hsec_mul :
      2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ)) ≤
        2 * (G / h ^ 2) * J * (δ * h / (3 * J + 8 * h)) := by
    have : 3 * J + 4 * h + 4 * h = 3 * J + 8 * h := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hsec (by positivity)
  have hF0 : 0 < (1 - 2 * h - J) * (1 + J) := mul_pos (by linarith) (by linarith)
  have hFh :
      0 < (1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h) := by
    have hden : 0 < 3 * J + 8 * h := by linarith
    have h1 :
        ((1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h)) *
          (2 * (3 * J + 8 * h)) =
        -((2 * ((J + 2 * h) ^ 2 - 1) + 4 * G) * (3 * J + 8 * h) + 4 * G * J) := by
      field_simp; ring
    have hpos : 0 < 2 * (3 * J + 8 * h) := by positivity
    nlinarith only [htest, h1, hpos]
  have hFδ_le :
      (1 - 2 * h - J) * (1 + J + 2 * δ) - 2 * (G / h ^ 2) * δ ^ 2 -
          2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ)) ≤ 0 := by
    have hEq :
        (1 - h + δ) ^ 2 -
          ((J + h + δ) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 +
            2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ))) =
        (1 - 2 * h - J) * (1 + J + 2 * δ) - 2 * (G / h ^ 2) * δ ^ 2 -
          2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ)) := by ring
    linarith only [hEq, hδ_ineq]
  have hcomb :
      (h - δ) * ((1 - 2 * h - J) * (1 + J)) +
        δ * ((1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h)) ≤
      h * ((1 - 2 * h - J) * (1 + J + 2 * δ) - 2 * (G / h ^ 2) * δ ^ 2 -
            2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 4 * δ))) := by
    have h1 : δ * (2 * G * J / (3 * J + 8 * h)) =
        h * (2 * (G / h ^ 2) * J * (δ * h / (3 * J + 8 * h))) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      field_simp [hh_ne]
    have h2 : h * (2 * (G / h ^ 2) * δ ^ 2) ≤ δ * (2 * G) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      have : h * (2 * (G / h ^ 2) * δ ^ 2) = 2 * G * (δ ^ 2 / h) := by field_simp [hh_ne]
      rw [this]
      have hδ2h : δ ^ 2 / h ≤ δ := by rw [div_le_iff₀ hh_pos]; nlinarith only [hδ0, hδh]
      nlinarith only [hδ2h, hG_nn]
    have hlin :
        (h - δ) * ((1 - 2 * h - J) * (1 + J)) + δ * ((1 - 2 * h - J) * (1 + J + 2 * h)) =
          h * ((1 - 2 * h - J) * (1 + J + 2 * δ)) := by ring
    have hsec_h := mul_le_mul_of_nonneg_left hsec_mul (le_of_lt hh_pos)
    linarith only [hsec_h, h1, h2, hlin]
  have hpos_lhs :
      0 < (h - δ) * ((1 - 2 * h - J) * (1 + J)) +
        δ * ((1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h)) := by
    by_cases hδ_zero : δ = 0
    · subst hδ_zero; simp only [sub_zero, zero_mul, add_zero]; exact mul_pos hh_pos hF0
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (le_of_lt hF0)) (mul_pos hδ_pos hFh)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh_pos) hFδ_le
  linarith only [hcomb, hpos_lhs, hneg]

set_option maxHeartbeats 1600000 in
/-- **Section 4 Test 3 (Coupled `κ₀` endpoint test)**:
Under the same hypotheses as `shared_axis_test2_sharper`, setting
`κ₀ = max 0 (d_lo / 2 - J - 2h)` and `G = max 0 (h² - κ₀²)`, if
`[2 * ((J + 2h)² - 1) + 4 * G] * (3 * J + 8 * h + 8 * κ₀) + 4 * G * J < 0`,
then `J < q`. -/
theorem shared_axis_test3_coupled_kappa0 {h δ p z w q r d d_lo E J : ℝ}
    (hh_pos : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h) (hp0 : 0 ≤ p) (hph : p ≤ h - δ)
    (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hq0 : 0 ≤ q) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (hrZ : r ≤ z + p + 2 * δ) (hd_lo : d_lo ≤ d)
    (_hE0 : 0 ≤ E) (hE_imb : E ^ 2 + (d / 2 - r) ^ 2 ≤ δ ^ 2)
    (hsharp : (1 - p) ^ 2 ≤ (z + (p + 2 * δ)) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2)
    (hJ0 : 0 ≤ J) (hJ_lt : J < 1 - 2 * h)
    (htest :
      let κ0 := max 0 (d_lo / 2 - J - 2 * h)
      let G := max 0 (h ^ 2 - κ0 ^ 2)
      (2 * ((J + 2 * h) ^ 2 - 1) + 4 * G) * (3 * J + 8 * h + 8 * κ0) + 4 * G * J < 0) :
    J < q := by
  by_contra hq_le
  have hq_le' : q ≤ J := not_lt.mp hq_le
  set κ0 : ℝ := max 0 (d_lo / 2 - J - 2 * h)
  set G : ℝ := max 0 (h ^ 2 - κ0 ^ 2)
  set e1 : ℝ := p + 2 * δ
  have he1_nn : 0 ≤ e1 := by simp only [e1]; linarith
  have hzwJ : z ^ 2 + w ^ 2 ≤ J ^ 2 := by nlinarith only [hzw, hq0, hq_le']
  have hz_le_J : z ≤ J := by nlinarith only [hzwJ, hz0, hJ0, sq_nonneg w]
  have hκ0_nn : 0 ≤ κ0 := le_max_left _ _
  have hκ0_le : κ0 ≤ |d / 2 - r| :=
    max_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self _))
  have ⟨hκh, hE_sq_base⟩ := imb_error_sq_le hh_pos hδ0 hδh hκ0_nn hκ0_le hE_imb
  have hG_eq : G = h ^ 2 - κ0 ^ 2 := max_eq_right (by nlinarith)
  have hG_nn : 0 ≤ G := le_max_left _ _
  have hE_le_δ : E ≤ δ := by nlinarith [sq_nonneg (d / 2 - r)]
  -- Step 1: Complete square in w using coupled E² ≤ (G / h²) δ² - κ0 w² / J
  have hquad_e1 :
      (1 - p) ^ 2 ≤
        (J + e1) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * e1 + 8 * κ0)) := by
    by_cases hJ_zero : J = 0
    · subst hJ_zero
      have hz0' : z = 0 := by nlinarith only [hz0, hw0, hq0, hq_le', hzw]
      have hw0' : w = 0 := by nlinarith only [hz0, hw0, hq0, hq_le', hzw]
      subst hz0'; subst hw0'
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [zero_div, add_zero, mul_one, zero_add] at hsharp ⊢
      have : (Real.sqrt 2 * E) ^ 2 = 2 * E ^ 2 := by rw [mul_pow, hsq2]
      have hE_G : E ^ 2 ≤ (G / h ^ 2) * δ ^ 2 := by rw [hG_eq]; exact hE_sq_base
      linarith
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ_zero)
    have hden_pos : 0 < 3 * J + 4 * e1 + 8 * κ0 := by linarith
    have hz_sharp : 2 * J * z ≤ 2 * J ^ 2 - w ^ 2 := by
      have : (J + z) * (J - z) = J ^ 2 - z ^ 2 := by ring
      nlinarith
    have hE_coupled : E ^ 2 ≤ (G / h ^ 2) * δ ^ 2 - κ0 * w ^ 2 / J := by
      by_cases hκ0_zero : κ0 = 0
      · rw [hκ0_zero, zero_mul, zero_div, sub_zero, hG_eq]
        exact hE_sq_base
      have hκ0_pos : 0 < κ0 := lt_of_le_of_ne hκ0_nn (Ne.symm hκ0_zero)
      have hκ0_eq : κ0 = d_lo / 2 - J - 2 * h := by
        rcases max_choice (0 : ℝ) (d_lo / 2 - J - 2 * h) with h0 | h1
        · exfalso; linarith
        · exact h1
      have hdr_ge : κ0 + w ^ 2 / (2 * J) ≤ d / 2 - r := by
        have hz_div : z ≤ J - w ^ 2 / (2 * J) := by
          rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * J)]
          nlinarith
        linarith
      have hsq_dr : κ0 ^ 2 + κ0 * w ^ 2 / J ≤ (d / 2 - r) ^ 2 := by
        have h1 : (κ0 + w ^ 2 / (2 * J)) ^ 2 ≤ (d / 2 - r) ^ 2 := by
          have : 0 ≤ κ0 + w ^ 2 / (2 * J) := by positivity
          nlinarith
        have h2 : (κ0 + w ^ 2 / (2 * J)) ^ 2 =
            κ0 ^ 2 + κ0 * w ^ 2 / J + (w ^ 2 / (2 * J)) ^ 2 := by field_simp; ring
        nlinarith [sq_nonneg (w ^ 2 / (2 * J))]
      have hE_le1 : E ^ 2 ≤ δ ^ 2 - κ0 ^ 2 - κ0 * w ^ 2 / J := by linarith
      have hδκ : δ ^ 2 - κ0 ^ 2 ≤ (G / h ^ 2) * δ ^ 2 := by
        rw [hG_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < h ^ 2)]
        have h0 : 0 ≤ κ0 ^ 2 * (h ^ 2 - δ ^ 2) :=
          mul_nonneg (sq_nonneg κ0) (by nlinarith only [hδ0, hδh])
        linarith only [h0]
      linarith
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have he1z : 2 * e1 * z ≤ 2 * e1 * J - (e1 / J) * w ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hz_sharp (show 0 ≤ e1 by linarith)
      have : (e1 / J) * w ^ 2 = e1 * w ^ 2 / J := by ring
      rw [this, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hJ_pos]
      nlinarith
    set ηδ : ℝ := Real.sqrt ((G / h ^ 2) * δ ^ 2)
    have hE_le_ηδ : E ≤ ηδ := by
      have : E ^ 2 ≤ (G / h ^ 2) * δ ^ 2 := by rw [hG_eq]; exact hE_sq_base
      exact Real.le_sqrt_of_sq_le this
    have hηδ_sq : ηδ ^ 2 = (G / h ^ 2) * δ ^ 2 := Real.sq_sqrt (by positivity)
    have hexp :
        (z + e1) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2 ≤
          (J + e1) ^ 2 + 2 * ηδ ^ 2 - (3 / 4 + (e1 + 2 * κ0) / J) * w ^ 2 +
            Real.sqrt 2 * ηδ * w := by
      have hsq_rhs : (w / 2 + Real.sqrt 2 * E) ^ 2 = w ^ 2 / 4 + Real.sqrt 2 * E * w + 2 * E ^ 2 := by
        linear_combination E ^ 2 * hsq2
      have hEw : Real.sqrt 2 * E * w ≤ Real.sqrt 2 * ηδ * w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le_ηδ (Real.sqrt_nonneg 2)) hw0
      have hlin :
          (z + e1) ^ 2 + (w / 2 + Real.sqrt 2 * E) ^ 2 -
            ((J + e1) ^ 2 + 2 * ηδ ^ 2 - (3 / 4 + (e1 + 2 * κ0) / J) * w ^ 2 +
              Real.sqrt 2 * ηδ * w) =
          (z ^ 2 + w ^ 2 - J ^ 2) + (2 * e1 * z - (2 * e1 * J - e1 / J * w ^ 2)) +
            2 * (E ^ 2 - ((G / h ^ 2) * δ ^ 2 - κ0 * w ^ 2 / J)) +
            (Real.sqrt 2 * E * w - Real.sqrt 2 * ηδ * w) := by
        linear_combination hsq_rhs - 2 * hηδ_sq
      linarith only [hlin, hzwJ, he1z, hE_coupled, hEw]
    have hcomp :
        -(3 / 4 + (e1 + 2 * κ0) / J) * w ^ 2 + Real.sqrt 2 * ηδ * w ≤
          2 * ηδ ^ 2 * (J / (3 * J + 4 * e1 + 8 * κ0)) := by
      have h1 : 3 / 4 + (e1 + 2 * κ0) / J = (3 * J + 4 * e1 + 8 * κ0) / (4 * J) := by
        field_simp; ring
      rw [h1]
      have hcs :
          0 ≤ ((3 * J + 4 * e1 + 8 * κ0) * w - 2 * Real.sqrt 2 * J * ηδ) ^ 2 := sq_nonneg _
      have hcs' :
          0 ≤ (3 * J + 4 * e1 + 8 * κ0) ^ 2 * w ^ 2 -
                4 * Real.sqrt 2 * J * ηδ * (3 * J + 4 * e1 + 8 * κ0) * w +
                8 * J ^ 2 * ηδ ^ 2 := by
        have hid :
            (3 * J + 4 * e1 + 8 * κ0) ^ 2 * w ^ 2 -
              4 * Real.sqrt 2 * J * ηδ * (3 * J + 4 * e1 + 8 * κ0) * w +
              8 * J ^ 2 * ηδ ^ 2 =
            ((3 * J + 4 * e1 + 8 * κ0) * w - 2 * Real.sqrt 2 * J * ηδ) ^ 2 +
              (8 - 4 * (Real.sqrt 2) ^ 2) * J ^ 2 * ηδ ^ 2 := by ring
        rw [hid, hsq2]; linarith only [hcs]
      rw [show -((3 * J + 4 * e1 + 8 * κ0) / (4 * J)) * w ^ 2 + Real.sqrt 2 * ηδ * w =
          Real.sqrt 2 * ηδ * w - (3 * J + 4 * e1 + 8 * κ0) / (4 * J) * w ^ 2 by ring,
        sub_le_iff_le_add]
      have hden2 : 0 < 4 * J * (3 * J + 4 * e1 + 8 * κ0) := by positivity
      rw [← mul_le_mul_iff_right₀ hden2]
      have hL : Real.sqrt 2 * ηδ * w * (4 * J * (3 * J + 4 * e1 + 8 * κ0)) =
          4 * Real.sqrt 2 * J * ηδ * (3 * J + 4 * e1 + 8 * κ0) * w := by ring
      have hne_den : 3 * J + 4 * e1 + 8 * κ0 ≠ 0 := ne_of_gt hden_pos
      have hne_J : J ≠ 0 := ne_of_gt hJ_pos
      have hR : (2 * ηδ ^ 2 * (J / (3 * J + 4 * e1 + 8 * κ0)) +
            (3 * J + 4 * e1 + 8 * κ0) / (4 * J) * w ^ 2) * (4 * J * (3 * J + 4 * e1 + 8 * κ0)) =
          8 * J ^ 2 * ηδ ^ 2 + (3 * J + 4 * e1 + 8 * κ0) ^ 2 * w ^ 2 := by
        field_simp [hne_den, hne_J]; ring
      linarith
    have hfin : (J + e1) ^ 2 + 2 * ηδ ^ 2 + 2 * ηδ ^ 2 * (J / (3 * J + 4 * e1 + 8 * κ0)) =
        (J + e1) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * e1 + 8 * κ0)) := by
      rw [hηδ_sq]; ring
    linarith
  -- Step 2: Monotonicity in e1 ≤ h + δ
  have hmono :
      (J + e1) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * e1 + 8 * κ0)) ≤
        (J + (h + δ)) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * (h + δ) + 8 * κ0)) := by
    by_cases hJ_zero : J = 0
    · subst hJ_zero; simp only [zero_div, add_zero, mul_one, zero_add]
      nlinarith only [he1_nn, hph, hδ0, hp0]
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJ_zero)
    have hden1 : 0 < 3 * J + 4 * e1 + 8 * κ0 := by linarith
    have hden2 : 0 < 3 * J + 4 * (h + δ) + 8 * κ0 := by linarith
    have hne1 : 3 * J + 4 * e1 + 8 * κ0 ≠ 0 := ne_of_gt hden1
    have hne2 : 3 * J + 4 * (h + δ) + 8 * κ0 ≠ 0 := ne_of_gt hden2
    have hne_h : h ≠ 0 := ne_of_gt hh_pos
    have hdiff :
        ((J + (h + δ)) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * (h + δ) + 8 * κ0))) -
          ((J + e1) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * e1 + 8 * κ0))) =
        ((h + δ) - e1) *
          ((2 * J + (h + δ) + e1) -
            8 * ((G / h ^ 2) * δ ^ 2) * J /
              ((3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0))) := by
      field_simp [hne1, hne2, hne_h]; ring
    rw [← sub_nonneg, hdiff]
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have hG_le1 : G / h ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < h ^ 2), hG_eq]
      nlinarith
    have hδ_le_e1 : 2 * δ ≤ e1 := by simp only [e1]; linarith
    have hδ_le_hd : 2 * δ ≤ h + δ := by linarith
    have hGδ : (G / h ^ 2) * δ ^ 2 ≤ δ ^ 2 := mul_le_of_le_one_left (sq_nonneg δ) hG_le1
    have h1 : 64 * ((G / h ^ 2) * δ ^ 2) ≤
        (3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0) := by
      have ha : 8 * δ ≤ 3 * J + 4 * (h + δ) + 8 * κ0 := by linarith
      have hb : 8 * δ ≤ 3 * J + 4 * e1 + 8 * κ0 := by linarith
      have hab : (8 * δ) * (8 * δ) ≤
          (3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0) :=
        mul_le_mul ha hb (by linarith) (by linarith)
      have hsq64 : (8 * δ) * (8 * δ) = 64 * δ ^ 2 := by ring
      linarith only [hsq64, hGδ, hab]
    have hprod_nn : 0 ≤ (3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0) := by
      positivity
    have h8_le : 8 * ((G / h ^ 2) * δ ^ 2) ≤ 64 * ((G / h ^ 2) * δ ^ 2) := by
      have : 0 ≤ (G / h ^ 2) * δ ^ 2 := by positivity
      linarith
    calc 8 * ((G / h ^ 2) * δ ^ 2) * J
        ≤ 64 * ((G / h ^ 2) * δ ^ 2) * J := mul_le_mul_of_nonneg_right h8_le hJ0
      _ ≤ (3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0) * J :=
          mul_le_mul_of_nonneg_right h1 hJ0
      _ = J * ((3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0)) := by ring
      _ ≤ (2 * J + (h + δ) + e1) *
            ((3 * J + 4 * (h + δ) + 8 * κ0) * (3 * J + 4 * e1 + 8 * κ0)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
  -- Step 3: Concavity in δ ∈ [0, h]
  have h1p_sq : (1 - h + δ) ^ 2 ≤ (1 - p) ^ 2 := by nlinarith only [hph, hJ_lt, hJ0, hh_pos, hδ0]
  have hδ_ineq :
      (1 - h + δ) ^ 2 ≤
        (J + h + δ) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 +
          2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ)) := by
    have h1 : J + (h + δ) = J + h + δ := by ring
    have h2 : 3 * J + 4 * (h + δ) + 8 * κ0 = 3 * J + 4 * h + 8 * κ0 + 4 * δ := by ring
    have h3 :
        2 * (G / h ^ 2) * δ ^ 2 * (1 + J / (3 * J + 4 * h + 8 * κ0 + 4 * δ)) =
          2 * (G / h ^ 2) * δ ^ 2 +
            2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ)) := by ring
    rw [h1, h2, h3] at hmono
    linarith
  have hsec := sq_div_affine_secant (c := 3 * J + 4 * h + 8 * κ0) (b := 4) (h := h) (δ := δ)
    (by linarith) (by norm_num) hδ0 hδh
  have hsec_mul :
      2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ)) ≤
        2 * (G / h ^ 2) * J * (δ * h / (3 * J + 8 * h + 8 * κ0)) := by
    have : 3 * J + 4 * h + 8 * κ0 + 4 * h = 3 * J + 8 * h + 8 * κ0 := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hsec (by positivity)
  have hF0 : 0 < (1 - 2 * h - J) * (1 + J) := mul_pos (by linarith) (by linarith)
  have hFh :
      0 < (1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h + 8 * κ0) := by
    have hden : 0 < 3 * J + 8 * h + 8 * κ0 := by linarith
    have h1 :
        ((1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h + 8 * κ0)) *
          (2 * (3 * J + 8 * h + 8 * κ0)) =
        -((2 * ((J + 2 * h) ^ 2 - 1) + 4 * G) * (3 * J + 8 * h + 8 * κ0) + 4 * G * J) := by
      field_simp; ring
    have hpos : 0 < 2 * (3 * J + 8 * h + 8 * κ0) := by positivity
    nlinarith only [htest, h1, hpos]
  have hFδ_le :
      (1 - 2 * h - J) * (1 + J + 2 * δ) - 2 * (G / h ^ 2) * δ ^ 2 -
          2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ)) ≤ 0 := by
    have hEq :
        (1 - h + δ) ^ 2 -
          ((J + h + δ) ^ 2 + 2 * (G / h ^ 2) * δ ^ 2 +
            2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ))) =
        (1 - 2 * h - J) * (1 + J + 2 * δ) - 2 * (G / h ^ 2) * δ ^ 2 -
          2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ)) := by ring
    linarith only [hEq, hδ_ineq]
  have hcomb :
      (h - δ) * ((1 - 2 * h - J) * (1 + J)) +
        δ * ((1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h + 8 * κ0)) ≤
      h * ((1 - 2 * h - J) * (1 + J + 2 * δ) - 2 * (G / h ^ 2) * δ ^ 2 -
            2 * (G / h ^ 2) * J * (δ ^ 2 / (3 * J + 4 * h + 8 * κ0 + 4 * δ))) := by
    have h1 : δ * (2 * G * J / (3 * J + 8 * h + 8 * κ0)) =
        h * (2 * (G / h ^ 2) * J * (δ * h / (3 * J + 8 * h + 8 * κ0))) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      field_simp [hh_ne]
    have h2 : h * (2 * (G / h ^ 2) * δ ^ 2) ≤ δ * (2 * G) := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      have : h * (2 * (G / h ^ 2) * δ ^ 2) = 2 * G * (δ ^ 2 / h) := by field_simp [hh_ne]
      rw [this]
      have hδ2h : δ ^ 2 / h ≤ δ := by rw [div_le_iff₀ hh_pos]; nlinarith only [hδ0, hδh]
      nlinarith only [hδ2h, hG_nn]
    have hlin :
        (h - δ) * ((1 - 2 * h - J) * (1 + J)) + δ * ((1 - 2 * h - J) * (1 + J + 2 * h)) =
          h * ((1 - 2 * h - J) * (1 + J + 2 * δ)) := by ring
    have hsec_h := mul_le_mul_of_nonneg_left hsec_mul (le_of_lt hh_pos)
    linarith only [hsec_h, h1, h2, hlin]
  have hpos_lhs :
      0 < (h - δ) * ((1 - 2 * h - J) * (1 + J)) +
        δ * ((1 - 2 * h - J) * (1 + J + 2 * h) - 2 * G - 2 * G * J / (3 * J + 8 * h + 8 * κ0)) := by
    by_cases hδ_zero : δ = 0
    · subst hδ_zero; simp only [sub_zero, zero_mul, add_zero]; exact mul_pos hh_pos hF0
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (le_of_lt hF0)) (mul_pos hδ_pos hFh)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh_pos) hFδ_le
  linarith only [hcomb, hpos_lhs, hneg]

end IsotropicZeroErrorSchmidt.OrthogonalSectors
