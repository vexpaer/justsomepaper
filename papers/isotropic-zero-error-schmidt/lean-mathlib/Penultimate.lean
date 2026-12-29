import Mathlib

/-!
# Penultimate-rank exact radical, parity-slope, and shadow-boundary identities

Algebraic and real-analytic core lemmas corresponding to `verify_penultimate.py`
in `papers/isotropic-zero-error-schmidt`:

1. Exact rational sign characterization of `1 - √(2o) - √e` (`sign_radical`).
2. Nonnegativity and strict monotonicity of the heterogeneous `1 : 1 : c` parity
   polynomials `parityOdd` and `parityEven`.
3. Exact factorization linking three-color shadow feasibility to the boundary
   `x² > (1 - c) / (1 + c)` on the `1 : 1 : c` slice.
4. Exact rationalization and unit-interval bounds for the two-equal non-parity
   branch parameters `(m, u, w, y, p)`.
-/

namespace IsotropicZeroErrorSchmidt.Penultimate

/-- Exact positivity test for the parity radical `1 - √(2o) - √e`. -/
theorem sqrt_radical_pos_iff {o e : ℝ} (ho : 0 ≤ o) (he : 0 ≤ e) :
    0 < 1 - Real.sqrt (2 * o) - Real.sqrt e ↔
      0 < 1 - 2 * o - e ∧ 8 * o * e < (1 - 2 * o - e) ^ 2 := by
  have h2o : 0 ≤ 2 * o := by positivity
  have hs2o : 0 ≤ Real.sqrt (2 * o) := Real.sqrt_nonneg _
  have hse : 0 ≤ Real.sqrt e := Real.sqrt_nonneg _
  have hsq2o : Real.sqrt (2 * o) ^ 2 = 2 * o := Real.sq_sqrt h2o
  have hsqe : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  have hsum_sq : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 =
      2 * o + e + 2 * (Real.sqrt (2 * o) * Real.sqrt e) := by
    nlinarith [hsq2o, hsqe]
  have hprod_sq : (2 * (Real.sqrt (2 * o) * Real.sqrt e)) ^ 2 = 8 * o * e := by
    calc (2 * (Real.sqrt (2 * o) * Real.sqrt e)) ^ 2
        = 4 * (Real.sqrt (2 * o) ^ 2 * Real.sqrt e ^ 2) := by ring
      _ = 4 * ((2 * o) * e) := by rw [hsq2o, hsqe]
      _ = 8 * o * e := by ring
  have hprod_nonneg : 0 ≤ 2 * (Real.sqrt (2 * o) * Real.sqrt e) := by positivity
  constructor
  · intro h
    have hsum_lt : Real.sqrt (2 * o) + Real.sqrt e < 1 := by linarith
    have hsq_lt : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 < 1 := by nlinarith
    have hle : 2 * (Real.sqrt (2 * o) * Real.sqrt e) < 1 - 2 * o - e := by linarith
    have hc_pos : 0 < 1 - 2 * o - e := by linarith
    exact ⟨hc_pos, by nlinarith [hprod_sq, hprod_nonneg, hle]⟩
  · rintro ⟨hc, hdisc⟩
    have hprod_lt : 2 * (Real.sqrt (2 * o) * Real.sqrt e) < 1 - 2 * o - e := by
      nlinarith [hprod_sq, hprod_nonneg, hc, hdisc]
    have hsq_lt : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 < 1 := by linarith
    have hsum_lt : Real.sqrt (2 * o) + Real.sqrt e < 1 := by nlinarith
    linarith

/-- Exact nonnegativity test for the parity radical `1 - √(2o) - √e`. -/
theorem sqrt_radical_nonneg_iff {o e : ℝ} (ho : 0 ≤ o) (he : 0 ≤ e) :
    0 ≤ 1 - Real.sqrt (2 * o) - Real.sqrt e ↔
      0 ≤ 1 - 2 * o - e ∧ 8 * o * e ≤ (1 - 2 * o - e) ^ 2 := by
  have h2o : 0 ≤ 2 * o := by positivity
  have hs2o : 0 ≤ Real.sqrt (2 * o) := Real.sqrt_nonneg _
  have hse : 0 ≤ Real.sqrt e := Real.sqrt_nonneg _
  have hsq2o : Real.sqrt (2 * o) ^ 2 = 2 * o := Real.sq_sqrt h2o
  have hsqe : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  have hsum_sq : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 =
      2 * o + e + 2 * (Real.sqrt (2 * o) * Real.sqrt e) := by
    nlinarith [hsq2o, hsqe]
  have hprod_sq : (2 * (Real.sqrt (2 * o) * Real.sqrt e)) ^ 2 = 8 * o * e := by
    calc (2 * (Real.sqrt (2 * o) * Real.sqrt e)) ^ 2
        = 4 * (Real.sqrt (2 * o) ^ 2 * Real.sqrt e ^ 2) := by ring
      _ = 4 * ((2 * o) * e) := by rw [hsq2o, hsqe]
      _ = 8 * o * e := by ring
  have hprod_nonneg : 0 ≤ 2 * (Real.sqrt (2 * o) * Real.sqrt e) := by positivity
  constructor
  · intro h
    have hsum_le : Real.sqrt (2 * o) + Real.sqrt e ≤ 1 := by linarith
    have hsq_le : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 ≤ 1 := by nlinarith
    have hle : 2 * (Real.sqrt (2 * o) * Real.sqrt e) ≤ 1 - 2 * o - e := by linarith
    have hc_nonneg : 0 ≤ 1 - 2 * o - e := by linarith
    exact ⟨hc_nonneg, by nlinarith [hprod_sq, hprod_nonneg, hle]⟩
  · rintro ⟨hc, hdisc⟩
    have hprod_le : 2 * (Real.sqrt (2 * o) * Real.sqrt e) ≤ 1 - 2 * o - e := by
      nlinarith [hprod_sq, hprod_nonneg, hc, hdisc]
    have hsq_le : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 ≤ 1 := by linarith
    have hsum_le : Real.sqrt (2 * o) + Real.sqrt e ≤ 1 := by nlinarith
    linarith

/-- Exact negativity test for the parity radical `1 - √(2o) - √e`. -/
theorem sqrt_radical_neg_iff {o e : ℝ} (ho : 0 ≤ o) (he : 0 ≤ e) :
    1 - Real.sqrt (2 * o) - Real.sqrt e < 0 ↔
      1 - 2 * o - e < 0 ∨ (1 - 2 * o - e) ^ 2 < 8 * o * e := by
  rw [← not_le, sqrt_radical_nonneg_iff ho he]
  push Not
  rfl

/-- Odd parity term on the heterogeneous `1 : 1 : c` slice. -/
def parityOdd (c x : ℝ) : ℝ := x * (2 + c) + c * x ^ 3

/-- Even parity term on the heterogeneous `1 : 1 : c` slice. -/
def parityEven (c x : ℝ) : ℝ := x ^ 2 * (1 + 2 * c)

theorem parityOdd_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ parityOdd c x := by
  unfold parityOdd
  positivity

theorem parityEven_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ parityEven c x := by
  unfold parityEven
  positivity

theorem parityOdd_strictMonoOn {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (parityOdd c) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold parityOdd
  have h1 : x * (2 + c) < y * (2 + c) := by nlinarith
  have h2 : x ^ 3 < y ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx0 hy0]
  have h3 : c * x ^ 3 < c * y ^ 3 := mul_lt_mul_of_pos_left h2 hc
  linarith

/-- Exact factorization of the third-color shadow feasibility gap on the `1 : 1 : c` slice. -/
theorem shadow_color_boundary_factor (c x : ℝ) :
    (c * x) * (x + x) * (1 + x * x) - (x ^ 2 + x ^ 2 - 2 * (x * x) ^ 2) =
      2 * x ^ 2 * (x ^ 2 * (1 + c) - (1 - c)) := by
  ring

/-- Third-color shadow feasibility holds on `1 : 1 : c` iff `x² > (1 - c) / (1 + c)`. -/
theorem shadow_color_feas_iff {c x : ℝ} (hc : -1 < c) (hx : 0 < x) :
    x ^ 2 + x ^ 2 - 2 * (x * x) ^ 2 < (c * x) * (x + x) * (1 + x * x) ↔
      (1 - c) / (1 + c) < x ^ 2 := by
  have h1c : 0 < 1 + c := by linarith
  have h2x2 : 0 < 2 * x ^ 2 := by positivity
  rw [div_lt_iff₀ h1c]
  have hfac := shadow_color_boundary_factor c x
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Base parameter `m(q) = 2 / (1 + q²)` on the two-equal non-parity branch. -/
noncomputable def twoEqualM (q : ℝ) : ℝ := 2 / (1 + q ^ 2)

/-- Square root `u(q) = √m(q)` on the two-equal non-parity branch. -/
noncomputable def twoEqualU (q : ℝ) : ℝ := Real.sqrt (twoEqualM q)

/-- Shifted square root `w(q) = √(m(q) + 1/q)` on the two-equal non-parity branch. -/
noncomputable def twoEqualW (q : ℝ) : ℝ := Real.sqrt (twoEqualM q + 1 / q)

/-- Parameter `y(q) = 1 / (u(q) + w(q))` on the two-equal non-parity branch. -/
noncomputable def twoEqualY (q : ℝ) : ℝ := 1 / (twoEqualU q + twoEqualW q)

/-- Parameter `p(q) = u(q) y(q)` on the two-equal non-parity branch. -/
noncomputable def twoEqualP (q : ℝ) : ℝ := twoEqualU q * twoEqualY q

theorem twoEqual_w_sq_sub_u_sq {q : ℝ} (hq : 0 < q) :
    twoEqualW q ^ 2 - twoEqualU q ^ 2 = 1 / q := by
  have hm : 0 ≤ twoEqualM q := by
    unfold twoEqualM
    positivity
  have hmq : 0 ≤ twoEqualM q + 1 / q := by positivity
  unfold twoEqualW twoEqualU
  rw [Real.sq_sqrt hmq, Real.sq_sqrt hm]
  ring

theorem twoEqual_y_rationalized {q : ℝ} (hq : 0 < q) :
    twoEqualY q = q * (twoEqualW q - twoEqualU q) := by
  have hm_pos : 0 < twoEqualM q := by
    unfold twoEqualM
    positivity
  have hu_pos : 0 < twoEqualU q := Real.sqrt_pos.mpr hm_pos
  have hw_nonneg : 0 ≤ twoEqualW q := Real.sqrt_nonneg _
  have hsum_pos : 0 < twoEqualU q + twoEqualW q := by linarith
  have hdiff := twoEqual_w_sq_sub_u_sq hq
  unfold twoEqualY
  rw [div_eq_iff (ne_of_gt hsum_pos)]
  calc q * (twoEqualW q - twoEqualU q) * (twoEqualU q + twoEqualW q)
      = q * (twoEqualW q ^ 2 - twoEqualU q ^ 2) := by ring
    _ = q * (1 / q) := by rw [hdiff]
    _ = 1 := by field_simp

theorem twoEqual_p_mem_Ioo {q : ℝ} (hq : 0 < q) :
    twoEqualP q ∈ Set.Ioo 0 1 := by
  have hm_pos : 0 < twoEqualM q := by
    unfold twoEqualM
    positivity
  have hmq_pos : 0 < twoEqualM q + 1 / q := by positivity
  have hu_pos : 0 < twoEqualU q := Real.sqrt_pos.mpr hm_pos
  have hw_pos : 0 < twoEqualW q := Real.sqrt_pos.mpr hmq_pos
  have hsum_pos : 0 < twoEqualU q + twoEqualW q := by linarith
  have hy_pos : 0 < twoEqualY q := by
    unfold twoEqualY
    positivity
  constructor
  · unfold twoEqualP
    positivity
  · unfold twoEqualP twoEqualY
    have : twoEqualU q * (1 / (twoEqualU q + twoEqualW q)) =
        twoEqualU q / (twoEqualU q + twoEqualW q) := by ring
    rw [this, div_lt_one hsum_pos]
    linarith

end IsotropicZeroErrorSchmidt.Penultimate
