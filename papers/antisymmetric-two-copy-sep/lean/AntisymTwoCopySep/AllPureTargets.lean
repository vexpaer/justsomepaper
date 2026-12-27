import AntisymTwoCopySep.ExplicitProtocols

namespace AntisymTwoCopySep

namespace AllPureTargets

open OrderedField
open ConverseBounds
open ExplicitProtocols

variable {K : Type} [OrderedField K]

/-!
# Arbitrary Pure Targets at Equal Input Dimensions (Section 7, Theorem 4)

This module formalizes **Theorem 4 (`t:allpure`)** and eqs. (16)–(18) symbolically for
all `d ≥ 3` and all pure rank-3 or rank-4 targets with ordered Schmidt coefficients
`a₁ ≥ a₂ ≥ a₃ ≥ a₄ ≥ 0` (`λᵢ = aᵢ²`, `∑ λᵢ = 1`, `s = (∑ aᵢ)²`, `L_* = 2(a₁ a₄ + a₂ a₃)`):

1. **Reciprocal-pair rearrangement & AM–GM bound** (eq. (17)).
2. **Reduction to `x ≤ p`** without losing any feasible `p` in system (18).
3. **Converse**: system (18) + `x ≤ p` + `p ≤ 1` implies all six upper bounds in eq. (16).
4. **Achievability (Fourier–Motzkin + `q`-construction)**: any `p ≥ 0` obeying all six bounds
   in eq. (16) yields `x = max(L_* p, s p - Q)` satisfying (18) and `x ≤ p`, and setting
   `q = min(1 - K₀ x, (1 - p) / f)` yields valid separable instrument coordinates
   `(p + q f, (d - 1)/2 * (p(s - 1) - x) - q / d, K₀ x + q) ≤ (1, 1, 1)` with `q ≥ 0`.
5. **Uniform rank-3 and rank-4 specializations** recovering `3 / (2 (d - 1)²)` and `1 / (d - 1)²`.
-/

/-! ## Section 1: Reciprocal-Pair Rearrangement & AM–GM Bound (eq. (17)) -/

/-- Elementary `2 × 2` rearrangement inequality: if `x₁ ≥ x₂` and `y₁ ≥ y₂`, then
`x₁ y₂ + x₂ y₁ ≤ x₁ y₁ + x₂ y₂`. -/
theorem rearrangement_two (x1 x2 y1 y2 : K) (hx : x2 ≤ x1) (hy : y2 ≤ y1) :
    x1 * y2 + x2 * y1 ≤ x1 * y1 + x2 * y2 := by
  have hprod : (0 : K) ≤ (x1 - x2) * (y1 - y2) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hexp : (x1 - x2) * (y1 - y2) = (x1 * y1 + x2 * y2) - (x1 * y2 + x2 * y1) := by
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    ac_rfl
  exact sub_nonneg.mp (hexp ▸ hprod)

/-- Reciprocal-pair AM–GM inequality: for `a, b ≥ 0` and `r > 0`,
`2 a b ≤ a² r + b² / r`. -/
theorem reciprocal_pair_am_gm (a b r : K) (hr : 0 < r) :
    ofNat K 2 * (a * b) ≤ a * a * r + b * b / r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hsq : (0 : K) ≤ (a * r - b) * (a * r - b) / r :=
    div_nonneg (sq_nonneg _) hr
  have hexp : (a * r - b) * (a * r - b) / r = (a * a * r + b * b / r) - ofNat K 2 * (a * b) := by
    rw [div_eq_iff hr_ne]
    rw [sub_mul (a * a * r + b * b / r), right_distrib (a * a * r), div_mul_cancel hr_ne]
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_neg, neg_mul, neg_add, neg_neg]
    ac_rfl
  exact sub_nonneg.mp (hexp ▸ hsq)

/-- **Equation (17) Reciprocal-Pair Trace Bound**:
For ordered Schmidt amplitudes `a₁ ≥ a₂ ≥ a₃ ≥ a₄ ≥ 0` (`λᵢ = aᵢ²`) and positive
reciprocal-pair eigenvalues `(r₁, r₂, 1/r₂, 1/r₁)` of `D_*`,
`L_* = 2(a₁ a₄ + a₂ a₃) ≤ a₁² / r₁ + a₂² / r₂ + a₃² r₂ + a₄² r₁`. -/
theorem reciprocal_pair_four_bound (a1 a2 a3 a4 r1 r2 : K)
    (hr1 : 0 < r1) (hr2 : 0 < r2) :
    ofNat K 2 * (a1 * a4 + a2 * a3) ≤
      a1 * a1 / r1 + a2 * a2 / r2 + a3 * a3 * r2 + a4 * a4 * r1 := by
  have h1 := reciprocal_pair_am_gm a4 a1 r1 hr1
  have h2 := reciprocal_pair_am_gm a3 a2 r2 hr2
  have hadd := add_le_add h1 h2
  have hL : ofNat K 2 * (a4 * a1) + ofNat K 2 * (a3 * a2) =
      ofNat K 2 * (a1 * a4 + a2 * a3) := by
    rw [OrderedField.left_distrib]; ac_rfl
  have hR : a4 * a4 * r1 + a1 * a1 / r1 + (a3 * a3 * r2 + a2 * a2 / r2) =
      a1 * a1 / r1 + a2 * a2 / r2 + a3 * a3 * r2 + a4 * a4 * r1 := by ac_rfl
  rwa [hL, hR] at hadd

/-! ## Section 2: Reduction to `x ≤ p` in System (18) -/

/-- **Section 7 Reduction (`x ≤ p` without loss of feasibility)**:
For `d ≥ 3` and `s ≤ 4`, if `(p, x)` satisfies system (18) with `p < x` and `0 ≤ L_* ≤ 1`,
then `(p, p)` also satisfies system (18) together with `p ≤ p`. -/
theorem allpure_reduce_x_le_p {d : Nat} (hd : 3 ≤ d)
    (s Lstar p x : K)
    (hs_le4 : s ≤ ofNat K 4)
    (hL_le1 : Lstar ≤ 1)
    (hp0 : 0 ≤ p)
    (hx_gt_p : p ≤ x)
    (hx_K0 : x ≤ 1 / K0 K d d) :
    Lstar * p ≤ p ∧
    p ≤ 1 / K0 K d d ∧
    (s - 1) * p + vParam K d d * p ≤ PB K d ∧
    s * p - p ≤ QEq K d := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hK0_pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hddm1_pos : (0 : K) < ofNat K (d * (d - 1)) :=
    ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have hK0_ne : K0 K d d ≠ 0 := ne_of_gt hK0_pos
  have hp_K0 : p ≤ 1 / K0 K d d := le_trans hx_gt_p hx_K0
  refine ⟨?_, hp_K0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hL_le1 hp0
    rwa [one_mul'] at this
  · -- (s - 1 + v) * p ≤ (4 - 2/d) / (d - 1)^2 ≤ 2(d + 1) / (d (d - 1)) = PB
    have hcoeff : (s - 1) + vParam K d d ≤ ofNat K 4 - ofNat K 2 / ofNat K d := by
      unfold vParam DNat
      simp only [Nat.min_self]
      have h1 : s - 1 + (1 - ofNat K 2 / ofNat K d) = s - ofNat K 2 / ofNat K d := by
        simp only [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := (s + -(ofNat K 2 / ofNat K d)) + (1 + -1)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [h1]
      exact sub_le_sub_right hs_le4 _
    have h4m2d_nonneg : (0 : K) ≤ ofNat K 4 - ofNat K 2 / ofNat K d := by
      have h2d : ofNat K 2 / ofNat K d ≤ ofNat K 4 := by
        rw [div_le_iff hd_pos, ← ofNat_mul]
        exact ofNat_le_ofNat (by omega)
      exact sub_nonneg.mpr h2d
    have hstep1 : (s - 1) * p + vParam K d d * p ≤
        (ofNat K 4 - ofNat K 2 / ofNat K d) * (1 / K0 K d d) := by
      rw [← right_distrib]
      exact le_trans (mul_le_mul_of_nonneg_right hcoeff hp0)
        (mul_le_mul_of_nonneg_left hp_K0 h4m2d_nonneg)
    have hstep2 : (ofNat K 4 - ofNat K 2 / ofNat K d) * (1 / K0 K d d) ≤ PB K d := by
      rw [mul_div_assoc, mul_one]
      have hnum : ofNat K 4 - ofNat K 2 / ofNat K d = ofNat K (4 * d - 2) / ofNat K d := by
        rw [eq_div_iff hd_ne, sub_mul, div_mul_cancel hd_ne, ← ofNat_mul]
        have hnat : ofNat K (4 * d) = ofNat K (4 * d - 2) + ofNat K 2 := by
          rw [← ofNat_add]; congr 1; omega
        rw [hnat, add_sub_cancel]
      rw [hnum, div_div _ _ _ hd_ne hK0_ne, div_le_iff (mul_pos hd_pos hK0_pos)]
      unfold PB K0 K0Nat
      rw [div_mul_eq_mul_div, le_div_iff hddm1_pos]
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      apply ofNat_le_ofNat
      -- (4d - 2) * (d * (d - 1)) ≤ 2(d + 1) * (d * ((d - 1) * (d - 1)))
      -- Factor out d * (d - 1): 4d - 2 ≤ 2(d + 1)(d - 1) = 2 d^2 - 2 ⇔ 4d ≤ 2 d^2
      have hcore : 4 * d - 2 ≤ 2 * (d + 1) * (d - 1) := by
        cases d with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ m => simp [Nat.add_mul, Nat.mul_add]; omega
      have hmul := Nat.mul_le_mul_right (d * (d - 1)) hcore
      have hR : 2 * (d + 1) * (d - 1) * (d * (d - 1)) =
          2 * (d + 1) * (d * ((d - 1) * (d - 1))) := by ac_rfl
      rwa [hR] at hmul
    exact le_trans hstep1 hstep2
  · -- s * p - p = (s - 1) * p ≤ 3 / (d - 1)^2 ≤ (d + 1) / (d - 1) = QEq
    have hs1 : s - 1 ≤ ofNat K 3 := by
      have h4 : ofNat K 4 - 1 = ofNat K 3 := by
        have : ofNat K 4 = ofNat K 3 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [this, add_sub_cancel]
      rw [← h4]
      exact sub_le_sub_right hs_le4 1
    have hstep1 : s * p - p ≤ ofNat K 3 * (1 / K0 K d d) := by
      have hL : s * p - p = (s - 1) * p := by rw [sub_mul, one_mul']
      rw [hL]
      exact le_trans (mul_le_mul_of_nonneg_right hs1 hp0)
        (mul_le_mul_of_nonneg_left hp_K0 (ofNat_nonneg _))
    have hstep2 : ofNat K 3 * (1 / K0 K d d) ≤ QEq K d := by
      rw [mul_div_assoc, mul_one, div_le_iff hK0_pos]
      unfold QEq K0 K0Nat
      rw [div_mul_eq_mul_div, le_div_iff hdm1_pos]
      rw [← ofNat_mul, ← ofNat_mul]
      apply ofNat_le_ofNat
      have hcore : 3 ≤ (d + 1) * (d - 1) := by
        cases d with
        | zero => omega
        | succ k => simp [Nat.add_mul]; omega
      have hmul := Nat.mul_le_mul_right (d - 1) hcore
      have hR : (d + 1) * (d - 1) * (d - 1) = (d + 1) * ((d - 1) * (d - 1)) := by ac_rfl
      rwa [hR] at hmul
    exact le_trans hstep1 hstep2

/-! ## Section 3: Converse — System (18) + `x ≤ p` Implies All Six Bounds of eq. (16) -/

/-- **Theorem 4 (`t:allpure`, eq. (16)) Converse**:
Any `(p, x)` satisfying system (18) with `p ≤ 1`, `x ≤ p`, `s > 1`, `L_* > 0`
satisfies all six upper bounds in eq. (16). -/
theorem allpure_converse_six_bounds {d : Nat} (hd : 3 ≤ d)
    (s Lstar p x : K)
    (hs1 : 1 < s)
    (hL0 : 0 < Lstar)
    (hp1 : p ≤ 1)
    (hxp : x ≤ p)
    (h18a : Lstar * p ≤ x)
    (h18b : x ≤ 1 / K0 K d d)
    (h18c : (s - 1) * p + vParam K d d * x ≤ PB K d)
    (h18d : s * p - x ≤ QEq K d) :
    p ≤ 1 ∧
    p ≤ 1 / (K0 K d d * Lstar) ∧
    p ≤ PB K d / (s - 1 + vParam K d d * Lstar) ∧
    p ≤ (QEq K d + 1 / K0 K d d) / s ∧
    p ≤ (PB K d + vParam K d d * QEq K d) / ((1 + vParam K d d) * s - 1) ∧
    p ≤ QEq K d / (s - 1) := by
  have hK0_pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hv_pos : (0 : K) < vParam K d d := vParam_pos hd hd
  have hs_pos : (0 : K) < s := lt_trans zero_lt_one hs1
  have hsm1_pos : (0 : K) < s - 1 := sub_pos.mpr hs1
  refine ⟨hp1, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2. p ≤ 1 / (K0 * L*)
    rw [le_div_iff (mul_pos hK0_pos hL0)]
    have h1 := le_trans h18a h18b
    have h2 := (le_div_iff hK0_pos).mp h1
    have hre : Lstar * p * K0 K d d = p * (K0 K d d * Lstar) := by ac_rfl
    rwa [hre] at h2
  · -- 3. p ≤ PB / (s - 1 + v * L*)
    have hden_pos : (0 : K) < s - 1 + vParam K d d * Lstar :=
      add_pos_of_pos_of_nonneg hsm1_pos (le_of_lt (mul_pos hv_pos hL0))
    rw [le_div_iff hden_pos]
    have hmul : vParam K d d * (Lstar * p) ≤ vParam K d d * x :=
      mul_le_mul_of_nonneg_left h18a (le_of_lt hv_pos)
    have hle := le_trans (OrderedField.add_le_add_left ((s - 1) * p) hmul) h18c
    have hL : (s - 1) * p + vParam K d d * (Lstar * p) = p * (s - 1 + vParam K d d * Lstar) := by
      rw [OrderedField.left_distrib]; ac_rfl
    rwa [hL] at hle
  · -- 4. p ≤ (Q + 1 / K0) / s
    rw [le_div_iff hs_pos, OrderedField.mul_comm]
    have hsp : s * p ≤ QEq K d + x := by
      have := add_le_add_right x h18d
      rwa [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-x), add_neg_cancel', add_zero] at this
    exact le_trans hsp (OrderedField.add_le_add_left (QEq K d) h18b)
  · -- 5. p ≤ (PB + v Q) / ((1 + v) s - 1)
    have hden_pos : (0 : K) < (1 + vParam K d d) * s - 1 := by
      have hgt : (1 : K) < (1 + vParam K d d) * s := by
        have h1v : (1 : K) < 1 + vParam K d d := by
          have := OrderedField.add_lt_add_left (1 : K) hv_pos
          rwa [add_zero] at this
        have hs_lt : s < (1 + vParam K d d) * s := by
          have := mul_lt_mul_of_pos_right h1v hs_pos
          rwa [one_mul'] at this
        exact lt_trans hs1 hs_lt
      exact sub_pos.mpr hgt
    rw [le_div_iff hden_pos]
    have hv_d := mul_le_mul_of_nonneg_left h18d (le_of_lt hv_pos)
    have hadd := add_le_add h18c hv_d
    have hL : (s - 1) * p + vParam K d d * x + vParam K d d * (s * p - x) =
        p * ((1 + vParam K d d) * s - 1) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul]
      refine Eq.trans (b :=
        (p * s + p * (vParam K d d * s) + -p) +
        (vParam K d d * x + -(vParam K d d * x))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    rwa [hL] at hadd
  · -- 6. p ≤ Q / (s - 1)
    rw [le_div_iff hsm1_pos, OrderedField.mul_comm]
    have hle : (s - 1) * p ≤ s * p - x := by
      rw [sub_mul, one_mul', OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      exact OrderedField.add_le_add_left (s * p) (neg_le_neg hxp)
    exact le_trans hle h18d

/-! ## Section 4: Achievability — Six Bounds → System (18) → Valid Instrument -/

/-- **Theorem 4 (`t:allpure`) Reverse Elimination (Fourier–Motzkin)**:
Given any `p ≥ 0` obeying all six bounds of eq. (16) (with `1 < s`, `0 < L_* ≤ 1`),
`x = max(L_* p, s p - Q)` satisfies system (18) and `x ≤ p`. -/
theorem allpure_x_from_six_bounds {d : Nat} (hd : 3 ≤ d)
    (s Lstar p : K)
    (hs1 : 1 < s)
    (hL0 : 0 < Lstar)
    (hL1 : Lstar ≤ 1)
    (hp0 : 0 ≤ p)
    (hb2 : p ≤ 1 / (K0 K d d * Lstar))
    (hb3 : p ≤ PB K d / (s - 1 + vParam K d d * Lstar))
    (hb4 : p ≤ (QEq K d + 1 / K0 K d d) / s)
    (hb5 : p ≤ (PB K d + vParam K d d * QEq K d) / ((1 + vParam K d d) * s - 1))
    (hb6 : p ≤ QEq K d / (s - 1)) :
    ∃ x : K,
      Lstar * p ≤ x ∧
      x ≤ p ∧
      x ≤ 1 / K0 K d d ∧
      (s - 1) * p + vParam K d d * x ≤ PB K d ∧
      s * p - x ≤ QEq K d := by
  have hK0_pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hv_pos : (0 : K) < vParam K d d := vParam_pos hd hd
  have hs_pos : (0 : K) < s := lt_trans zero_lt_one hs1
  have hsm1_pos : (0 : K) < s - 1 := sub_pos.mpr hs1
  rcases OrderedField.le_total (Lstar * p) (s * p - QEq K d) with hmax | hmax
  · -- Case x = s * p - Q
    refine ⟨s * p - QEq K d, hmax, ?_, ?_, ?_, ?_⟩
    · -- s * p - Q ≤ p ⇔ (s - 1) * p ≤ Q
      have h1 : p * (s - 1) ≤ QEq K d := (le_div_iff hsm1_pos).mp hb6
      have h2 := sub_le_sub_right (add_le_add_right p h1) (QEq K d)
      have hL : p * (s - 1) + p - QEq K d = s * p - QEq K d := by
        rw [mul_sub, mul_one, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := (s * p + -(QEq K d)) + (p + -p)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero, ← OrderedField.sub_eq_add_neg]
      have hR : QEq K d + p - QEq K d = p := by
        rw [OrderedField.add_comm, add_sub_cancel]
      rwa [hL, hR] at h2
    · -- s * p - Q ≤ 1 / K0
      have h1 : p * s ≤ QEq K d + 1 / K0 K d d := (le_div_iff hs_pos).mp hb4
      have h2 := sub_le_sub_right h1 (QEq K d)
      have hR : QEq K d + 1 / K0 K d d - QEq K d = 1 / K0 K d d := by
        rw [OrderedField.add_comm, add_sub_cancel]
      rw [OrderedField.mul_comm p s, hR] at h2
      exact h2
    · -- (s - 1) * p + v * (s * p - Q) ≤ PB
      have hden_pos : (0 : K) < (1 + vParam K d d) * s - 1 := by
        have h1v : (1 : K) < 1 + vParam K d d := by
          have := OrderedField.add_lt_add_left (1 : K) hv_pos
          rwa [add_zero] at this
        have hs_lt : s < (1 + vParam K d d) * s := by
          have := mul_lt_mul_of_pos_right h1v hs_pos
          rwa [one_mul'] at this
        exact sub_pos.mpr (lt_trans hs1 hs_lt)
      have h1 : p * ((1 + vParam K d d) * s - 1) ≤ PB K d + vParam K d d * QEq K d :=
        (le_div_iff hden_pos).mp hb5
      have h2 := sub_le_sub_right h1 (vParam K d d * QEq K d)
      rw [add_sub_cancel] at h2
      have hL : p * ((1 + vParam K d d) * s - 1) - vParam K d d * QEq K d =
          (s - 1) * p + vParam K d d * (s * p - QEq K d) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', mul_one, mul_neg, neg_mul]
        ac_rfl
      rwa [hL] at h2
    · -- s * p - (s * p - Q) = Q ≤ Q
      have hEq : s * p - (s * p - QEq K d) = QEq K d := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
        refine Eq.trans (b := QEq K d + (s * p + -(s * p))) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [hEq]; exact le_refl _
  · -- Case x = L* * p
    refine ⟨Lstar * p, le_refl _, ?_, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hL1 hp0
      rwa [one_mul'] at this
    · have h1 : p * (K0 K d d * Lstar) ≤ 1 := (le_div_iff (mul_pos hK0_pos hL0)).mp hb2
      rw [le_div_iff hK0_pos]
      have hre : Lstar * p * K0 K d d = p * (K0 K d d * Lstar) := by ac_rfl
      rwa [hre]
    · have hden_pos : (0 : K) < s - 1 + vParam K d d * Lstar :=
        add_pos_of_pos_of_nonneg hsm1_pos (le_of_lt (mul_pos hv_pos hL0))
      have h1 : p * (s - 1 + vParam K d d * Lstar) ≤ PB K d := (le_div_iff hden_pos).mp hb3
      have hre : (s - 1) * p + vParam K d d * (Lstar * p) =
          p * (s - 1 + vParam K d d * Lstar) := by
        rw [OrderedField.left_distrib]; ac_rfl
      rwa [hre]
    · -- s * p - L* * p ≤ Q ⇔ s * p - Q ≤ L* * p (which is hmax!)
      have h1 := add_le_add_right (QEq K d) hmax
      have hL : s * p - QEq K d + QEq K d = s * p := by
        rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          OrderedField.add_comm (-(QEq K d)), add_neg_cancel', add_zero]
      rw [hL] at h1
      have h2 := sub_le_sub_right h1 (Lstar * p)
      have hR : Lstar * p + QEq K d - Lstar * p = QEq K d := by
        rw [OrderedField.add_comm, add_sub_cancel]
      rwa [hR] at h2

/-- **Theorem 4 (`t:allpure`) Explicit Instrument Coordinate Feasibility**:
Given `(p, x)` satisfying system (18) with `p ≤ 1`, setting `q = min(1 - K₀ x, (1 - p) / f)`
gives `q ≥ 0` and all three diagonal-effect coordinates
`(p + q f, (d - 1)/2 * (p(s - 1) - x) - q / d, K₀ x + q)` at most `1`. -/
theorem allpure_instrument_feasible {d : Nat} (hd : 3 ≤ d)
    (s p x : K)
    (hp1 : p ≤ 1)
    (h18b : x ≤ 1 / K0 K d d)
    (h18c : (s - 1) * p + vParam K d d * x ≤ PB K d)
    (h18d : s * p - x ≤ QEq K d) :
    ∃ q : K,
      0 ≤ q ∧
      p + q * fEq K d ≤ 1 ∧
      (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) - q / ofNat K d ≤ 1 ∧
      K0 K d d * x + q ≤ 1 := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hK0_pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hf_pos : (0 : K) < fEq K d := div_pos (ofNat_pos (by omega)) (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have hK0_ne : K0 K d d ≠ 0 := ne_of_gt hK0_pos
  have hf_ne : fEq K d ≠ 0 := ne_of_gt hf_pos
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hddm1_ne : ofNat K (d * (d - 1)) ≠ 0 :=
    ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hqA0 : (0 : K) ≤ 1 - K0 K d d * x := by
    have h1 : K0 K d d * x ≤ 1 := by
      have := (le_div_iff hK0_pos).mp h18b
      rwa [OrderedField.mul_comm] at this
    exact sub_nonneg.mpr h1
  have hqB0 : (0 : K) ≤ (1 - p) / fEq K d := div_nonneg (sub_nonneg.mpr hp1) hf_pos
  rcases OrderedField.le_total (1 - K0 K d d * x) ((1 - p) / fEq K d) with hmin | hmin
  · -- Case q = 1 - K0 * x
    refine ⟨1 - K0 K d d * x, hqA0, ?_, ?_, ?_⟩
    · -- p + q * f ≤ 1
      have hqf : (1 - K0 K d d * x) * fEq K d ≤ 1 - p := (le_div_iff hf_pos).mp hmin
      have hadd := OrderedField.add_le_add_left p hqf
      have hR : p + (1 - p) = 1 := by
        rw [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := 1 + (p + -p)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rwa [hR] at hadd
    · -- Coordinate 1 ≤ 1 ⇔ (s - 1) p + v x ≤ PB!
      -- Multiply by 2 / (d - 1) > 0:
      -- (p(s - 1) - x) - 2/(d(d-1)) * (1 - (d-1)^2 x) ≤ 2/(d-1)
      -- ⇔ (s - 1) p + (2(d-1)/d - 1) x ≤ 2/(d-1) + 2/(d(d-1)) = 2(d+1)/(d(d-1)) = PB!
      -- Notice 2(d-1)/d - 1 = (2d - 2 - d)/d = (d - 2)/d = 1 - 2/d = v!
      have hmid_id : (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) -
          (1 - K0 K d d * x) / ofNat K d - 1 =
          (ofNat K (d - 1) / ofNat K 2) * ((s - 1) * p + vParam K d d * x - PB K d) := by
        unfold PB vParam K0 K0Nat DNat
        simp only [Nat.min_self]
        -- Multiply both sides by 2 * d > 0 to clear all denominators
        have h2d_ne : ofNat K 2 * ofNat K d ≠ 0 := mul_ne_zero h2_ne hd_ne
        have hmul_eq : ((ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) -
            (1 - ofNat K ((d - 1) * (d - 1)) * x) / ofNat K d - 1) * (ofNat K 2 * ofNat K d) =
            ((ofNat K (d - 1) / ofNat K 2) * ((s - 1) * p + (1 - ofNat K 2 / ofNat K d) * x -
              ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)))) * (ofNat K 2 * ofNat K d) := by
          have hL1 : (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) * (ofNat K 2 * ofNat K d) =
              ofNat K d * ofNat K (d - 1) * (p * (s - 1) - x) := by
            have hre : (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) * (ofNat K 2 * ofNat K d) =
                (ofNat K (d - 1) / ofNat K 2 * ofNat K 2) * (ofNat K d * (p * (s - 1) - x)) := by ac_rfl
            rw [hre, div_mul_cancel h2_ne]; ac_rfl
          have hL2 : (1 - ofNat K ((d - 1) * (d - 1)) * x) / ofNat K d * (ofNat K 2 * ofNat K d) =
              ofNat K 2 * (1 - ofNat K ((d - 1) * (d - 1)) * x) := by
            have hre : (1 - ofNat K ((d - 1) * (d - 1)) * x) / ofNat K d * (ofNat K 2 * ofNat K d) =
                ofNat K 2 * ((1 - ofNat K ((d - 1) * (d - 1)) * x) / ofNat K d * ofNat K d) := by ac_rfl
            rw [hre, div_mul_cancel hd_ne]
          have hR1 : (ofNat K (d - 1) / ofNat K 2) *
              ((s - 1) * p + (1 - ofNat K 2 / ofNat K d) * x -
                ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1))) * (ofNat K 2 * ofNat K d) =
              ofNat K d * ofNat K (d - 1) * ((s - 1) * p) +
              ofNat K (d - 1) * (ofNat K d - ofNat K 2) * x -
              ofNat K (2 * (d + 1)) := by
            have hre : (ofNat K (d - 1) / ofNat K 2) *
                ((s - 1) * p + (1 - ofNat K 2 / ofNat K d) * x -
                  ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1))) * (ofNat K 2 * ofNat K d) =
                (ofNat K (d - 1) / ofNat K 2 * ofNat K 2) *
                (ofNat K d * ((s - 1) * p + (1 - ofNat K 2 / ofNat K d) * x -
                  ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)))) := by ac_rfl
            rw [hre, div_mul_cancel h2_ne]
            rw [mul_sub, OrderedField.left_distrib (ofNat K d),
              mul_sub, OrderedField.left_distrib (ofNat K (d - 1))]
            have hvx : ofNat K (d - 1) * (ofNat K d * ((1 - ofNat K 2 / ofNat K d) * x)) =
                ofNat K (d - 1) * (ofNat K d - ofNat K 2) * x := by
              have h1 : ofNat K d * (1 - ofNat K 2 / ofNat K d) = ofNat K d - ofNat K 2 := by
                rw [mul_sub, mul_one, OrderedField.mul_comm, div_mul_cancel hd_ne]
              have hre2 : ofNat K (d - 1) * (ofNat K d * ((1 - ofNat K 2 / ofNat K d) * x)) =
                  ofNat K (d - 1) * ((ofNat K d * (1 - ofNat K 2 / ofNat K d)) * x) := by ac_rfl
              rw [hre2, h1]; ac_rfl
            have hpb : ofNat K (d - 1) * (ofNat K d * (ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)))) =
                ofNat K (2 * (d + 1)) := by
              have hdd : ofNat K (d - 1) * ofNat K d = ofNat K (d * (d - 1)) := by
                rw [OrderedField.mul_comm, ← ofNat_mul]
              have hre2 : ofNat K (d - 1) * (ofNat K d * (ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)))) =
                  (ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1))) * (ofNat K (d - 1) * ofNat K d) := by ac_rfl
              rw [hre2, hdd, div_mul_cancel hddm1_ne]
            rw [hvx, hpb]
            have hsp : ofNat K (d - 1) * (ofNat K d * ((s - 1) * p)) =
                ofNat K d * ofNat K (d - 1) * ((s - 1) * p) := by ac_rfl
            rw [hsp]
          rw [sub_mul, sub_mul, hL1, hL2, hR1, one_mul']
          -- Now both sides are pure polynomials in d, x, p, s!
          have hx_coeff : -(ofNat K d * ofNat K (d - 1)) + ofNat K 2 * ofNat K ((d - 1) * (d - 1)) =
              ofNat K (d - 1) * (ofNat K d - ofNat K 2) := by
            have hsq : ofNat K ((d - 1) * (d - 1)) = ofNat K (d - 1) * ofNat K (d - 1) := ofNat_mul _ _
            rw [hsq]
            have h2dm1 : ofNat K 2 * ofNat K (d - 1) = ofNat K d + (ofNat K d - ofNat K 2) := by
              have hd2 : ofNat K d = ofNat K (d - 1) + 1 := by
                rw [← ofNat_one, ← ofNat_add]; congr 1; omega
              have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
              rw [hd2, h2]
              simp only [OrderedField.sub_eq_add_neg, right_distrib, one_mul', neg_add]
              refine Eq.trans (b :=
                (ofNat K (d - 1) + ofNat K (d - 1)) + (1 + -1) + (1 + -1)) ?_ ?_
              · rw [add_neg_cancel', add_zero, add_zero]
              · ac_rfl
            have hre : -(ofNat K d * ofNat K (d - 1)) + ofNat K 2 * (ofNat K (d - 1) * ofNat K (d - 1)) =
                ofNat K (d - 1) * (ofNat K 2 * ofNat K (d - 1) - ofNat K d) := by
              rw [mul_sub]; simp only [OrderedField.sub_eq_add_neg]; ac_rfl
            rw [hre, h2dm1, OrderedField.add_comm (ofNat K d), add_sub_cancel]
          have hconst : ofNat K 2 + ofNat K 2 * ofNat K d = ofNat K (2 * (d + 1)) := by
            rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
          have hL_simp : ofNat K d * ofNat K (d - 1) * (p * (s - 1) - x) -
              ofNat K 2 * (1 - ofNat K ((d - 1) * (d - 1)) * x) - ofNat K 2 * ofNat K d =
              ofNat K d * ofNat K (d - 1) * ((s - 1) * p) +
              (-(ofNat K d * ofNat K (d - 1)) + ofNat K 2 * ofNat K ((d - 1) * (d - 1))) * x -
              (ofNat K 2 + ofNat K 2 * ofNat K d) := by
            simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
              one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
            ac_rfl
          rw [hL_simp, hx_coeff, hconst]
        -- Cancel (2 * d) ≠ 0
        have hdiff0 : (((ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) -
            (1 - ofNat K ((d - 1) * (d - 1)) * x) / ofNat K d - 1) -
            (ofNat K (d - 1) / ofNat K 2) * ((s - 1) * p + (1 - ofNat K 2 / ofNat K d) * x -
              ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)))) *
            (ofNat K 2 * ofNat K d) = 0 := by
          rw [sub_mul, hmul_eq, sub_self]
        rcases mul_eq_zero_iff.mp hdiff0 with h | h
        · have h2 := congrArg (· + (ofNat K (d - 1) / ofNat K 2) *
              ((s - 1) * p + (1 - ofNat K 2 / ofNat K d) * x -
                ofNat K (2 * (d + 1)) / ofNat K (d * (d - 1)))) h
          rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
            OrderedField.add_comm (-_), add_neg_cancel', add_zero, zero_add'] at h2
          exact h2
        · exact absurd h h2d_ne
      have hnonpos : (s - 1) * p + vParam K d d * x - PB K d ≤ 0 := by
        have := sub_nonneg.mpr h18c
        have hneg := neg_le_neg this
        rw [neg_zero] at hneg
        have heq : -(PB K d - ((s - 1) * p + vParam K d d * x)) =
            (s - 1) * p + vParam K d d * x - PB K d := by
          simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
        rwa [heq] at hneg
      have hprod_le : (ofNat K (d - 1) / ofNat K 2) * ((s - 1) * p + vParam K d d * x - PB K d) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hnonpos (div_nonneg (le_of_lt hdm1_pos) h2_pos)
        rwa [mul_zero] at this
      rw [← hmid_id] at hprod_le
      have hadd := add_le_add_right (1 : K) hprod_le
      rwa [zero_add', OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-1), add_neg_cancel', add_zero] at hadd
    · -- K0 * x + (1 - K0 * x) = 1 ≤ 1
      have h1 : K0 K d d * x + (1 - K0 K d d * x) = 1 := by
        rw [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := 1 + (K0 K d d * x + -(K0 K d d * x))) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [h1]; exact le_refl 1
  · -- Case q = (1 - p) / f
    refine ⟨(1 - p) / fEq K d, hqB0, ?_, ?_, ?_⟩
    · -- p + ((1 - p) / f) * f = 1 ≤ 1
      rw [div_mul_cancel hf_ne]
      have h1 : p + (1 - p) = 1 := by
        rw [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := 1 + (p + -p)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [h1]; exact le_refl 1
    · -- Coordinate 1 ≤ 1 ⇔ s p - x ≤ QEq!
      -- Note q / d = (1 - p) / (d * f) = (d - 1)/2 * (1 - p)!
      have hqd : (1 - p) / fEq K d / ofNat K d = (ofNat K (d - 1) / ofNat K 2) * (1 - p) := by
        rw [div_div _ _ _ hf_ne hd_ne, div_eq_iff (mul_ne_zero hf_ne hd_ne)]
        unfold fEq
        have hdf : ofNat K 2 / ofNat K (d * (d - 1)) * ofNat K d = ofNat K 2 / ofNat K (d - 1) := by
          rw [div_mul_eq_mul_div, div_eq_div_iff hddm1_ne hdm1_ne, ofNat_mul]; ac_rfl
        rw [hdf]
        have hre : (ofNat K (d - 1) / ofNat K 2) * (1 - p) * (ofNat K 2 / ofNat K (d - 1)) =
            (ofNat K (d - 1) / ofNat K 2 * (ofNat K 2 / ofNat K (d - 1))) * (1 - p) := by ac_rfl
        rw [hre, div_mul_div _ _ _ _ h2_ne hdm1_ne, OrderedField.mul_comm (ofNat K (d - 1)) (ofNat K 2),
          div_self (mul_ne_zero h2_ne hdm1_ne), one_mul']
      -- Wait: (d-1)/2 * (p(s-1) - x) - (d-1)/2 * (1 - p) = (d-1)/2 * (s p - x - 1)
      -- ≤ 1 ⇔ s p - x - 1 ≤ 2/(d-1) ⇔ s p - x ≤ 1 + 2/(d-1) = (d+1)/(d-1) = QEq!
      have hmid_id : (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x) -
          (1 - p) / fEq K d / ofNat K d - 1 =
          (ofNat K (d - 1) / ofNat K 2) * (s * p - x - QEq K d) := by
        rw [hqd, ← mul_sub]
        have hQ1 : QEq K d = 1 + ofNat K 2 / ofNat K (d - 1) := by
          unfold QEq
          rw [div_eq_iff hdm1_ne, right_distrib, one_mul', div_mul_cancel hdm1_ne]
          have hnat : ofNat K (d + 1) = ofNat K (d - 1) + ofNat K 2 := by
            rw [← ofNat_add]; congr 1; omega
          exact hnat
        have h1_eq : (1 : K) = (ofNat K (d - 1) / ofNat K 2) * (ofNat K 2 / ofNat K (d - 1)) := by
          rw [div_mul_div _ _ _ _ h2_ne hdm1_ne, OrderedField.mul_comm (ofNat K (d - 1)),
            div_self (mul_ne_zero h2_ne hdm1_ne)]
        have hstep : (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x - (1 - p)) - 1 =
            (ofNat K (d - 1) / ofNat K 2) * (p * (s - 1) - x - (1 - p)) -
            (ofNat K (d - 1) / ofNat K 2) * (ofNat K 2 / ofNat K (d - 1)) := by
          rw [← h1_eq]
        rw [hQ1, hstep, ← mul_sub]
        congr 1
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg, mul_one, neg_add, neg_neg]
        refine Eq.trans (b :=
          (p * s + -x + -1 + -(ofNat K 2 / ofNat K (d - 1))) + (p + -p)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]; ac_rfl
      have hnonpos : s * p - x - QEq K d ≤ 0 := by
        have := sub_nonneg.mpr h18d
        have hneg := neg_le_neg this
        rw [neg_zero] at hneg
        have heq : -(QEq K d - (s * p - x)) = s * p - x - QEq K d := by
          simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
        rwa [heq] at hneg
      have hprod_le : (ofNat K (d - 1) / ofNat K 2) * (s * p - x - QEq K d) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hnonpos (div_nonneg (le_of_lt hdm1_pos) h2_pos)
        rwa [mul_zero] at this
      rw [← hmid_id] at hprod_le
      have hadd := add_le_add_right (1 : K) hprod_le
      rwa [zero_add', OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-1), add_neg_cancel', add_zero] at hadd
    · -- K0 * x + (1 - p) / f ≤ 1 (since (1 - p) / f ≤ 1 - K0 * x)
      have hadd := OrderedField.add_le_add_left (K0 K d d * x) hmin
      have hR : K0 K d d * x + (1 - K0 K d d * x) = 1 := by
        rw [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := 1 + (K0 K d d * x + -(K0 K d d * x))) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rwa [hR] at hadd

/-! ## Section 5: Uniform Rank-3 & Rank-4 Specializations of eq. (16) -/

/-- **Theorem 4 Uniform Rank-3 Specialization (`s = 3`, `L_* = 2/3`)**:
For all `d ≥ 3`, `p = 3 / (2 (d - 1)²)` equals `1 / (K₀ L_*)` and satisfies all six
inequalities of eq. (16). -/
theorem allpure_uniform_rank3_value {d : Nat} (hd : 3 ≤ d) :
    let p : K := ofNat K 3 / (ofNat K 2 * K0 K d d)
    p = 1 / (K0 K d d * (ofNat K 2 / ofNat K 3)) ∧
    p ≤ 1 ∧
    p ≤ PB K d / (ofNat K 3 - 1 + vParam K d d * (ofNat K 2 / ofNat K 3)) ∧
    p ≤ (QEq K d + 1 / K0 K d d) / ofNat K 3 ∧
    p ≤ (PB K d + vParam K d d * QEq K d) / ((1 + vParam K d d) * ofNat K 3 - 1) ∧
    p ≤ QEq K d / (ofNat K 3 - 1) := by
  dsimp only
  have hK0_pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hK0_ne : K0 K d d ≠ 0 := ne_of_gt hK0_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h3_ne : ofNat K 3 ≠ 0 := ne_of_gt h3_pos
  have hp_eq : ofNat K 3 / (ofNat K 2 * K0 K d d) =
      1 / (K0 K d d * (ofNat K 2 / ofNat K 3)) := by
    have hRne : K0 K d d * (ofNat K 2 / ofNat K 3) ≠ 0 :=
      mul_ne_zero hK0_ne (ne_of_gt (div_pos h2_pos h3_pos))
    rw [div_eq_div_iff (mul_ne_zero h2_ne hK0_ne) hRne, one_mul', mul_div_assoc,
      mul_div_assoc, OrderedField.mul_comm (ofNat K 3), ← mul_div_assoc, div_self h3_ne, mul_one]; ac_rfl
  -- Use allpure_converse_six_bounds with x = 1 / K0, p = 3 / (2 K0)!
  -- First check x = 1 / K0 satisfies (18) and x ≤ p!
  have hxp : 1 / K0 K d d ≤ ofNat K 3 / (ofNat K 2 * K0 K d d) := by
    rw [div_le_iff hK0_pos, div_mul_eq_mul_div, le_div_iff (mul_pos h2_pos hK0_pos), one_mul']
    have hL : ofNat K 2 * K0 K d d = K0 K d d * ofNat K 2 := by ac_rfl
    have hR : ofNat K 3 * K0 K d d = K0 K d d * ofNat K 3 := by ac_rfl
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (ofNat_le_ofNat (by omega)) (le_of_lt hK0_pos)
  have h18a : (ofNat K 2 / ofNat K 3) * (ofNat K 3 / (ofNat K 2 * K0 K d d)) ≤ 1 / K0 K d d := by
    have heq : (ofNat K 2 / ofNat K 3) * (ofNat K 3 / (ofNat K 2 * K0 K d d)) = 1 / K0 K d d := by
      rw [div_mul_div _ _ _ _ h3_ne (mul_ne_zero h2_ne hK0_ne),
        div_eq_div_iff (mul_ne_zero h3_ne (mul_ne_zero h2_ne hK0_ne)) hK0_ne, one_mul']; ac_rfl
    rw [heq]; exact le_refl _
  have hp1 : ofNat K 3 / (ofNat K 2 * K0 K d d) ≤ 1 := by
    rw [div_le_iff (mul_pos h2_pos hK0_pos), one_mul']
    unfold K0 K0Nat; rw [← ofNat_mul]
    exact ofNat_le_ofNat (by
      have h1 : 4 ≤ (d - 1) * (d - 1) := Nat.mul_le_mul (by omega : 2 ≤ d - 1) (by omega : 2 ≤ d - 1)
      omega)
  have h18c : (ofNat K 3 - 1) * (ofNat K 3 / (ofNat K 2 * K0 K d d)) +
      vParam K d d * (1 / K0 K d d) ≤ PB K d := by
    have h3m1 : ofNat K 3 - 1 = ofNat K 2 := by
      have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h3, add_sub_cancel]
    rw [h3m1]
    have hfirst : ofNat K 2 * (ofNat K 3 / (ofNat K 2 * K0 K d d)) = ofNat K 3 / K0 K d d := by
      rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero h2_ne hK0_ne) hK0_ne]; ac_rfl
    rw [hfirst, mul_div_assoc, mul_one, ← add_div]
    unfold vParam DNat
    simp only [Nat.min_self]
    have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
    have hddm1_pos : (0 : K) < ofNat K (d * (d - 1)) :=
      ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hnum : ofNat K 3 + (1 - ofNat K 2 / ofNat K d) = ofNat K (4 * d - 2) / ofNat K d := by
      rw [eq_div_iff hd_ne, right_distrib, sub_mul, one_mul', div_mul_cancel hd_ne,
        ← ofNat_mul]
      have h31 : ofNat K (3 * d) + ofNat K d = ofNat K (4 * d) := by
        rw [← ofNat_add]; congr 1; omega
      have h4d : ofNat K (4 * d) = ofNat K (4 * d - 2) + ofNat K 2 := by
        rw [← ofNat_add]; congr 1; omega
      rw [OrderedField.sub_eq_add_neg, ← OrderedField.add_assoc, h31, h4d,
        ← OrderedField.sub_eq_add_neg, add_sub_cancel]
    rw [hnum, div_div _ _ _ hd_ne hK0_ne, div_le_iff (mul_pos hd_pos hK0_pos)]
    unfold PB K0 K0Nat
    rw [div_mul_eq_mul_div, le_div_iff hddm1_pos, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    apply ofNat_le_ofNat
    have hcore : 4 * d - 2 ≤ 2 * (d + 1) * (d - 1) := by
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m => simp [Nat.add_mul, Nat.mul_add]; omega
    have hmul := Nat.mul_le_mul_right (d * (d - 1)) hcore
    have hR : 2 * (d + 1) * (d - 1) * (d * (d - 1)) =
        2 * (d + 1) * (d * ((d - 1) * (d - 1))) := by ac_rfl
    rwa [hR] at hmul
  have h18d : ofNat K 3 * (ofNat K 3 / (ofNat K 2 * K0 K d d)) - 1 / K0 K d d ≤ QEq K d := by
    have hnum : ofNat K 3 * (ofNat K 3 / (ofNat K 2 * K0 K d d)) - 1 / K0 K d d =
        ofNat K 7 / (ofNat K 2 * K0 K d d) := by
      have h1eq : (1 : K) / K0 K d d = ofNat K 2 / (ofNat K 2 * K0 K d d) := by
        rw [div_eq_div_iff hK0_ne (mul_ne_zero h2_ne hK0_ne), one_mul']
      rw [mul_div_assoc, ← ofNat_mul, h1eq, ← sub_div, show (3 * 3 : Nat) = 9 from rfl]
      have h9 : ofNat K 9 = ofNat K 7 + ofNat K 2 := by rw [← ofNat_add]
      rw [h9, add_sub_cancel]
    rw [hnum, div_le_iff (mul_pos h2_pos hK0_pos)]
    unfold QEq K0 K0Nat
    have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
    rw [div_mul_eq_mul_div, le_div_iff hdm1_pos,
      ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    apply ofNat_le_ofNat
    have hcore : 7 ≤ 2 * (d + 1) * (d - 1) := by
      cases d with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ m => simp [Nat.add_mul, Nat.mul_add]; omega
    have hmul := Nat.mul_le_mul_right (d - 1) hcore
    have hR : 2 * (d + 1) * (d - 1) * (d - 1) = (d + 1) * (2 * ((d - 1) * (d - 1))) := by ac_rfl
    rwa [hR] at hmul
  have hsix := allpure_converse_six_bounds hd (ofNat K 3) (ofNat K 2 / ofNat K 3)
    (ofNat K 3 / (ofNat K 2 * K0 K d d)) (1 / K0 K d d)
    (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega))
    (div_pos h2_pos h3_pos) hp1 hxp h18a (le_refl _) h18c h18d
  exact ⟨hp_eq, hsix.1, hsix.2.2.1, hsix.2.2.2.1, hsix.2.2.2.2.1, hsix.2.2.2.2.2⟩

/-- **Theorem 4 Uniform Rank-4 Specialization (`s = 4`, `L_* = 1`)**:
For all `d ≥ 3`, `p = 1 / (d - 1)²` equals `1 / (K₀ L_*)` and satisfies all six
inequalities of eq. (16). -/
theorem allpure_uniform_rank4_value {d : Nat} (hd : 3 ≤ d) :
    let p : K := 1 / K0 K d d
    p = 1 / (K0 K d d * 1) ∧
    p ≤ 1 ∧
    p ≤ PB K d / (ofNat K 4 - 1 + vParam K d d * 1) ∧
    p ≤ (QEq K d + 1 / K0 K d d) / ofNat K 4 ∧
    p ≤ (PB K d + vParam K d d * QEq K d) / ((1 + vParam K d d) * ofNat K 4 - 1) ∧
    p ≤ QEq K d / (ofNat K 4 - 1) := by
  dsimp only
  have hK0_pos : (0 : K) < K0 K d d := K0_pos (by omega) (by omega)
  have hp0 : (0 : K) ≤ 1 / K0 K d d := div_nonneg (le_of_lt zero_lt_one) hK0_pos
  have hp1 : 1 / K0 K d d ≤ 1 := by
    rw [div_le_iff hK0_pos, one_mul', ← ofNat_one]
    unfold K0 K0Nat
    exact ofNat_le_ofNat (by
      have h1 : 4 ≤ (d - 1) * (d - 1) := Nat.mul_le_mul (by omega : 2 ≤ d - 1) (by omega : 2 ≤ d - 1)
      omega)
  have hred := allpure_reduce_x_le_p hd (ofNat K 4) 1 (1 / K0 K d d) (1 / K0 K d d)
    (le_refl _) (le_refl _) hp0 (le_refl _) (le_refl _)
  have hsix := allpure_converse_six_bounds hd (ofNat K 4) 1 (1 / K0 K d d) (1 / K0 K d d)
    (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega))
    zero_lt_one hp1 (le_refl _) hred.1 hred.2.1 hred.2.2.1 hred.2.2.2
  exact ⟨by rw [mul_one], hsix.1, hsix.2.2.1, hsix.2.2.2.1, hsix.2.2.2.2.1, hsix.2.2.2.2.2⟩

end AllPureTargets

end AntisymTwoCopySep
