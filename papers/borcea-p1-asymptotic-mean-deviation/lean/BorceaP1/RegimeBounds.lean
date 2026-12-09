/-
  BorceaP1/RegimeBounds.lean

  Exact algebraic and rational core of Theorems 53 and 54 (Sections 3.3 and 4)
  and Regime IV (`r₁ > n/2`) of "An Explicit Asymptotic Resolution of Borcea's
  p = 1 Mean Deviation Conjecture":
  - Theorem 53 exact projected root sum `∑_{j=2}^n Re(c (z_j - b)) = -n (α - r₁) - r₁`
  - Theorem 53 excess identity and upper bound `α ≤ 1 + r₁ - 2 r₁ / n`
  - Exact rational upper bounds on `c₊(r₁) = 3/2 + r₁ / (3 (1 - r₁))` on `(0, 0.0005]`
    (`≤ 1.5002`) and `(0, 0.04]` (`≤ 1.514`)
  - Theorem 54 exact rational case-split deductions (Cases 1, 2, 3)
  - Regime IV exact bounds (`r₁ ≤ n`, and `r₁ > n/2 ⟹ ∑_{j=2}^n |z_j - b| < n/2`)
-/

import BorceaP1.Theorem52

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx NormConfig

namespace NormConfig

variable {K : Type} [OrderedFieldWithSqrt K] {m : Nat} (C : NormConfig K m)

/-- Exact relation `Re(c b) = α - r₁`, where `c = conj(a - b) / r₁` and `α = Re(c a)`. -/
theorem re_cUnit_mul_b : (C.cUnit * C.b).re = C.alpha - C.r1 := by
  have h1 : C.cUnit * C.b = C.cUnit * ofReal C.a - ofReal C.r1 := by
    rw [← C.cUnit_mul_a_sub_b, mul_subC]
    apply Cx.ext
    · change (C.cUnit * C.b).re = (C.cUnit * ofReal C.a).re - ((C.cUnit * ofReal C.a).re - (C.cUnit * C.b).re)
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    · change (C.cUnit * C.b).im = (C.cUnit * ofReal C.a).im - ((C.cUnit * ofReal C.a).im - (C.cUnit * C.b).im)
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
  rw [h1]
  rfl

/-- Lower bound `r₁ - ρ ≤ α` from `α - r₁ = Re(c b) ≥ -|c b| = -ρ`. -/
theorem r1_sub_rho_le_alpha : C.r1 - C.rho ≤ C.alpha := by
  have h1 : -((C.cUnit * C.b).re) ≤ absC (C.cUnit * C.b) := neg_re_le_absC _
  rw [absC_mul, C.absC_cUnit, one_mul', C.re_cUnit_mul_b] at h1
  change -(C.alpha - C.r1) ≤ C.rho at h1
  have h2 : C.r1 - C.alpha ≤ C.rho := by
    have : -(C.alpha - C.r1) = C.r1 - C.alpha := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [← this]; exact h1
  have h3 := add_le_add_right (C.alpha - C.rho) h2
  have hl : (C.r1 - C.alpha) + (C.alpha - C.rho) = C.r1 - C.rho := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc C.r1 + -C.alpha + (C.alpha + -C.rho)
        = C.r1 + (-C.alpha + C.alpha) + -C.rho := by ac_rfl
      _ = C.r1 + -C.rho := by rw [neg_add_cancel, add_zero]
  have hr : C.rho + (C.alpha - C.rho) = C.alpha := by
    rw [sub_eq_add_neg]
    calc C.rho + (C.alpha + -C.rho) = (C.rho + -C.rho) + C.alpha := by ac_rfl
      _ = C.alpha := by rw [add_neg_cancel', zero_add']
  rw [hl, hr] at h3
  exact h3

/-- **Theorem 53 exact projected root sum**:
    `∑_{j=2}^n Re(c (z_j - b)) = -n (α - r₁) - r₁`. -/
theorem thm53_projected_root_sum :
    fsum m (fun j => (C.cUnit * (C.z j.succ - C.b)).re) =
    -(C.nK * (C.alpha - C.r1)) - C.r1 := by
  have hsum_all : fsumC (m + 1) (fun j => C.z j - C.b) = smul (-C.nK) C.b := by
    rw [fsumC_sub, C.hsum_z, fsumC_const]
    apply Cx.ext
    · change 0 - C.nK * C.b.re = (-C.nK) * C.b.re; rw [zero_sub, neg_mul]
    · change 0 - C.nK * C.b.im = (-C.nK) * C.b.im; rw [zero_sub, neg_mul]
  have hsplit := fsumC_succ_zero m (fun j => C.z j - C.b)
  rw [hsum_all, C.hz0] at hsplit
  have htail : fsumC m (fun j => C.z j.succ - C.b) = smul (-C.nK) C.b - (ofReal C.a - C.b) := by
    have h := congrArg (fun w => w - (ofReal C.a - C.b)) hsplit
    apply Cx.ext
    · have hr := congrArg Cx.re h
      change (fsumC m (fun j => C.z j.succ - C.b)).re =
             (smul (-C.nK) C.b - (ofReal C.a - C.b)).re
      rw [hr]
      change (fsumC m (fun j => C.z j.succ - C.b)).re =
             ((ofReal C.a - C.b).re + (fsumC m (fun j => C.z j.succ - C.b)).re) - (ofReal C.a - C.b).re
      rw [add_comm, add_sub_cancel]
    · have hi := congrArg Cx.im h
      change (fsumC m (fun j => C.z j.succ - C.b)).im =
             (smul (-C.nK) C.b - (ofReal C.a - C.b)).im
      rw [hi]
      change (fsumC m (fun j => C.z j.succ - C.b)).im =
             ((ofReal C.a - C.b).im + (fsumC m (fun j => C.z j.succ - C.b)).im) - (ofReal C.a - C.b).im
      rw [add_comm, add_sub_cancel]
  have hmul : fsumC m (fun j => C.cUnit * (C.z j.succ - C.b)) =
      smul (-C.nK) (C.cUnit * C.b) - ofReal C.r1 := by
    rw [fsumC_mul_left, htail, mul_subC, C.cUnit_mul_a_sub_b]
    congr 1
    apply Cx.ext
    · change C.cUnit.re * (-C.nK * C.b.re) - C.cUnit.im * (-C.nK * C.b.im) =
             -C.nK * (C.cUnit.re * C.b.re - C.cUnit.im * C.b.im)
      rw [mul_sub]; congr 1 <;> ac_rfl
    · change C.cUnit.re * (-C.nK * C.b.im) + C.cUnit.im * (-C.nK * C.b.re) =
             -C.nK * (C.cUnit.re * C.b.im + C.cUnit.im * C.b.re)
      rw [left_distrib]; congr 1 <;> ac_rfl
  have hre : fsum m (fun j => (C.cUnit * (C.z j.succ - C.b)).re) =
      (fsumC m (fun j => C.cUnit * (C.z j.succ - C.b))).re := (fsumC_re m _).symm
  rw [hre, hmul]
  change (-C.nK) * (C.cUnit * C.b).re - C.r1 = -(C.nK * (C.alpha - C.r1)) - C.r1
  rw [C.re_cUnit_mul_b, neg_mul]

/-- Exact excess sum identity in Theorem 53:
    `∑_{j=2}^n (|z_j - b| + Re(c (z_j - b))) = n (1 + r₁ - α) - 2 r₁ ≥ 0`. -/
theorem thm53_excess_sum_nonneg :
    (0 : K) ≤ C.nK * (1 + C.r1 - C.alpha) - (1 + 1) * C.r1 := by
  have hpt : ∀ j : Fin m, (0 : K) ≤ absC (C.z j.succ - C.b) + (C.cUnit * (C.z j.succ - C.b)).re := by
    intro j
    have h1 : -((C.cUnit * (C.z j.succ - C.b)).re) ≤ absC (C.cUnit * (C.z j.succ - C.b)) :=
      neg_re_le_absC _
    rw [absC_mul, C.absC_cUnit, one_mul'] at h1
    have h2 := add_le_add_right ((C.cUnit * (C.z j.succ - C.b)).re) h1
    rw [neg_add_cancel] at h2
    exact h2
  have hsum := fsum_nonneg hpt
  rw [fsum_add, C.lemma21e_sum_b_sub_z, C.thm53_projected_root_sum] at hsum
  have hid : (C.nK - C.r1) + (-(C.nK * (C.alpha - C.r1)) - C.r1) =
      C.nK * (1 + C.r1 - C.alpha) - (1 + 1) * C.r1 := by
    rw [mul_sub, mul_sub, left_distrib, mul_one, right_distrib, one_mul',
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_neg]
    ac_rfl
  rw [hid] at hsum
  exact hsum

/-- Regime IV basic bound: `r₁ ≤ n` always holds for any `NormConfig`. -/
theorem regime4_r1_le_n : C.r1 ≤ C.nK := by
  have hnn : (0 : K) ≤ fsum m (fun j => absC (C.z j.succ - C.b)) :=
    fsum_nonneg (fun _ => absC_nonneg _)
  rw [C.lemma21e_sum_b_sub_z, sub_nonneg] at hnn
  exact hnn

/-- Regime IV residual sum: if `r₁ > n / 2`, then `∑_{j=2}^n |z_j - b| < n / 2`. -/
theorem regime4_residual_sum_lt_half (hr1 : C.nK / (1 + 1) < C.r1) :
    fsum m (fun j => absC (C.z j.succ - C.b)) < C.nK / (1 + 1) := by
  rw [C.lemma21e_sum_b_sub_z]
  have h2pos : (0 : K) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have hhalf : C.nK - C.nK / (1 + 1) = C.nK / (1 + 1) := by
    rw [eq_comm, div_eq_iff (ne_of_gt h2pos), sub_mul, div_mul_cancel (ne_of_gt h2pos),
        mul_comm, right_distrib, one_mul', add_sub_cancel]
  rw [← hhalf, sub_eq_add_neg, sub_eq_add_neg]
  have hneg : -C.r1 < -(C.nK / (1 + 1)) := by
    rw [← sub_pos]
    have : -(C.nK / (1 + 1)) - (-C.r1) = C.r1 - C.nK / (1 + 1) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
    rw [this, sub_pos]; exact hr1
  exact add_lt_add_left C.nK hneg

end NormConfig

/-! ## Exact Rational Bounds for `c₊(r₁)` and Theorem 54 Case Splits -/

section RationalRegimeCore

variable {K : Type} [OrderedField K]

/-- Theorem 53 coefficient `c₊(r₁) = 3/2 + r₁ / (3 (1 - r₁))`. -/
def cPlus (r : K) : K := ofNat K 3 / ofNat K 2 + r / (ofNat K 3 * (1 - r))

/-- Exact rational bound in Regime I (`0 < r₁ ≤ 0.0005`): `c₊(r₁) ≤ 1.5002`. -/
theorem cPlus_le_tiny {r : K} (_hr_pos : (0 : K) < r) (hr_le : r ≤ ofNat K 5 / ofNat K 10000) :
    cPlus r ≤ ofNat K 15002 / ofNat K 10000 := by
  have h2 : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h1mr_pos : (0 : K) < 1 - r := sub_pos.mpr hr_lt1
  have h1mr_ge : ofNat K 9995 / ofNat K 10000 ≤ 1 - r := by
    have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
    have hsub : ofNat K 10000 / ofNat K 10000 - ofNat K 5 / ofNat K 10000 =
        ofNat K 9995 / ofNat K 10000 := by
      rw [← sub_div, ← ofNat_sub (by omega)]
    rw [← hsub, ← h1eq, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hr_le)
  have hterm : r / (ofNat K 3 * (1 - r)) ≤ ofNat K 2 / ofNat K 10000 := by
    rw [div_le_iff (mul_pos h3 h1mr_pos)]
    -- Need r ≤ (2/10000) * 3 * (1 - r) = (6/10000) * (1 - r)
    -- Since r ≤ 5/10000 and 1 - r ≥ 9995/10000, RHS ≥ 59970 / 10^8 > 50000 / 10^8 = 5/10000
    have h1 : (ofNat K 2 / ofNat K 10000) * (ofNat K 3 * (ofNat K 9995 / ofNat K 10000)) ≤
        (ofNat K 2 / ofNat K 10000) * (ofNat K 3 * (1 - r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mr_ge (le_of_lt h3))
        (div_nonneg (ofNat_nonneg 2) h10k)
    have h2' : ofNat K 5 / ofNat K 10000 ≤
        (ofNat K 2 / ofNat K 10000) * (ofNat K 3 * (ofNat K 9995 / ofNat K 10000)) := by
      have hden_pos : (0 : K) < ofNat K 10000 * ofNat K 10000 := mul_pos h10k h10k
      have hlhs_eq : (ofNat K 2 / ofNat K 10000) * (ofNat K 3 * (ofNat K 9995 / ofNat K 10000)) =
          ofNat K (2 * 3 * 9995) / (ofNat K 10000 * ofNat K 10000) := by
        rw [ofNat_mul, ofNat_mul, mul_div_assoc, div_mul_div _ _ _ _ (ne_of_gt h10k) (ne_of_gt h10k)]
        congr 1; ac_rfl
      rw [hlhs_eq, le_div_iff hden_pos, ← mul_assoc, div_mul_cancel (ne_of_gt h10k), ← ofNat_mul]
      exact ofNat_le_ofNat (by omega)
    exact le_trans hr_le (le_trans h2' h1)
  unfold cPlus
  have h32 : ofNat K 3 / ofNat K 2 = ofNat K 15000 / ofNat K 10000 := by
    rw [div_eq_div_iff (ne_of_gt h2) (ne_of_gt h10k), ← ofNat_mul, ← ofNat_mul]
  have hsum_eq : ofNat K 15000 / ofNat K 10000 + ofNat K 2 / ofNat K 10000 =
      ofNat K 15002 / ofNat K 10000 := by
    rw [← add_div, ← ofNat_add]
  rw [h32, ← hsum_eq]
  exact add_le_add_left _ hterm

/-- Exact rational bound on `(0, 0.04]`: `c₊(r₁) ≤ 1.514`. -/
theorem cPlus_le_small {r : K} (_hr_pos : (0 : K) < r) (hr_le : r ≤ ofNat K 4 / ofNat K 100) :
    cPlus r ≤ ofNat K 1514 / ofNat K 1000 := by
  have h2 : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h3 : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le (by
    rw [div_lt_iff h100, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h1mr_pos : (0 : K) < 1 - r := sub_pos.mpr hr_lt1
  have h1mr_ge : ofNat K 96 / ofNat K 100 ≤ 1 - r := by
    have h1eq : (1 : K) = ofNat K 100 / ofNat K 100 := (div_self (ne_of_gt h100)).symm
    have hsub : ofNat K 100 / ofNat K 100 - ofNat K 4 / ofNat K 100 =
        ofNat K 96 / ofNat K 100 := by
      rw [← sub_div, ← ofNat_sub (by omega)]
    rw [← hsub, ← h1eq, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hr_le)
  have hterm : r / (ofNat K 3 * (1 - r)) ≤ ofNat K 14 / ofNat K 1000 := by
    rw [div_le_iff (mul_pos h3 h1mr_pos)]
    -- Need 4/100 ≤ (14/1000) * 3 * (96/100) = 4032 / 100000 > 4000 / 100000
    have h1 : (ofNat K 14 / ofNat K 1000) * (ofNat K 3 * (ofNat K 96 / ofNat K 100)) ≤
        (ofNat K 14 / ofNat K 1000) * (ofNat K 3 * (1 - r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mr_ge (le_of_lt h3))
        (div_nonneg (ofNat_nonneg 14) h1000)
    have h2' : ofNat K 4 / ofNat K 100 ≤
        (ofNat K 14 / ofNat K 1000) * (ofNat K 3 * (ofNat K 96 / ofNat K 100)) := by
      have hden_pos : (0 : K) < ofNat K 1000 * ofNat K 100 := mul_pos h1000 h100
      have hlhs_eq : (ofNat K 14 / ofNat K 1000) * (ofNat K 3 * (ofNat K 96 / ofNat K 100)) =
          ofNat K (14 * 3 * 96) / (ofNat K 1000 * ofNat K 100) := by
        rw [ofNat_mul, ofNat_mul, mul_div_assoc, div_mul_div _ _ _ _ (ne_of_gt h1000) (ne_of_gt h100)]
        congr 1; ac_rfl
      rw [hlhs_eq, le_div_iff hden_pos, mul_comm (ofNat K 1000),
          ← mul_assoc, div_mul_cancel (ne_of_gt h100), ← ofNat_mul]
      exact ofNat_le_ofNat (by omega)
    exact le_trans hr_le (le_trans h2' h1)
  unfold cPlus
  have h32 : ofNat K 3 / ofNat K 2 = ofNat K 1500 / ofNat K 1000 := by
    rw [div_eq_div_iff (ne_of_gt h2) (ne_of_gt h1000), ← ofNat_mul, ← ofNat_mul]
  have hsum_eq : ofNat K 1500 / ofNat K 1000 + ofNat K 14 / ofNat K 1000 =
      ofNat K 1514 / ofNat K 1000 := by
    rw [← add_div, ← ofNat_add]
  rw [h32, ← hsum_eq]
  exact add_le_add_left _ hterm

/-! ### Theorem 54 Exact Case-Split Deductions (Section 4) -/

/-- Theorem 54 Case 3 (`R < 80`):
    if `m r₁ α ≥ 4794` and `m r₁² < 6400`, then `α / r₁ > 4794 / 6400`. -/
theorem thm54_case3_alpha_over_r1 {mK r1 alpha : K}
    (hm : (0 : K) < mK) (hr1 : (0 : K) < r1)
    (hprod : ofNat K 4794 ≤ mK * (r1 * alpha))
    (hR2 : mK * (r1 * r1) < ofNat K 6400) :
    ofNat K 4794 / ofNat K 6400 < alpha / r1 := by
  have h6400 : (0 : K) < ofNat K 6400 := ofNat_pos (by omega)
  have hmr1 : (0 : K) < mK * r1 := mul_pos hm hr1
  have h1 : ofNat K 4794 * (mK * (r1 * r1)) < (mK * (r1 * alpha)) * ofNat K 6400 := by
    have h4794 : (0 : K) < ofNat K 4794 := ofNat_pos (by omega)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hR2 h4794)
      (mul_le_mul_of_nonneg_right hprod (le_of_lt h6400))
  rw [div_lt_iff h6400, div_mul_eq_mul_div, lt_div_iff hr1]
  -- Cancel mK * r1 > 0 from h1
  have h1' : (mK * r1) * (ofNat K 4794 * r1) < (mK * r1) * (alpha * ofNat K 6400) := by
    have hl : (mK * r1) * (ofNat K 4794 * r1) = ofNat K 4794 * (mK * (r1 * r1)) := by ac_rfl
    have hr : (mK * r1) * (alpha * ofNat K 6400) = (mK * (r1 * alpha)) * ofNat K 6400 := by ac_rfl
    rw [hl, hr]; exact h1
  exact Classical.byContradiction fun hle => by
    have hge : alpha * ofNat K 6400 ≤ ofNat K 4794 * r1 := by
      match le_total (alpha * ofNat K 6400) (ofNat K 4794 * r1) with
      | Or.inl h => exact h
      | Or.inr h =>
          exact False.elim (hle (lt_of_not_le (fun h' =>
            let heq := le_antisymm h' h
            not_le_of_lt h1' (by rw [heq]; exact le_refl _))))
    exact not_le_of_lt h1' (mul_le_mul_of_nonneg_left hge (le_of_lt hmr1))

/-- Theorem 54 Case 3 lower bound on `Z₁`:
    if `n r₁ α ≥ 4794`, then `(84 / 100) · (n r₁ α) ≥ 4022`. -/
theorem thm54_case3_Z1_lower {nr1a : K} (h : ofNat K 4794 ≤ nr1a) :
    ofNat K 4022 ≤ (ofNat K 84 / ofNat K 100) * nr1a := by
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have hnum : ofNat K 4022 ≤ (ofNat K 84 / ofNat K 100) * ofNat K 4794 := by
    rw [div_mul_eq_mul_div, le_div_iff h100, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  exact le_trans hnum (mul_le_mul_of_nonneg_left h (div_nonneg (ofNat_nonneg 84) h100))

/-- Theorem 54 Case 1a (`R = r₁ √m ≥ 80`, `ρ √m ≤ 35`):
    exact rational deduction `ρ ≤ (7/16) r₁`, hence `α ≥ (9/16) r₁`. -/
theorem thm54_case1a_alpha_ge {r1 rho alpha sqrtM : K}
    (hsqM : (0 : K) < sqrtM)
    (hR : ofNat K 80 ≤ r1 * sqrtM)
    (hrho : rho * sqrtM ≤ ofNat K 35)
    (halpha : r1 - rho ≤ alpha) :
    (ofNat K 9 / ofNat K 16) * r1 ≤ alpha := by
  have h16 : (0 : K) < ofNat K 16 := ofNat_pos (by omega)
  have hrho_le : rho ≤ (ofNat K 7 / ofNat K 16) * r1 := by
    have hmul : (ofNat K 16 * rho) * sqrtM ≤ (ofNat K 7 * r1) * sqrtM := by
      have h1 : (ofNat K 16 * rho) * sqrtM = ofNat K 16 * (rho * sqrtM) := by ac_rfl
      have h2 : (ofNat K 7 * r1) * sqrtM = ofNat K 7 * (r1 * sqrtM) := by ac_rfl
      rw [h1, h2]
      have hl := mul_le_mul_of_nonneg_left hrho (ofNat_nonneg 16)
      have hr := mul_le_mul_of_nonneg_left hR (ofNat_nonneg 7)
      have hmid : ofNat K 16 * ofNat K 35 = ofNat K 7 * ofNat K 80 := by
        rw [← ofNat_mul, ← ofNat_mul]
      exact le_trans hl (by rw [hmid]; exact hr)
    have h16rho : ofNat K 16 * rho ≤ ofNat K 7 * r1 := by
      have hdiv := div_le_div_of_nonneg_right hmul hsqM
      rw [mul_div_cancel (ne_of_gt hsqM), mul_div_cancel (ne_of_gt hsqM)] at hdiv
      exact hdiv
    rw [div_mul_eq_mul_div, le_div_iff h16, mul_comm]
    exact h16rho
  have hstep : (ofNat K 9 / ofNat K 16) * r1 ≤ r1 - rho := by
    have h1 : r1 - (ofNat K 7 / ofNat K 16) * r1 = (ofNat K 9 / ofNat K 16) * r1 := by
      have h16eq : (1 : K) = ofNat K 16 / ofNat K 16 := (div_self (ne_of_gt h16)).symm
      calc r1 - (ofNat K 7 / ofNat K 16) * r1
          = (1 - ofNat K 7 / ofNat K 16) * r1 := by rw [sub_mul, one_mul']
        _ = (ofNat K 16 / ofNat K 16 - ofNat K 7 / ofNat K 16) * r1 := by rw [← h16eq]
        _ = (ofNat K 9 / ofNat K 16) * r1 := by rw [← sub_div, ← ofNat_sub (by omega)]
    rw [← h1, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left r1 (neg_le_neg hrho_le)
  exact le_trans hstep halpha

/-- Theorem 54 Case 2 (`α ≤ 0.12 r₁`):
    from `r₁ - ρ ≤ α`, we get `ρ ≥ 0.88 r₁`. -/
theorem thm54_case2_rho_ge {r1 rho alpha : K}
    (halpha_le : alpha ≤ (ofNat K 12 / ofNat K 100) * r1)
    (halpha_ge : r1 - rho ≤ alpha) :
    (ofNat K 88 / ofNat K 100) * r1 ≤ rho := by
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h1 : r1 - rho ≤ (ofNat K 12 / ofNat K 100) * r1 := le_trans halpha_ge halpha_le
  have h2 := add_le_add_right (rho - (ofNat K 12 / ofNat K 100) * r1) h1
  have hl : (r1 - rho) + (rho - (ofNat K 12 / ofNat K 100) * r1) =
      (ofNat K 88 / ofNat K 100) * r1 := by
    have h100eq : (1 : K) = ofNat K 100 / ofNat K 100 := (div_self (ne_of_gt h100)).symm
    have hs : (r1 - rho) + (rho - (ofNat K 12 / ofNat K 100) * r1) =
        r1 - (ofNat K 12 / ofNat K 100) * r1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      calc r1 + -rho + (rho + -((ofNat K 12 / ofNat K 100) * r1))
          = r1 + (-rho + rho) + -((ofNat K 12 / ofNat K 100) * r1) := by ac_rfl
        _ = r1 + -((ofNat K 12 / ofNat K 100) * r1) := by rw [neg_add_cancel, add_zero]
    rw [hs]
    calc r1 - (ofNat K 12 / ofNat K 100) * r1
        = (1 - ofNat K 12 / ofNat K 100) * r1 := by rw [sub_mul, one_mul']
      _ = (ofNat K 100 / ofNat K 100 - ofNat K 12 / ofNat K 100) * r1 := by rw [← h100eq]
      _ = (ofNat K 88 / ofNat K 100) * r1 := by rw [← sub_div, ← ofNat_sub (by omega)]
  have hr : (ofNat K 12 / ofNat K 100) * r1 + (rho - (ofNat K 12 / ofNat K 100) * r1) = rho := by
    rw [sub_eq_add_neg]
    calc (ofNat K 12 / ofNat K 100) * r1 + (rho + -((ofNat K 12 / ofNat K 100) * r1))
        = ((ofNat K 12 / ofNat K 100) * r1 + -((ofNat K 12 / ofNat K 100) * r1)) + rho := by ac_rfl
      _ = rho := by rw [add_neg_cancel', zero_add']
  rw [hl, hr] at h2
  exact h2

/-- Exhaustive 3-way partition of Case 2 modulus `z ≥ 0` into `[0, 0.1)`, `[0.1, 2]`, `(2, ∞)`. -/
theorem thm54_case2_z_partition (z : K) :
    z < ofNat K 1 / ofNat K 10 ∨
    (ofNat K 1 / ofNat K 10 ≤ z ∧ z ≤ ofNat K 2) ∨
    ofNat K 2 < z := by
  by_cases h1 : z < ofNat K 1 / ofNat K 10
  · exact Or.inl h1
  · have h1' : ofNat K 1 / ofNat K 10 ≤ z := by
      match le_total (ofNat K 1 / ofNat K 10) z with
      | Or.inl h => exact h
      | Or.inr h =>
          by_cases heq : z = ofNat K 1 / ofNat K 10
          · rw [heq]; exact le_refl _
          · exact False.elim (h1 ((lt_iff_le_not_le z (ofNat K 1 / ofNat K 10)).mpr ⟨h, fun h' => heq (le_antisymm h h')⟩))
    by_cases h2 : z ≤ ofNat K 2
    · exact Or.inr (Or.inl ⟨h1', h2⟩)
    · exact Or.inr (Or.inr (lt_of_not_le h2))

/-- Exhaustive 3-case partition of Theorem 54 in Regime I (`R < 80`, or `R ≥ 80 ∧ Z₁ ≥ 0.10 R²`,
    or `R ≥ 80 ∧ Z₁ < 0.10 R²`). -/
theorem thm54_three_case_partition (R Z1 : K) :
    R < ofNat K 80 ∨
    (ofNat K 80 ≤ R ∧ (ofNat K 1 / ofNat K 10) * (R * R) ≤ Z1) ∨
    (ofNat K 80 ≤ R ∧ Z1 < (ofNat K 1 / ofNat K 10) * (R * R)) := by
  by_cases hR : R < ofNat K 80
  · exact Or.inl hR
  · have hR_ge : ofNat K 80 ≤ R := by
      match le_total (ofNat K 80) R with
      | Or.inl h => exact h
      | Or.inr h =>
          by_cases heq : R = ofNat K 80
          · rw [heq]; exact le_refl _
          · exact False.elim (hR ((lt_iff_le_not_le R (ofNat K 80)).mpr ⟨h, fun h' => heq (le_antisymm h h')⟩))
    by_cases hZ : (ofNat K 1 / ofNat K 10) * (R * R) ≤ Z1
    · exact Or.inr (Or.inl ⟨hR_ge, hZ⟩)
    · exact Or.inr (Or.inr ⟨hR_ge, lt_of_not_le hZ⟩)

end RationalRegimeCore

end BorceaP1
