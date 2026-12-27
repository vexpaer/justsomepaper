/-
  BorceaP1/LinearLowerBounds.lean

  Exact unconditional linear and quadratic lower bounds on `NormConfig K m`
  covering the key structural theorems of `paper.tex` and `verify/`:
  - `epsB = 1 + Re(c b) = 1 + α - r₁ ∈ [0, 2]` and `|1 - epsB| ≤ ρ`
  - **Theorem 41** (`thm41_re_cmu_lower`): for all `r₁ > 0`,
      `Re(c μ) ≥ r₁ (r₁ s - 1 + epsB / 2)`
  - **Direct Second-Moment Bound (`re2_dir`)**: for all `r₁ > 0`,
      `(1/m) ∑ Y_k² ≤ 2 (1 + r₁) r₁² epsB` and
      `Re(c² μ₂) ≥ r₁² (s - 4 (1 + r₁) epsB)`
  - **Theorem 16c-Corollary** (`thm16c_cor_re_cmu_lower`): for all `r₁ ≥ 1`,
      `Re(c μ) ≥ ((r₁ - 1) / (2 r₁)) epsB`
  - **Theorem 27** (Regime III, `r₁ ≥ 40`) algebraic core:
      `s ≤ 42 / 1600`, `Re(c μ) ≥ (39/80) epsB`, `c_G = 1 - 16/(3 r₁) ≥ 13/15`
  - **Theorem 49** (Local stability around `z^n - 1`) error-budget core:
      `12 v / m ≤ v / 4` for all `m ≥ 49` and `v ≥ 0`
-/

import BorceaP1.Theorem52

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx NormConfig

section LinearHelpers

variable {K : Type} [OrderedField K]

theorem div_le_div_iff_pos {a b c d : K} (hb : (0 : K) < b) (hd : (0 : K) < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff hb, div_mul_eq_mul_div, le_div_iff hd]

theorem le_of_sq_le_sq_nonneg {a b : K} (hsq : a * a ≤ b * b) (hb : (0 : K) ≤ b) : a ≤ b := by
  by_cases ha : (0 : K) ≤ a
  · exact Classical.byContradiction fun h => by
      have hlt : b < a := lt_of_not_le h
      have h1 : b * b < a * a := by
        have hba : (0 : K) < a := lt_of_le_of_lt hb hlt
        calc b * b ≤ b * a := mul_le_mul_of_nonneg_left (le_of_lt hlt) hb
          _ < a * a := mul_lt_mul_of_pos_right hlt hba
      exact not_le_of_lt h1 hsq
  · exact le_trans (le_of_lt (lt_of_not_le ha)) hb

theorem ofNat_one_eq : ofNat K 1 = (1 : K) := by
  simp [ofNat, zero_add']

end LinearHelpers

namespace NormConfig

variable {K : Type} [OrderedFieldWithSqrt K] {m : Nat} (C : NormConfig K m)

/-! ## Basic Properties of `epsB = 1 + Re(c b) = 1 + α - r₁` -/

/-- Excess projection `ε_b = 1 + Re(c b) = 1 + α - r₁`. -/
def epsB : K := 1 + C.alpha - C.r1

theorem epsB_eq_one_add_re_cb : C.epsB = 1 + (C.cUnit * C.b).re := by
  unfold epsB
  have hre : (C.cUnit * C.b).re = C.alpha - C.r1 := by
    have h1 : C.cUnit * C.b = C.cUnit * ofReal C.a - ofReal C.r1 := by
      rw [← C.cUnit_mul_a_sub_b, mul_subC]
      apply Cx.ext
      · change (C.cUnit * C.b).re =
               (C.cUnit * ofReal C.a).re - ((C.cUnit * ofReal C.a).re - (C.cUnit * C.b).re)
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
      · change (C.cUnit * C.b).im =
               (C.cUnit * ofReal C.a).im - ((C.cUnit * ofReal C.a).im - (C.cUnit * C.b).im)
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    rw [h1]; rfl
  rw [hre, sub_eq_add_neg, sub_eq_add_neg, add_assoc]

theorem epsB_nonneg : (0 : K) ≤ C.epsB := by
  rw [C.epsB_eq_one_add_re_cb]
  have h1 : -((C.cUnit * C.b).re) ≤ C.rho := by
    have h := neg_re_le_absC (C.cUnit * C.b)
    rw [absC_mul, C.absC_cUnit, one_mul'] at h
    exact h
  have h2 : -((C.cUnit * C.b).re) ≤ 1 := le_trans h1 C.lemma21a_rho_le_one
  have h3 := add_le_add_right (C.cUnit * C.b).re h2
  rw [neg_add_cancel] at h3
  exact h3

theorem epsB_le_two : C.epsB ≤ ofNat K 2 := by
  rw [C.epsB_eq_one_add_re_cb]
  have h1 : (C.cUnit * C.b).re ≤ C.rho := by
    have h := re_le_absC (C.cUnit * C.b)
    rw [absC_mul, C.absC_cUnit, one_mul'] at h
    exact h
  have h2 : (C.cUnit * C.b).re ≤ 1 := le_trans h1 C.lemma21a_rho_le_one
  have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  rw [h2eq]
  exact add_le_add_left 1 h2

theorem one_sub_epsB_bounds : -C.rho ≤ 1 - C.epsB ∧ 1 - C.epsB ≤ C.rho := by
  have h1 : 1 - C.epsB = -((C.cUnit * C.b).re) := by
    rw [C.epsB_eq_one_add_re_cb, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel', zero_add']
  rw [h1]
  constructor
  · have h := re_le_absC (C.cUnit * C.b)
    rw [absC_mul, C.absC_cUnit, one_mul'] at h
    exact neg_le_neg h
  · have h := neg_re_le_absC (C.cUnit * C.b)
    rw [absC_mul, C.absC_cUnit, one_mul'] at h
    exact h

/-! ## Rotated Coordinate Identities Linking `w_k = cDiff * q_k` and `u_k` -/

/-- Exact relation `w_k * (-u_k) = r₁`. -/
theorem wk_mul_neg_u (k : Fin m) : C.wk k * (-C.u k) = ofReal C.r1 := by
  unfold wk u
  have hneg : -(C.cUnit * (C.zeta k - ofReal C.a)) = C.cUnit * (ofReal C.a - C.zeta k) := by
    have hsub : -(C.zeta k - ofReal C.a) = ofReal C.a - C.zeta k := by
      apply Cx.ext
      · change -((C.zeta k).re - C.a) = C.a - (C.zeta k).re
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      · change -((C.zeta k).im - 0) = 0 - (C.zeta k).im
        rw [sub_zero, zero_sub]
    rw [← hsub]
    apply Cx.ext
    · change -(C.cUnit.re * (C.zeta k - ofReal C.a).re - C.cUnit.im * (C.zeta k - ofReal C.a).im) =
             C.cUnit.re * -(C.zeta k - ofReal C.a).re - C.cUnit.im * -(C.zeta k - ofReal C.a).im
      rw [mul_neg, mul_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    · change -(C.cUnit.re * (C.zeta k - ofReal C.a).im + C.cUnit.im * (C.zeta k - ofReal C.a).re) =
             C.cUnit.re * -(C.zeta k - ofReal C.a).im + C.cUnit.im * -(C.zeta k - ofReal C.a).re
      rw [mul_neg, mul_neg, neg_add]
  rw [hneg]
  have hassoc : (C.cDiff * C.q k) * (C.cUnit * (ofReal C.a - C.zeta k)) =
      (C.cUnit * C.cDiff) * ((ofReal C.a - C.zeta k) * C.q k) := by
    calc (C.cDiff * C.q k) * (C.cUnit * (ofReal C.a - C.zeta k))
        = (C.cDiff * C.cUnit) * (C.q k * (ofReal C.a - C.zeta k)) := by
          rw [mul_assocC, ← mul_assocC (C.q k), mul_commC (C.q k) C.cUnit, mul_assocC, ← mul_assocC]
      _ = (C.cUnit * C.cDiff) * ((ofReal C.a - C.zeta k) * C.q k) := by
          rw [mul_commC C.cDiff C.cUnit, mul_commC (C.q k)]
  rw [hassoc]
  unfold cDiff q
  rw [C.cUnit_mul_a_sub_b, mul_inv_cancelC (C.a_sub_zeta_ne_zero k), mul_oneC]

theorem u_ne_zero (k : Fin m) : C.u k ≠ 0 := by
  intro h
  have h1 := C.absC_u_gt_one k
  rw [h, absC_zero] at h1
  exact not_le_of_lt h1 zero_le_one

theorem normSq_u_pos (k : Fin m) : (0 : K) < normSq (C.u k) :=
  normSq_pos (C.u_ne_zero k)

theorem normSq_u_gt_one (k : Fin m) : (1 : K) < normSq (C.u k) := by
  rw [← absC_sq]
  have h1 := C.absC_u_gt_one k
  have h0 : (0 : K) < absC (C.u k) := lt_trans zero_lt_one h1
  calc (1 : K) = 1 * 1 := (mul_one 1).symm
    _ < absC (C.u k) * 1 := mul_lt_mul_of_pos_right h1 zero_lt_one
    _ < absC (C.u k) * absC (C.u k) := mul_lt_mul_of_pos_left h1 h0

theorem wk_eq_r1_mul_inv_neg_u (k : Fin m) : C.wk k = ofReal C.r1 * Cx.inv (-C.u k) := by
  have hnu : -C.u k ≠ 0 := by
    intro h
    have h0 : C.u k = 0 := by
      have := congrArg (fun w : Cx K => -w) h
      apply Cx.ext
      · have hr := congrArg Cx.re this
        change (C.u k).re = 0
        have : -(-(C.u k).re) = (C.u k).re := neg_neg _
        rw [← this]; exact hr.trans neg_zero
      · have hi := congrArg Cx.im this
        change (C.u k).im = 0
        have : -(-(C.u k).im) = (C.u k).im := neg_neg _
        rw [← this]; exact hi.trans neg_zero
    exact C.u_ne_zero k h0
  calc C.wk k = C.wk k * 1 := (mul_oneC _).symm
    _ = C.wk k * ((-C.u k) * Cx.inv (-C.u k)) := by rw [mul_inv_cancelC hnu]
    _ = (C.wk k * (-C.u k)) * Cx.inv (-C.u k) := (mul_assocC _ _ _).symm
    _ = ofReal C.r1 * Cx.inv (-C.u k) := by rw [C.wk_mul_neg_u k]

theorem normSq_neg_u (k : Fin m) : normSq (-C.u k) = normSq (C.u k) := by
  unfold normSq
  change (-(C.u k).re) * (-(C.u k).re) + (-(C.u k).im) * (-(C.u k).im) =
         (C.u k).re * (C.u k).re + (C.u k).im * (C.u k).im
  rw [neg_mul_neg, neg_mul_neg]

theorem Xk_eq (k : Fin m) : C.Xk k = C.r1 * (-C.xk k) / normSq (C.u k) := by
  unfold Xk xk
  rw [C.wk_eq_r1_mul_inv_neg_u k]
  change C.r1 * (-(C.u k).re / normSq (-C.u k)) - 0 * (-(-(C.u k).im) / normSq (-C.u k)) =
         C.r1 * -(C.u k).re / normSq (C.u k)
  rw [zero_mul, sub_zero, C.normSq_neg_u k, mul_div_assoc]

theorem Yk_eq (k : Fin m) : C.Yk k = C.r1 * C.yk k / normSq (C.u k) := by
  unfold Yk yk
  rw [C.wk_eq_r1_mul_inv_neg_u k]
  change C.r1 * (-(-(C.u k).im) / normSq (-C.u k)) + 0 * (-(C.u k).re / normSq (-C.u k)) =
         C.r1 * (C.u k).im / normSq (C.u k)
  rw [zero_mul, add_zero, neg_neg, C.normSq_neg_u k, mul_div_assoc]

theorem normSq_q_eq_inv_normSq_u (k : Fin m) : normSq (C.q k) = 1 / normSq (C.u k) := by
  have h1 : normSq (C.u k) = normSq (ofReal C.a - C.zeta k) := by
    rw [← absC_sq, ← absC_sq, C.absC_u k]
  unfold q
  rw [normSq_inv (C.a_sub_zeta_ne_zero k), h1]

/-- Sum identity for `1 - r₁ - x_k`: its average over `k` equals `ε_b = 1 + α - r₁`. -/
theorem fsum_epsB_term : fsum m (fun k => 1 - C.r1 + (-C.xk k)) = C.mK * C.epsB := by
  have hneg : fsum m (fun k => -C.xk k) = C.mK * C.alpha := by
    have h0 : fsum m (fun k => (0 : K) - C.xk k) = fsum m (fun _ => (0 : K)) - fsum m C.xk :=
      fsum_sub m _ _
    have hcongr : fsum m (fun k => -C.xk k) = fsum m (fun k => (0 : K) - C.xk k) :=
      fsum_congr (fun k => (zero_sub _).symm)
    rw [hcongr, h0, fsum_zero, C.fsum_xk, zero_sub, neg_neg]
  rw [fsum_add, fsum_const, hneg]
  unfold epsB mK
  rw [mul_sub, mul_one, mul_sub, left_distrib, mul_one]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  ac_rfl

/-- `d_k = |ζ_k - b|` satisfies `d_k² = (x_k' - r₁)² + y_k²` where `x_k' = -x_k`. -/
theorem dk_sq_eq (k : Fin m) :
    absC (C.zeta k - C.b) * absC (C.zeta k - C.b) =
    (-C.xk k - C.r1) * (-C.xk k - C.r1) + C.yk k * C.yk k := by
  rw [← C.absC_u_add_r1 k, absC_sq]
  unfold normSq xk yk
  have hre : (C.u k + ofReal C.r1).re = (C.u k).re + C.r1 := rfl
  have him : (C.u k + ofReal C.r1).im = (C.u k).im := by
    change (C.u k).im + 0 = (C.u k).im; exact add_zero _
  rw [hre, him]
  have hsq : ((C.u k).re + C.r1) * ((C.u k).re + C.r1) =
      (-(C.u k).re - C.r1) * (-(C.u k).re - C.r1) := by
    have hn : -((C.u k).re + C.r1) = -(C.u k).re - C.r1 := by
      rw [neg_add, sub_eq_add_neg]
    rw [← hn, neg_mul_neg]
  rw [hsq]

/-- Exact law-of-cosines identity `d_k² = R_k² + r₁² - 2 r₁ x_k'`. -/
theorem dk_sq_law_of_cosines (k : Fin m) :
    absC (C.zeta k - C.b) * absC (C.zeta k - C.b) =
    normSq (C.u k) + C.r1 * C.r1 - ofNat K 2 * C.r1 * (-C.xk k) := by
  rw [C.dk_sq_eq k]
  unfold normSq xk yk
  have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  rw [h2eq]
  have hx2 : (C.u k).re * (C.u k).re = (-(C.u k).re) * (-(C.u k).re) := by
    rw [neg_mul_neg]
  rw [hx2, sub_mul, mul_sub, mul_sub, right_distrib, one_mul', right_distrib,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add, neg_add, neg_neg, mul_comm C.r1 (-(C.u k).re)]
  ac_rfl

/-- Lower bound `|x_k' - r₁| ≤ d_k`. -/
theorem abs_xk'_sub_r1_le_dk (k : Fin m) :
    (-C.xk k - C.r1) ≤ absC (C.zeta k - C.b) ∧
    (C.r1 - (-C.xk k)) ≤ absC (C.zeta k - C.b) := by
  have hsq : (-C.xk k - C.r1) * (-C.xk k - C.r1) ≤
      absC (C.zeta k - C.b) * absC (C.zeta k - C.b) := by
    rw [C.dk_sq_eq k]
    have hy := sq_nonneg (C.yk k)
    have := add_le_add_left ((-C.xk k - C.r1) * (-C.xk k - C.r1)) hy
    rw [add_zero] at this
    exact this
  have hd_nn : (0 : K) ≤ absC (C.zeta k - C.b) := absC_nonneg _
  constructor
  · exact le_of_sq_le_sq_nonneg hsq hd_nn
  · have hsq2 : (C.r1 - (-C.xk k)) * (C.r1 - (-C.xk k)) ≤
        absC (C.zeta k - C.b) * absC (C.zeta k - C.b) := by
      have hn : -(C.r1 - (-C.xk k)) = -C.xk k - C.r1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [← neg_mul_neg, hn]
      exact hsq
    exact le_of_sq_le_sq_nonneg hsq2 hd_nn

/-! ## Theorem 41: `Re(c μ) ≥ r₁ (r₁ s - 1 + ε_b / 2)` for ALL `r₁ > 0` -/

/-- Pointwise Lagrange-multiplier inequality (`λ = r₁/2`) for Theorem 41. -/
theorem thm41_pointwise (k : Fin m) :
    C.r1 * (C.r1 * normSq (C.q k) - 1 + (1 - C.r1 + (-C.xk k)) / ofNat K 2) ≤
    C.Xk k + (C.r1 / ofNat K 2) * (absC (C.zeta k - C.b) - 1) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  let x := -C.xk k
  let R2 := normSq (C.u k)
  let d := absC (C.zeta k - C.b)
  have hR2_gt1 : (1 : K) < R2 := C.normSq_u_gt_one k
  have hR2_pos : (0 : K) < R2 := lt_trans zero_lt_one hR2_gt1
  rw [C.Xk_eq k, C.normSq_q_eq_inv_normSq_u k]
  change C.r1 * (C.r1 * (1 / R2) - 1 + (1 - C.r1 + x) / ofNat K 2) ≤
         C.r1 * x / R2 + (C.r1 / ofNat K 2) * (d - 1)
  have hcore : (0 : K) ≤ ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d := by
    have hbounds := C.abs_xk'_sub_r1_le_dk k
    by_cases hxr : C.r1 ≤ x
    · have h1 : (0 : K) ≤ ofNat K 2 * (x - C.r1) / R2 :=
        div_nonneg (mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hxr)) hR2_pos
      have h2 : (0 : K) ≤ (C.r1 - x) + d := by
        have hle : x - C.r1 ≤ d := hbounds.1
        have := add_le_add_left (C.r1 - x) hle
        have hzero : (C.r1 - x) + (x - C.r1) = 0 := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          calc C.r1 + -x + (x + -C.r1) = (C.r1 + -C.r1) + (-x + x) := by ac_rfl
            _ = 0 := by rw [add_neg_cancel', neg_add_cancel, add_zero]
        rw [hzero] at this
        exact this
      rw [add_assoc]; exact add_nonneg h1 h2
    · have hlt : x < C.r1 := lt_of_not_le hxr
      have hrx_pos : (0 : K) < C.r1 - x := sub_pos.mpr hlt
      have hd_ge : C.r1 - x ≤ d := hbounds.2
      have h1 : -(ofNat K 2 * (C.r1 - x)) / R2 = ofNat K 2 * (x - C.r1) / R2 := by
        congr 1
        rw [← mul_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      have h2 : ofNat K 2 * (C.r1 - x) / R2 ≤ ofNat K 2 * (C.r1 - x) := by
        rw [div_le_iff hR2_pos]
        have hnn : (0 : K) ≤ ofNat K 2 * (C.r1 - x) := mul_nonneg (ofNat_nonneg 2) (le_of_lt hrx_pos)
        calc ofNat K 2 * (C.r1 - x) = (ofNat K 2 * (C.r1 - x)) * 1 := (mul_one _).symm
          _ ≤ (ofNat K 2 * (C.r1 - x)) * R2 := mul_le_mul_of_nonneg_left (le_of_lt hR2_gt1) hnn
      have h3 : ofNat K 2 * (C.r1 - x) ≤ (C.r1 - x) + d := by
        rw [h2eq, right_distrib, one_mul']
        exact add_le_add_left (C.r1 - x) hd_ge
      have h4 : ofNat K 2 * (C.r1 - x) / R2 ≤ (C.r1 - x) + d := le_trans h2 h3
      have h5 := sub_nonneg.mpr h4
      have h6 : (C.r1 - x) + d - ofNat K 2 * (C.r1 - x) / R2 =
          ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d := by
        rw [← h1, sub_eq_add_neg, div_eq_mul_inv, div_eq_mul_inv, neg_mul]
        ac_rfl
      rw [← h6]
      exact h5
  have hmul : (0 : K) ≤ (C.r1 / ofNat K 2) * (ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d) :=
    mul_nonneg (div_nonneg C.r1_nonneg h2pos) hcore
  have hid : C.r1 * x / R2 + C.r1 / ofNat K 2 * (d - 1) -
      C.r1 * (C.r1 * (1 / R2) - 1 + (1 - C.r1 + x) / ofNat K 2) =
      (C.r1 / ofNat K 2) * (ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d) := by
    have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
    have hR2ne : R2 ≠ (0 : K) := ne_of_gt hR2_pos
    have hden_ne : ofNat K 2 * R2 ≠ 0 := ne_of_gt (mul_pos h2pos hR2_pos)
    have hclear : (C.r1 * x / R2 + C.r1 / ofNat K 2 * (d - 1) -
        C.r1 * (C.r1 * (1 / R2) - 1 + (1 - C.r1 + x) / ofNat K 2)) * (ofNat K 2 * R2) =
        ((C.r1 / ofNat K 2) * (ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d)) * (ofNat K 2 * R2) := by
      have hL1 : (C.r1 * x / R2) * (ofNat K 2 * R2) = ofNat K 2 * (C.r1 * x) := by
        calc (C.r1 * x / R2) * (ofNat K 2 * R2)
            = ofNat K 2 * ((C.r1 * x / R2) * R2) := by ac_rfl
          _ = ofNat K 2 * (C.r1 * x) := by rw [div_mul_cancel hR2ne]
      have hL2 : (C.r1 / ofNat K 2 * (d - 1)) * (ofNat K 2 * R2) = C.r1 * (d - 1) * R2 := by
        calc (C.r1 / ofNat K 2 * (d - 1)) * (ofNat K 2 * R2)
            = ((C.r1 / ofNat K 2) * ofNat K 2) * ((d - 1) * R2) := by ac_rfl
          _ = C.r1 * ((d - 1) * R2) := by rw [div_mul_cancel h2ne]
          _ = C.r1 * (d - 1) * R2 := by ac_rfl
      have hL3 : (C.r1 * (C.r1 * (1 / R2) - 1 + (1 - C.r1 + x) / ofNat K 2)) * (ofNat K 2 * R2) =
          ofNat K 2 * (C.r1 * C.r1) - ofNat K 2 * C.r1 * R2 + C.r1 * (1 - C.r1 + x) * R2 := by
        rw [left_distrib, mul_sub, right_distrib, sub_mul]
        congr 1
        · congr 1
          · calc C.r1 * (C.r1 * (1 / R2)) * (ofNat K 2 * R2)
                = ofNat K 2 * (C.r1 * C.r1) * ((1 / R2) * R2) := by ac_rfl
              _ = ofNat K 2 * (C.r1 * C.r1) := by rw [div_mul_cancel hR2ne, mul_one]
          · rw [mul_one]; ac_rfl
        · calc C.r1 * ((1 - C.r1 + x) / ofNat K 2) * (ofNat K 2 * R2)
              = C.r1 * (((1 - C.r1 + x) / ofNat K 2) * ofNat K 2) * R2 := by ac_rfl
            _ = C.r1 * (1 - C.r1 + x) * R2 := by rw [div_mul_cancel h2ne]
      have hR : ((C.r1 / ofNat K 2) * (ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d)) * (ofNat K 2 * R2) =
          ofNat K 2 * (C.r1 * (x - C.r1)) + C.r1 * (C.r1 - x) * R2 + C.r1 * d * R2 := by
        calc ((C.r1 / ofNat K 2) * (ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d)) * (ofNat K 2 * R2)
            = ((C.r1 / ofNat K 2) * ofNat K 2) * ((ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d) * R2) := by ac_rfl
          _ = C.r1 * ((ofNat K 2 * (x - C.r1) / R2 + (C.r1 - x) + d) * R2) := by rw [div_mul_cancel h2ne]
          _ = C.r1 * ((ofNat K 2 * (x - C.r1) / R2) * R2 + (C.r1 - x) * R2 + d * R2) := by
              rw [right_distrib, right_distrib]
          _ = C.r1 * (ofNat K 2 * (x - C.r1) + (C.r1 - x) * R2 + d * R2) := by
              rw [div_mul_cancel hR2ne]
          _ = ofNat K 2 * (C.r1 * (x - C.r1)) + C.r1 * (C.r1 - x) * R2 + C.r1 * d * R2 := by
              rw [left_distrib, left_distrib]; ac_rfl
      rw [sub_mul, right_distrib, hL1, hL2, hL3, hR]
      rw [h2eq, mul_sub C.r1 d 1, mul_one, sub_mul (C.r1 * d) C.r1 R2,
          left_distrib C.r1 (1 - C.r1) x, mul_sub C.r1 1 C.r1, mul_one,
          right_distrib (C.r1 - C.r1 * C.r1) (C.r1 * x) R2,
          sub_mul C.r1 (C.r1 * C.r1) R2,
          mul_sub C.r1 x C.r1, mul_sub C.r1 C.r1 x, sub_mul (C.r1 * C.r1) (C.r1 * x) R2,
          right_distrib (1 : K) 1 (C.r1 * x), one_mul',
          right_distrib (1 : K) 1 (C.r1 * C.r1), one_mul',
          right_distrib (1 : K) 1 C.r1, one_mul', right_distrib C.r1 C.r1 R2,
          right_distrib (1 : K) 1 (C.r1 * x - C.r1 * C.r1), one_mul',
          ]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hc : -(C.r1 * R2) + (C.r1 * R2 + C.r1 * R2) + -(C.r1 * R2) = 0 := by
        calc -(C.r1 * R2) + (C.r1 * R2 + C.r1 * R2) + -(C.r1 * R2)
            = (-(C.r1 * R2) + C.r1 * R2) + (C.r1 * R2 + -(C.r1 * R2)) := by ac_rfl
          _ = 0 := by rw [neg_add_cancel, add_neg_cancel', add_zero]
      calc C.r1 * x + C.r1 * x + (C.r1 * d * R2 + -(C.r1 * R2)) +
            (-(C.r1 * C.r1) + -(C.r1 * C.r1) + (C.r1 * R2 + C.r1 * R2) +
              (-(C.r1 * R2) + C.r1 * C.r1 * R2 + -(C.r1 * x * R2)))
          = (-(C.r1 * R2) + (C.r1 * R2 + C.r1 * R2) + -(C.r1 * R2)) +
            ((C.r1 * x + -(C.r1 * C.r1) + (C.r1 * x + -(C.r1 * C.r1))) +
              (C.r1 * C.r1 * R2 + -(C.r1 * x * R2)) + C.r1 * d * R2) := by ac_rfl
        _ = (C.r1 * x + -(C.r1 * C.r1) + (C.r1 * x + -(C.r1 * C.r1))) +
              (C.r1 * C.r1 * R2 + -(C.r1 * x * R2)) + C.r1 * d * R2 := by
            rw [hc, zero_add']
    have hdiv := congrArg (fun t => t / (ofNat K 2 * R2)) hclear
    rw [mul_div_cancel hden_ne, mul_div_cancel hden_ne] at hdiv
    exact hdiv
  rw [← hid] at hmul
  exact sub_nonneg.mp hmul

/-- **Theorem 41**: For every `NormConfig K m` (all `r₁ > 0`, all `m ≥ 1`),
    `Re(c μ) ≥ r₁ (r₁ s - 1 + ε_b / 2)`. -/
theorem thm41_re_cmu_lower :
    C.r1 * (C.r1 * C.s - 1 + C.epsB / ofNat K 2) ≤ (C.cDiff * C.mu).re := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hsum := fsum_le_fsum C.thm41_pointwise
  have hL : fsum m (fun k => C.r1 * (C.r1 * normSq (C.q k) - 1 + (1 - C.r1 + (-C.xk k)) / ofNat K 2)) =
      C.mK * (C.r1 * (C.r1 * C.s - 1 + C.epsB / ofNat K 2)) := by
    rw [fsum_mul_left, fsum_add, fsum_sub, fsum_mul_left, fsum_const, mul_one]
    have hdiv_sum : fsum m (fun k => (1 - C.r1 + (-C.xk k)) / ofNat K 2) =
        C.mK * (C.epsB / ofNat K 2) := by
      have h1 : fsum m (fun k => (1 - C.r1 + (-C.xk k)) / ofNat K 2) =
          (1 / ofNat K 2) * fsum m (fun k => 1 - C.r1 + (-C.xk k)) := by
        rw [← fsum_mul_left]
        apply fsum_congr; intro k
        rw [div_mul_eq_mul_div, one_mul']
      rw [h1, C.fsum_epsB_term, div_mul_eq_mul_div, one_mul', mul_div_assoc]
    have hs_sum : fsum m (fun k => normSq (C.q k)) = C.mK * C.s := by
      unfold s
      rw [mul_comm, div_mul_cancel C.mK_ne_zero]
    rw [hdiv_sum, hs_sum]
    rw [left_distrib, mul_sub, left_distrib, mul_sub, left_distrib, mul_sub, mul_one]
    ac_rfl
  have hR : fsum m (fun k => C.Xk k + (C.r1 / ofNat K 2) * (absC (C.zeta k - C.b) - 1)) ≤
      C.mK * (C.cDiff * C.mu).re := by
    rw [fsum_add, C.fsum_Xk, fsum_mul_left, fsum_sub, fsum_const, mul_one]
    have hle : fsum m (fun k => absC (C.zeta k - C.b)) - C.mK ≤ 0 := by
      have := add_le_add_right (-C.mK) C.hL1_zeta
      rw [add_neg_cancel', ← sub_eq_add_neg] at this
      exact this
    have hneg : (C.r1 / ofNat K 2) * (fsum m (fun k => absC (C.zeta k - C.b)) - C.mK) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hle (div_nonneg C.r1_nonneg h2pos)
      rw [mul_zero] at this
      exact this
    have := add_le_add_left (C.mK * (C.cDiff * C.mu).re) hneg
    rw [add_zero] at this
    exact this
  rw [hL] at hsum
  have hcomb := le_trans hsum hR
  have hdiv := div_le_div_of_nonneg_right hcomb C.mK_pos
  rw [mul_comm C.mK, mul_div_cancel C.mK_ne_zero, mul_comm C.mK, mul_div_cancel C.mK_ne_zero] at hdiv
  exact hdiv

/-! ## Direct Second-Moment Bound (`re2_dir`) for ALL `r₁ > 0` -/

/-- Pointwise inequality for `re2_dir`:
    `y_k² / R_k⁴ ≤ 2 (1 + r₁) ((1 - r₁ + x_k') + (d_k - 1))`. -/
theorem re2_dir_pointwise (k : Fin m) :
    (C.yk k * C.yk k) / (normSq (C.u k) * normSq (C.u k)) ≤
    ofNat K 2 * (1 + C.r1) * ((1 - C.r1 + (-C.xk k)) + (absC (C.zeta k - C.b) - 1)) := by
  let x := -C.xk k
  let y := C.yk k
  let R := absC (C.u k)
  let d := absC (C.zeta k - C.b)
  have hR_gt1 : (1 : K) < R := C.absC_u_gt_one k
  have hR_pos : (0 : K) < R := lt_trans zero_lt_one hR_gt1
  have hR2_eq : normSq (C.u k) = R * R := (absC_sq (C.u k)).symm
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  have h1pr1_pos : (0 : K) < 1 + C.r1 := add_pos zero_lt_one C.r1_pos
  change (y * y) / (normSq (C.u k) * normSq (C.u k)) ≤
         ofNat K 2 * (1 + C.r1) * ((1 - C.r1 + x) + (d - 1))
  have hsimp : (1 - C.r1 + x) + (d - 1) = d - (C.r1 - x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc 1 + -C.r1 + x + (d + -1) = (1 + -1) + (d + (-C.r1 + x)) := by ac_rfl
      _ = d + (-C.r1 + x) := by rw [add_neg_cancel', zero_add']
  rw [hsimp]
  have hd_le : d ≤ R + C.r1 := by
    have htri := absC_tri (C.u k) (ofReal C.r1)
    rw [C.absC_u_add_r1 k] at htri
    have hr1_abs : absC (ofReal C.r1) = C.r1 := by
      unfold absC normSq
      change sqrt (C.r1 * C.r1 + 0 * 0) = C.r1
      rw [mul_zero, add_zero, sqrt_mul_self C.r1_nonneg]
    rw [hr1_abs] at htri
    exact htri
  have hrx_le : C.r1 - x ≤ R + C.r1 := by
    have hnx : -x ≤ R := by
      have h := re_le_absC (C.u k)
      change C.xk k ≤ R at h
      have heq : -x = C.xk k := neg_neg _
      rw [heq]; exact h
    rw [sub_eq_add_neg, add_comm R C.r1]
    exact add_le_add_left C.r1 hnx
  have hsum_le : d + (C.r1 - x) ≤ ofNat K 2 * (1 + C.r1) * R := by
    have h1 : d + (C.r1 - x) ≤ ofNat K 2 * (R + C.r1) := by
      rw [h2eq, right_distrib, one_mul']
      exact add_le_add hd_le hrx_le
    have h2 : R + C.r1 ≤ (1 + C.r1) * R := by
      rw [right_distrib, one_mul']
      have hcr : C.r1 ≤ C.r1 * R := by
        calc C.r1 = C.r1 * 1 := (mul_one _).symm
          _ ≤ C.r1 * R := mul_le_mul_of_nonneg_left (le_of_lt hR_gt1) C.r1_nonneg
      exact add_le_add_left R hcr
    exact le_trans h1 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt h2pos))
  have hdiff_sq : (d - (C.r1 - x)) * (d + (C.r1 - x)) = y * y := by
    have hmul : (d - (C.r1 - x)) * (d + (C.r1 - x)) = d * d - (C.r1 - x) * (C.r1 - x) := by
      let t := C.r1 - x
      change (d - t) * (d + t) = d * d - t * t
      rw [sub_mul, left_distrib, left_distrib, mul_comm t d,
          sub_eq_add_neg, sub_eq_add_neg, neg_add]
      calc d * d + d * t + (-(d * t) + -(t * t))
          = d * d + (d * t + -(d * t)) + -(t * t) := by ac_rfl
        _ = d * d + -(t * t) := by rw [add_neg_cancel', add_zero]
    rw [hmul]
    have hdk : d * d = (x - C.r1) * (x - C.r1) + y * y := C.dk_sq_eq k
    rw [hdk]
    have hneg_sq : (C.r1 - x) * (C.r1 - x) = (x - C.r1) * (x - C.r1) := by
      have hn : -(C.r1 - x) = x - C.r1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [← neg_mul_neg, hn]
    rw [hneg_sq, add_comm, add_sub_cancel]
  have hd_ge_rx : (0 : K) ≤ d - (C.r1 - x) := sub_nonneg.mpr (C.abs_xk'_sub_r1_le_dk k).2
  have hy2_le : y * y ≤ ofNat K 2 * (1 + C.r1) * R * (d - (C.r1 - x)) := by
    rw [← hdiff_sq, mul_comm (d - (C.r1 - x)) (d + (C.r1 - x))]
    exact mul_le_mul_of_nonneg_right hsum_le hd_ge_rx
  have hR4_pos : (0 : K) < normSq (C.u k) * normSq (C.u k) :=
    mul_pos (C.normSq_u_pos k) (C.normSq_u_pos k)
  have hR_le_R4 : R ≤ normSq (C.u k) * normSq (C.u k) := by
    rw [hR2_eq]
    have h1 : R ≤ R * R := by
      calc R = R * 1 := (mul_one _).symm
        _ ≤ R * R := mul_le_mul_of_nonneg_left (le_of_lt hR_gt1) (le_of_lt hR_pos)
    have h2 : (1 : K) ≤ R * R := le_trans (le_of_lt hR_gt1) h1
    calc R ≤ R * R := h1
      _ = (R * R) * 1 := (mul_one _).symm
      _ ≤ (R * R) * (R * R) := mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt hR_pos) (le_of_lt hR_pos))
  rw [div_le_iff hR4_pos]
  calc y * y ≤ ofNat K 2 * (1 + C.r1) * R * (d - (C.r1 - x)) := hy2_le
    _ = ofNat K 2 * (1 + C.r1) * (d - (C.r1 - x)) * R := by ac_rfl
    _ ≤ ofNat K 2 * (1 + C.r1) * (d - (C.r1 - x)) * (normSq (C.u k) * normSq (C.u k)) :=
        mul_le_mul_of_nonneg_left hR_le_R4
          (mul_nonneg (mul_nonneg (ofNat_nonneg 2) (le_of_lt h1pr1_pos)) hd_ge_rx)

/-- **Direct Second-Moment Bound (`re2_dir`, Part 1)**:
    For every `NormConfig K m` (all `r₁ > 0`),
    `(1/m) ∑ Y_k² ≤ 2 (1 + r₁) r₁² ε_b`. -/
theorem re2_dir_imag_sq_bound :
    fsum m (fun k => C.Yk k * C.Yk k) / C.mK ≤
    ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) * C.epsB := by
  have h1pr1_pos : (0 : K) < 1 + C.r1 := add_pos zero_lt_one C.r1_pos
  have hpt : ∀ k : Fin m,
      C.Yk k * C.Yk k ≤
      ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) *
        ((1 - C.r1 + (-C.xk k)) + (absC (C.zeta k - C.b) - 1)) := by
    intro k
    have hY2 : C.Yk k * C.Yk k =
        (C.r1 * C.r1) * ((C.yk k * C.yk k) / (normSq (C.u k) * normSq (C.u k))) := by
      rw [C.Yk_eq k, div_mul_div _ _ _ _ (ne_of_gt (C.normSq_u_pos k)) (ne_of_gt (C.normSq_u_pos k)),
          mul_div_assoc]
      congr 1; ac_rfl
    rw [hY2]
    have h := mul_le_mul_of_nonneg_left (C.re2_dir_pointwise k) (sq_nonneg C.r1)
    have hre : (C.r1 * C.r1) * (ofNat K 2 * (1 + C.r1) *
        ((1 - C.r1 + (-C.xk k)) + (absC (C.zeta k - C.b) - 1))) =
        ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) *
        ((1 - C.r1 + (-C.xk k)) + (absC (C.zeta k - C.b) - 1)) := by ac_rfl
    rw [hre] at h
    exact h
  have hsum := fsum_le_fsum hpt
  rw [fsum_mul_left, fsum_add, C.fsum_epsB_term, fsum_sub, fsum_const, mul_one] at hsum
  have hle : fsum m (fun k => absC (C.zeta k - C.b)) - C.mK ≤ 0 := by
    have := add_le_add_right (-C.mK) C.hL1_zeta
    rw [add_neg_cancel', ← sub_eq_add_neg] at this
    exact this
  have hadd : C.mK * C.epsB + (fsum m (fun k => absC (C.zeta k - C.b)) - C.mK) ≤ C.mK * C.epsB := by
    have := add_le_add_left (C.mK * C.epsB) hle
    rw [add_zero] at this
    exact this
  have hcoeff_nn : (0 : K) ≤ ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) :=
    mul_nonneg (mul_nonneg (ofNat_nonneg 2) (le_of_lt h1pr1_pos)) (sq_nonneg C.r1)
  have hcomb := le_trans hsum (mul_le_mul_of_nonneg_left hadd hcoeff_nn)
  rw [div_le_iff C.mK_pos]
  have hrhs : ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) * (C.mK * C.epsB) =
      ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) * C.epsB * C.mK := by ac_rfl
  rw [hrhs] at hcomb
  exact hcomb

/-- **Direct Second-Moment Bound (`re2_dir`, Part 2)**:
    For every `NormConfig K m` (all `r₁ > 0`),
    `Re(c² μ₂) ≥ r₁² (s - 4 (1 + r₁) ε_b)`. -/
theorem re2_dir_real_c2_mu2_lower :
    C.r1 * C.r1 * (C.s - ofNat K 4 * (1 + C.r1) * C.epsB) ≤
    (C.cDiff * C.cDiff * C.mu2).re := by
  have hid : (C.cDiff * C.cDiff * C.mu2).re =
      C.r1 * C.r1 * C.s - ofNat K 2 * (fsum m (fun k => C.Yk k * C.Yk k) / C.mK) := by
    have hre : (C.cDiff * C.cDiff * C.mu2).re =
        fsum m (fun k => C.Xk k * C.Xk k - C.Yk k * C.Yk k) / C.mK := by
      unfold mu2
      have h1 : C.cDiff * C.cDiff * smul (1 / C.mK) (fsumC m (fun k => C.q k * C.q k)) =
          smul (1 / C.mK) (fsumC m (fun k => C.wk k * C.wk k)) := by
        have hwk2 : ∀ k : Fin m, C.cDiff * C.cDiff * (C.q k * C.q k) = C.wk k * C.wk k := by
          intro k; unfold wk
          calc C.cDiff * C.cDiff * (C.q k * C.q k)
              = C.cDiff * (C.cDiff * (C.q k * C.q k)) := mul_assocC _ _ _
            _ = C.cDiff * ((C.cDiff * C.q k) * C.q k) := by rw [mul_assocC]
            _ = (C.cDiff * (C.cDiff * C.q k)) * C.q k := (mul_assocC _ _ _).symm
            _ = ((C.cDiff * C.q k) * C.cDiff) * C.q k := by rw [mul_commC C.cDiff (C.cDiff * C.q k)]
            _ = (C.cDiff * C.q k) * (C.cDiff * C.q k) := mul_assocC _ _ _
        have hf : fsumC m (fun k => C.wk k * C.wk k) =
            (C.cDiff * C.cDiff) * fsumC m (fun k => C.q k * C.q k) := by
          rw [← fsumC_mul_left]
          exact fsumC_congr (fun k => (hwk2 k).symm)
        rw [hf]
        apply Cx.ext
        · change (C.cDiff * C.cDiff).re * (1 / C.mK * (fsumC m (fun k => C.q k * C.q k)).re) -
                 (C.cDiff * C.cDiff).im * (1 / C.mK * (fsumC m (fun k => C.q k * C.q k)).im) =
                 1 / C.mK * ((C.cDiff * C.cDiff).re * (fsumC m (fun k => C.q k * C.q k)).re -
                 (C.cDiff * C.cDiff).im * (fsumC m (fun k => C.q k * C.q k)).im)
          rw [mul_sub]; congr 1 <;> ac_rfl
        · change (C.cDiff * C.cDiff).re * (1 / C.mK * (fsumC m (fun k => C.q k * C.q k)).im) +
                 (C.cDiff * C.cDiff).im * (1 / C.mK * (fsumC m (fun k => C.q k * C.q k)).re) =
                 1 / C.mK * ((C.cDiff * C.cDiff).re * (fsumC m (fun k => C.q k * C.q k)).im +
                 (C.cDiff * C.cDiff).im * (fsumC m (fun k => C.q k * C.q k)).re)
          rw [left_distrib]; congr 1 <;> ac_rfl
      rw [h1]
      change (1 / C.mK) * (fsumC m (fun k => C.wk k * C.wk k)).re = _
      rw [fsumC_re, div_mul_eq_mul_div, one_mul']
      rfl
    have hsum_sq : fsum m (fun k => C.Xk k * C.Xk k + C.Yk k * C.Yk k) / C.mK =
        C.r1 * C.r1 * C.s := by
      have hcongr : fsum m (fun k => C.Xk k * C.Xk k + C.Yk k * C.Yk k) =
          (C.r1 * C.r1) * fsum m (fun k => normSq (C.q k)) := by
        rw [← fsum_mul_left]
        apply fsum_congr; intro k
        change normSq (C.wk k) = C.r1 * C.r1 * normSq (C.q k)
        unfold wk
        rw [normSq_mul, C.normSq_cDiff]
      rw [hcongr, ← mul_div_assoc]
      rfl
    rw [hre, ← hsum_sq, fsum_sub, fsum_add, sub_div, add_div]
    have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
    rw [h2eq, right_distrib, one_mul', sub_eq_add_neg, sub_eq_add_neg, neg_add]
    let A := fsum m (fun k => C.Xk k * C.Xk k) / C.mK
    let B := fsum m (fun k => C.Yk k * C.Yk k) / C.mK
    change A + -B = A + B + (-B + -B)
    calc A + -B = A + (B + -B) + -B := by rw [add_neg_cancel', add_zero]
      _ = A + B + (-B + -B) := by ac_rfl
  rw [hid]
  have h2y := mul_le_mul_of_nonneg_left C.re2_dir_imag_sq_bound (ofNat_nonneg 2)
  have h4eq : ofNat K 2 * (ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) * C.epsB) =
      C.r1 * C.r1 * (ofNat K 4 * (1 + C.r1) * C.epsB) := by
    have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
    calc ofNat K 2 * (ofNat K 2 * (1 + C.r1) * (C.r1 * C.r1) * C.epsB)
        = (C.r1 * C.r1) * ((ofNat K 2 * ofNat K 2) * (1 + C.r1) * C.epsB) := by ac_rfl
      _ = C.r1 * C.r1 * (ofNat K 4 * (1 + C.r1) * C.epsB) := by rw [h22]
  rw [h4eq] at h2y
  rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left (C.r1 * C.r1 * C.s) (neg_le_neg h2y)

/-! ## Theorem 16c-Corollary: `Re(c μ) ≥ ((r₁ - 1) / (2 r₁)) ε_b` for ALL `r₁ ≥ 1` -/

/-- Exact quadratic-interpolation lemma: if `Q(t) = A t² + B t + C`, `l ≤ d ≤ u`,
    `0 ≤ l`, `0 ≤ B`, `0 ≤ Q(l)`, `0 ≤ Q(u)`, and `l < u`, then `0 ≤ Q(d)`. -/
private theorem quad_nonneg_on_interval {A B C0 l u d : K}
    (hl_nn : (0 : K) ≤ l) (hld : l ≤ d) (hdu : d ≤ u) (hlu : l < u)
    (hB_nn : (0 : K) ≤ B)
    (hQl : (0 : K) ≤ A * (l * l) + B * l + C0)
    (hQu : (0 : K) ≤ A * (u * u) + B * u + C0) :
    (0 : K) ≤ A * (d * d) + B * d + C0 := by
  by_cases hA : (0 : K) ≤ A
  · have hl2_le : l * l ≤ d * d :=
      le_trans (mul_le_mul_of_nonneg_left hld hl_nn)
        (mul_le_mul_of_nonneg_right hld (le_trans hl_nn hld))
    have h1 : A * (l * l) ≤ A * (d * d) := mul_le_mul_of_nonneg_left hl2_le hA
    have h2 : B * l ≤ B * d := mul_le_mul_of_nonneg_left hld hB_nn
    exact le_trans hQl (add_le_add_right C0 (add_le_add h1 h2))
  · have hA_neg : (0 : K) ≤ -A := by
      have hlt : A < 0 := lt_of_not_le hA
      have := neg_le_neg (le_of_lt hlt)
      rw [neg_zero] at this
      exact this
    have hlu_pos : (0 : K) < u - l := sub_pos.mpr hlu
    have hdl_nn : (0 : K) ≤ d - l := sub_nonneg.mpr hld
    have hud_nn : (0 : K) ≤ u - d := sub_nonneg.mpr hdu
    have hrhs_nn : (0 : K) ≤
        (u - d) * (A * (l * l) + B * l + C0) +
        (d - l) * (A * (u * u) + B * u + C0) +
        (-A) * (u - l) * (d - l) * (u - d) :=
      add_nonneg (add_nonneg (mul_nonneg hud_nn hQl) (mul_nonneg hdl_nn hQu))
        (mul_nonneg (mul_nonneg (mul_nonneg hA_neg (le_of_lt hlu_pos)) hdl_nn) hud_nn)
    have hid : (u - l) * (A * (d * d) + B * d + C0) =
        (u - d) * (A * (l * l) + B * l + C0) +
        (d - l) * (A * (u * u) + B * u + C0) +
        (-A) * (u - l) * (d - l) * (u - d) := by
      have hC0 : (u - l) * C0 = (u - d) * C0 + (d - l) * C0 := by
        rw [← right_distrib, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
        congr 1
        calc u + -l = u + (-d + d) + -l := by rw [neg_add_cancel, add_zero]
          _ = u + -d + (d + -l) := by ac_rfl
      have hB : (u - l) * (B * d) = (u - d) * (B * l) + (d - l) * (B * u) := by
        have h1 : (u - l) * d = (u - d) * l + (d - l) * u := by
          rw [sub_mul, sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          calc u * d + -(l * d)
              = (u * l + -(u * l)) + u * d + -(l * d) := by rw [add_neg_cancel', zero_add']
            _ = u * l + -(d * l) + (d * u + -(l * u)) := by
                have h1' : d * l = l * d := mul_comm d l
                have h2' : d * u = u * d := mul_comm d u
                have h3' : l * u = u * l := mul_comm l u
                rw [h1', h2', h3']; ac_rfl
        calc (u - l) * (B * d) = B * ((u - l) * d) := by ac_rfl
          _ = B * ((u - d) * l + (d - l) * u) := by rw [h1]
          _ = (u - d) * (B * l) + (d - l) * (B * u) := by rw [left_distrib]; ac_rfl
      have hA_id : (u - l) * (A * (d * d)) =
          (u - d) * (A * (l * l)) + (d - l) * (A * (u * u)) +
          (-A) * (u - l) * (d - l) * (u - d) := by
        have hexp : (u - d) * (l * l) + (d - l) * (u * u) - (u - l) * (d * d) =
            (u - l) * (d - l) * (u - d) := by
          have hR1 : (u - l) * (d - l) = u * d - u * l - l * d + l * l := by
            rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                sub_eq_add_neg, neg_add, neg_neg]
            ac_rfl
          rw [hR1, mul_sub, right_distrib, right_distrib,
              sub_mul, sub_mul, sub_mul, sub_mul, sub_mul, sub_mul, sub_mul,
              ]
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          have hcancel : -(l * d * u) + u * l * d = 0 := by
            have : l * d * u = u * l * d := by ac_rfl
            rw [this, neg_add_cancel]
          have e1 : u * d * u = d * (u * u) := by ac_rfl
          have e2 : u * l * u = l * (u * u) := by ac_rfl
          have e3 : l * l * u = u * (l * l) := by ac_rfl
          have e4 : u * d * d = u * (d * d) := by ac_rfl
          have e5 : l * d * d = l * (d * d) := by ac_rfl
          have e6 : l * l * d = d * (l * l) := by ac_rfl
          calc u * (l * l) + -(d * (l * l)) + (d * (u * u) + -(l * (u * u))) +
                (-(u * (d * d)) + l * (d * d))
              = (-(l * d * u) + u * l * d) +
                (l * l * u + -(l * l * d) + (u * d * u + -(u * l * u)) +
                (-(u * d * d) + l * d * d)) := by
                rw [hcancel, zero_add', e1, e2, e3, e4, e5, e6]
            _ = u * d * u + -(u * l * u) + -(l * d * u) + l * l * u +
                (-(u * d * d) + u * l * d + l * d * d + -(l * l * d)) := by ac_rfl
        have h1 : (u - l) * (d * d) =
            (u - d) * (l * l) + (d - l) * (u * u) - (u - l) * (d - l) * (u - d) := by
          rw [← hexp]
          let X := (u - d) * (l * l) + (d - l) * (u * u)
          let Y := (u - l) * (d * d)
          change Y = X - (X - Y)
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
        calc (u - l) * (A * (d * d)) = A * ((u - l) * (d * d)) := by ac_rfl
          _ = A * ((u - d) * (l * l) + (d - l) * (u * u) - (u - l) * (d - l) * (u - d)) := by rw [h1]
          _ = A * ((u - d) * (l * l)) + A * ((d - l) * (u * u)) +
              (-(A * ((u - l) * (d - l) * (u - d)))) := by
              rw [mul_sub, left_distrib, sub_eq_add_neg]
          _ = (u - d) * (A * (l * l)) + (d - l) * (A * (u * u)) +
              (-A) * (u - l) * (d - l) * (u - d) := by
              rw [← neg_mul]; ac_rfl
      rw [left_distrib, left_distrib, hA_id, hB, hC0]
      rw [left_distrib, left_distrib, left_distrib, left_distrib]
      ac_rfl
    rw [← hid] at hrhs_nn
    have hdiv := div_nonneg hrhs_nn hlu_pos
    rw [mul_comm (u - l), mul_div_cancel (ne_of_gt hlu_pos)] at hdiv
    exact hdiv

/-- Pointwise inequality for Theorem 16c-Corollary (`r₁ ≥ 1`, `λ = (r₁ + 1)/(2 r₁)`). -/
theorem thm16c_cor_pointwise (k : Fin m) :
    ((C.r1 - 1) / (ofNat K 2 * C.r1)) * (1 - C.r1 + (-C.xk k)) ≤
    C.Xk k + ((C.r1 + 1) / (ofNat K 2 * C.r1)) * (absC (C.zeta k - C.b) - 1) := by
  let x := -C.xk k
  let R := absC (C.u k)
  let d := absC (C.zeta k - C.b)
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
  have hR_gt1 : (1 : K) < R := C.absC_u_gt_one k
  have hR_pos : (0 : K) < R := lt_trans zero_lt_one hR_gt1
  have hR2_eq : normSq (C.u k) = R * R := (absC_sq (C.u k)).symm
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hden_pos : (0 : K) < ofNat K 4 * (C.r1 * C.r1) * (R * R) :=
    mul_pos (mul_pos h4_pos (mul_pos C.r1_pos C.r1_pos)) (mul_pos hR_pos hR_pos)
  have hloc : ofNat K 2 * C.r1 * x = R * R + C.r1 * C.r1 - d * d := by
    have h : d * d = R * R + C.r1 * C.r1 - ofNat K 2 * C.r1 * x := by
      have h0 := C.dk_sq_law_of_cosines k
      rw [hR2_eq] at h0
      exact h0
    rw [h]
    let P := R * R + C.r1 * C.r1
    let Q := ofNat K 2 * C.r1 * x
    change Q = P - (P - Q)
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
  let A := R * R * (C.r1 - 1) - ofNat K 2 * (C.r1 * C.r1)
  let B := ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1)
  let C0 := (C.r1 * C.r1 - R * R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))
  have hB_nn : (0 : K) ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 2) (sq_nonneg R)) C.r1_nonneg)
      (add_nonneg C.r1_nonneg zero_le_one)
  have hu_ge : d ≤ R + C.r1 := by
    have htri := absC_tri (C.u k) (ofReal C.r1)
    rw [C.absC_u_add_r1 k] at htri
    have hr1_abs : absC (ofReal C.r1) = C.r1 := by
      unfold absC normSq
      change sqrt (C.r1 * C.r1 + 0 * 0) = C.r1
      rw [mul_zero, add_zero, sqrt_mul_self C.r1_nonneg]
    rw [hr1_abs] at htri
    exact htri
  have hQu_eq : A * ((R + C.r1) * (R + C.r1)) + B * (R + C.r1) + C0 =
      ofNat K 4 * R * (C.r1 * C.r1) * (R - 1) * (R + C.r1) := by
    have h42 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
    have hC0_fact : C0 = (C.r1 - R) * (R + C.r1) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) := by
      show (C.r1 * C.r1 - R * R) * _ = _
      congr 1
      rw [sub_mul, left_distrib, left_distrib, mul_comm C.r1 R,
          sub_eq_add_neg, sub_eq_add_neg, neg_add]
      calc C.r1 * C.r1 + -(R * R)
          = (R * C.r1 + -(R * C.r1)) + C.r1 * C.r1 + -(R * R) := by rw [add_neg_cancel', zero_add']
        _ = R * C.r1 + C.r1 * C.r1 + (-(R * R) + -(R * C.r1)) := by ac_rfl
    rw [hC0_fact]
    have hlhs : A * ((R + C.r1) * (R + C.r1)) + B * (R + C.r1) +
        (C.r1 - R) * (R + C.r1) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) =
        (R + C.r1) * (A * (R + C.r1) + B +
          (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))) := by
      have h3 : ∀ a b c t : K, a * (t * t) + b * t + c * t = t * (a * t + b + c) := by
        intro a b c t
        rw [left_distrib, left_distrib]
        congr 1
        · congr 1 <;> ac_rfl
        · ac_rfl
      calc A * ((R + C.r1) * (R + C.r1)) + B * (R + C.r1) +
            (C.r1 - R) * (R + C.r1) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))
          = A * ((R + C.r1) * (R + C.r1)) + B * (R + C.r1) +
            ((C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))) * (R + C.r1) := by
              congr 1; ac_rfl
        _ = (R + C.r1) * (A * (R + C.r1) + B +
              (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))) := h3 _ _ _ _
    rw [hlhs, mul_comm (ofNat K 4 * R * (C.r1 * C.r1) * (R - 1)) (R + C.r1)]
    congr 1
    have h1 : A * (R + C.r1) + (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) =
        ofNat K 2 * (R * R) * C.r1 * (C.r1 - 1) - ofNat K 4 * R * (C.r1 * C.r1) := by
      let P := R * R * (C.r1 - 1)
      let Q := ofNat K 2 * (C.r1 * C.r1)
      change (P - Q) * (R + C.r1) + (C.r1 - R) * (P + Q) = _
      rw [sub_mul, left_distrib, left_distrib, left_distrib, sub_mul, sub_mul,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      have cP : P * R + -(R * P) = 0 := by rw [mul_comm P R, add_neg_cancel']
      have cQ : -(Q * C.r1) + C.r1 * Q = 0 := by rw [mul_comm Q C.r1, neg_add_cancel]
      calc P * R + P * C.r1 + (-(Q * R) + -(Q * C.r1)) +
            (C.r1 * P + -(R * P) + (C.r1 * Q + -(R * Q)))
          = (P * R + -(R * P)) + (-(Q * C.r1) + C.r1 * Q) +
            (P * C.r1 + C.r1 * P + (-(Q * R) + -(R * Q))) := by ac_rfl
        _ = P * C.r1 + C.r1 * P + (-(Q * R) + -(R * Q)) := by rw [cP, cQ, zero_add', zero_add']
        _ = ofNat K 2 * (R * R) * C.r1 * (C.r1 - 1) + -(ofNat K 4 * R * (C.r1 * C.r1)) := by
            have hP : P * C.r1 + C.r1 * P = ofNat K 2 * (R * R) * C.r1 * (C.r1 - 1) := by
              rw [mul_comm C.r1 P, h2eq, right_distrib (1 : K) 1 (R * R), one_mul',
                  right_distrib, right_distrib]
              show (R * R * (C.r1 - 1)) * C.r1 + (R * R * (C.r1 - 1)) * C.r1 = _
              ac_rfl
            have hQ : -(Q * R) + -(R * Q) = -(ofNat K 4 * R * (C.r1 * C.r1)) := by
              rw [mul_comm R Q, ← neg_add, h42]
              congr 1
              have h2add : ∀ t : K, ofNat K 2 * t + ofNat K 2 * t = (ofNat K 2 * ofNat K 2) * t := by
                intro t
                rw [← right_distrib, ← ofNat_add, ← ofNat_mul]
              have := h2add (R * (C.r1 * C.r1))
              calc ofNat K 2 * (C.r1 * C.r1) * R + ofNat K 2 * (C.r1 * C.r1) * R
                  = ofNat K 2 * (R * (C.r1 * C.r1)) + ofNat K 2 * (R * (C.r1 * C.r1)) := by
                      congr 1 <;> ac_rfl
                _ = (ofNat K 2 * ofNat K 2) * (R * (C.r1 * C.r1)) := this
                _ = ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1) := by ac_rfl
            rw [hP, hQ]
    calc A * (R + C.r1) + B + (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))
        = (A * (R + C.r1) + (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))) + B := by ac_rfl
      _ = ofNat K 2 * (R * R) * C.r1 * (C.r1 - 1) - ofNat K 4 * R * (C.r1 * C.r1) +
          ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) := by rw [h1]
      _ = ofNat K 4 * R * (C.r1 * C.r1) * (R - 1) := by
          rw [mul_sub (ofNat K 2 * (R * R) * C.r1) C.r1 1, mul_one,
              left_distrib (ofNat K 2 * (R * R) * C.r1) C.r1 1, mul_one,
              mul_sub (ofNat K 4 * R * (C.r1 * C.r1)) R 1, mul_one,
              h42, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          have hc : -(ofNat K 2 * (R * R) * C.r1) + ofNat K 2 * (R * R) * C.r1 = 0 := neg_add_cancel _
          have h22 : ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 * C.r1 =
              ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1) * R := by
            have h2add : ∀ t : K, ofNat K 2 * t + ofNat K 2 * t = (ofNat K 2 * ofNat K 2) * t := by
              intro t
              rw [← right_distrib, ← ofNat_add, ← ofNat_mul]
            calc ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 * C.r1
                = ofNat K 2 * (R * (C.r1 * C.r1) * R) + ofNat K 2 * (R * (C.r1 * C.r1) * R) := by
                    congr 1 <;> ac_rfl
              _ = (ofNat K 2 * ofNat K 2) * (R * (C.r1 * C.r1) * R) := h2add _
              _ = ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1) * R := by ac_rfl
          calc ofNat K 2 * (R * R) * C.r1 * C.r1 + -(ofNat K 2 * (R * R) * C.r1) +
                -(ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1)) +
                (ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1)
              = (-(ofNat K 2 * (R * R) * C.r1) + ofNat K 2 * (R * R) * C.r1) +
                ((ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 * C.r1) +
                -(ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1))) := by ac_rfl
            _ = ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1) * R +
                -(ofNat K 2 * ofNat K 2 * R * (C.r1 * C.r1)) := by rw [hc, zero_add', h22]
  have hQu_nn : (0 : K) ≤ A * ((R + C.r1) * (R + C.r1)) + B * (R + C.r1) + C0 := by
    rw [hQu_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 4) (le_of_lt hR_pos))
      (sq_nonneg C.r1)) (sub_nonneg.mpr (le_of_lt hR_gt1))) (add_nonneg (le_of_lt hR_pos) C.r1_nonneg)
  have hQd_nn : (0 : K) ≤ A * (d * d) + B * d + C0 := by
    by_cases hRr : C.r1 ≤ R
    · have hl_nn : (0 : K) ≤ R - C.r1 := sub_nonneg.mpr hRr
      have hld : R - C.r1 ≤ d := by
        have htri := absC_tri (C.u k + ofReal C.r1) (-ofReal C.r1)
        have hsum_u : (C.u k + ofReal C.r1) + (-ofReal C.r1) = C.u k := by
          apply Cx.ext
          · change (C.u k).re + C.r1 + -C.r1 = (C.u k).re
            rw [add_assoc, add_neg_cancel', add_zero]
          · change (C.u k).im + 0 + -0 = (C.u k).im
            rw [add_zero, neg_zero, add_zero]
        rw [hsum_u, C.absC_u_add_r1 k, absC_neg] at htri
        have hr1_abs : absC (ofReal C.r1) = C.r1 := by
          unfold absC normSq
          change sqrt (C.r1 * C.r1 + 0 * 0) = C.r1
          rw [mul_zero, add_zero, sqrt_mul_self C.r1_nonneg]
        rw [hr1_abs] at htri
        have h := add_le_add_right (-C.r1) htri
        rw [add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at h
        exact h
      have hlu : R - C.r1 < R + C.r1 := by
        rw [sub_eq_add_neg]
        have hneg : -C.r1 < 0 := by
          rw [← sub_pos, zero_sub, neg_neg]; exact C.r1_pos
        exact add_lt_add_left R (lt_trans hneg C.r1_pos)
      have hQl_eq : A * ((R - C.r1) * (R - C.r1)) + B * (R - C.r1) + C0 =
          ofNat K 4 * R * C.r1 * ((R - C.r1) * (R - C.r1)) := by
        have h42 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
        have hC0_fact : C0 = (-(R + C.r1)) * (R - C.r1) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) := by
          show (C.r1 * C.r1 - R * R) * _ = _
          congr 1
          rw [neg_mul, mul_sub, right_distrib, right_distrib, mul_comm C.r1 R,
              sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg]
          calc C.r1 * C.r1 + -(R * R)
              = (R * C.r1 + -(R * C.r1)) + C.r1 * C.r1 + -(R * R) := by rw [add_neg_cancel', zero_add']
            _ = -(R * R) + -(R * C.r1) + (R * C.r1 + C.r1 * C.r1) := by ac_rfl
        rw [hC0_fact]
        have hlhs : A * ((R - C.r1) * (R - C.r1)) + B * (R - C.r1) +
            (-(R + C.r1)) * (R - C.r1) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) =
            (R - C.r1) * (A * (R - C.r1) + B +
              (-(R + C.r1)) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))) := by
          rw [left_distrib (R - C.r1), left_distrib (R - C.r1)]
          congr 1
          · congr 1 <;> ac_rfl
          · ac_rfl
        have hrhs : ofNat K 4 * R * C.r1 * ((R - C.r1) * (R - C.r1)) =
            (R - C.r1) * (ofNat K 4 * R * C.r1 * (R - C.r1)) := by ac_rfl
        rw [hlhs, hrhs]
        congr 1
        let P := R * R * (C.r1 - 1)
        let Q := ofNat K 2 * (C.r1 * C.r1)
        change (P - Q) * (R - C.r1) + B + (-(R + C.r1)) * (P + Q) = _
        rw [sub_mul, mul_sub, mul_sub, neg_mul, right_distrib, left_distrib, left_distrib,
            neg_add, neg_add, neg_add,
            sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have cP : P * R + -(R * P) = 0 := by rw [mul_comm P R, add_neg_cancel']
        have cQ : Q * C.r1 + -(C.r1 * Q) = 0 := by rw [mul_comm Q C.r1, add_neg_cancel']
        calc P * R + -(P * C.r1) + (-(Q * R) + Q * C.r1) + B +
              (-(R * P) + -(R * Q) + (-(C.r1 * P) + -(C.r1 * Q)))
            = (P * R + -(R * P)) + (Q * C.r1 + -(C.r1 * Q)) +
              (B + (-(P * C.r1) + -(C.r1 * P)) + (-(Q * R) + -(R * Q))) := by ac_rfl
          _ = B + (-(P * C.r1) + -(C.r1 * P)) + (-(Q * R) + -(R * Q)) := by
              rw [cP, cQ, zero_add', zero_add']
          _ = ofNat K 4 * R * C.r1 * (R - C.r1) := by
              have hBP : B + (-(P * C.r1) + -(C.r1 * P)) = ofNat K 4 * (R * R) * C.r1 := by
                rw [mul_comm C.r1 P, ← neg_add]
                show ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) +
                     -(R * R * (C.r1 - 1) * C.r1 + R * R * (C.r1 - 1) * C.r1) = _
                have h2P : R * R * (C.r1 - 1) * C.r1 + R * R * (C.r1 - 1) * C.r1 =
                    ofNat K 2 * (R * R) * C.r1 * (C.r1 - 1) := by
                  rw [h2eq, right_distrib (1 : K) 1 (R * R), one_mul', right_distrib, right_distrib]
                  ac_rfl
                rw [h2P, left_distrib (ofNat K 2 * (R * R) * C.r1) C.r1 1, mul_one,
                    mul_sub (ofNat K 2 * (R * R) * C.r1) C.r1 1, mul_one,
                    sub_eq_add_neg, neg_add, neg_neg]
                have hc : ofNat K 2 * (R * R) * C.r1 * C.r1 + -(ofNat K 2 * (R * R) * C.r1 * C.r1) = 0 :=
                  add_neg_cancel' _
                calc ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 +
                      (-(ofNat K 2 * (R * R) * C.r1 * C.r1) + ofNat K 2 * (R * R) * C.r1)
                    = (ofNat K 2 * (R * R) * C.r1 * C.r1 + -(ofNat K 2 * (R * R) * C.r1 * C.r1)) +
                      (ofNat K 2 * (R * R) * C.r1 + ofNat K 2 * (R * R) * C.r1) := by ac_rfl
                  _ = ofNat K 2 * (R * R) * C.r1 + ofNat K 2 * (R * R) * C.r1 := by rw [hc, zero_add']
                  _ = ofNat K 4 * (R * R) * C.r1 := by
                      have h2add : ∀ t : K, ofNat K 2 * t + ofNat K 2 * t = ofNat K 4 * t := by
                        intro t
                        rw [← right_distrib, ← ofNat_add]
                      calc ofNat K 2 * (R * R) * C.r1 + ofNat K 2 * (R * R) * C.r1
                          = ofNat K 2 * ((R * R) * C.r1) + ofNat K 2 * ((R * R) * C.r1) := by congr 1 <;> ac_rfl
                        _ = ofNat K 4 * ((R * R) * C.r1) := h2add _
                        _ = ofNat K 4 * (R * R) * C.r1 := by ac_rfl
              have hQQ : -(Q * R) + -(R * Q) = -(ofNat K 4 * R * (C.r1 * C.r1)) := by
                rw [mul_comm R Q, ← neg_add]
                congr 1
                have h2add : ∀ t : K, ofNat K 2 * t + ofNat K 2 * t = ofNat K 4 * t := by
                  intro t
                  rw [← right_distrib, ← ofNat_add]
                show ofNat K 2 * (C.r1 * C.r1) * R + ofNat K 2 * (C.r1 * C.r1) * R = _
                calc ofNat K 2 * (C.r1 * C.r1) * R + ofNat K 2 * (C.r1 * C.r1) * R
                    = ofNat K 2 * (R * (C.r1 * C.r1)) + ofNat K 2 * (R * (C.r1 * C.r1)) := by congr 1 <;> ac_rfl
                  _ = ofNat K 4 * (R * (C.r1 * C.r1)) := h2add _
                  _ = ofNat K 4 * R * (C.r1 * C.r1) := by ac_rfl
              rw [hBP, hQQ, mul_sub, sub_eq_add_neg]
              congr 1; · ac_rfl
              · congr 1; ac_rfl
      have hQl_nn : (0 : K) ≤ A * ((R - C.r1) * (R - C.r1)) + B * (R - C.r1) + C0 := by
        rw [hQl_eq]
        exact mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 4) (le_of_lt hR_pos)) C.r1_nonneg)
          (sq_nonneg _)
      exact quad_nonneg_on_interval hl_nn hld hu_ge hlu hB_nn hQl_nn hQu_nn
    · have hRlt : R < C.r1 := lt_of_not_le hRr
      have hl_nn : (0 : K) ≤ C.r1 - R := le_of_lt (sub_pos.mpr hRlt)
      have hld : C.r1 - R ≤ d := by
        have htri := absC_tri (C.u k + ofReal C.r1) (-C.u k)
        have hsum_r : (C.u k + ofReal C.r1) + (-C.u k) = ofReal C.r1 := by
          apply Cx.ext
          · change (C.u k).re + C.r1 + -(C.u k).re = C.r1
            rw [add_comm (C.u k).re C.r1, add_assoc, add_neg_cancel', add_zero]
          · change (C.u k).im + 0 + -(C.u k).im = 0
            rw [add_zero, add_neg_cancel']
        rw [hsum_r, C.absC_u_add_r1 k, absC_neg] at htri
        have hr1_abs : absC (ofReal C.r1) = C.r1 := by
          unfold absC normSq
          change sqrt (C.r1 * C.r1 + 0 * 0) = C.r1
          rw [mul_zero, add_zero, sqrt_mul_self C.r1_nonneg]
        rw [hr1_abs] at htri
        have h := add_le_add_right (-R) htri
        rw [add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at h
        exact h
      have hlu : C.r1 - R < R + C.r1 := by
        rw [sub_eq_add_neg, add_comm R C.r1]
        have hneg : -R < 0 := by
          rw [← sub_pos, zero_sub, neg_neg]; exact hR_pos
        exact add_lt_add_left C.r1 (lt_trans hneg hR_pos)
      have hQl_eq : A * ((C.r1 - R) * (C.r1 - R)) + B * (C.r1 - R) + C0 =
          ofNat K 4 * R * (C.r1 * C.r1) * (C.r1 - R) * (R + 1) := by
        have h42 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
        have hC0_fact : C0 = (R + C.r1) * (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) := by
          show (C.r1 * C.r1 - R * R) * _ = _
          congr 1
          rw [mul_sub, right_distrib, right_distrib, mul_comm C.r1 R,
              sub_eq_add_neg, sub_eq_add_neg, neg_add]
          calc C.r1 * C.r1 + -(R * R)
              = (R * C.r1 + -(R * C.r1)) + C.r1 * C.r1 + -(R * R) := by rw [add_neg_cancel', zero_add']
            _ = R * C.r1 + C.r1 * C.r1 + (-(R * R) + -(R * C.r1)) := by ac_rfl
        rw [hC0_fact]
        have hlhs : A * ((C.r1 - R) * (C.r1 - R)) + B * (C.r1 - R) +
            (R + C.r1) * (C.r1 - R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1)) =
            (C.r1 - R) * (A * (C.r1 - R) + B +
              (R + C.r1) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))) := by
          rw [left_distrib (C.r1 - R), left_distrib (C.r1 - R)]
          congr 1
          · congr 1 <;> ac_rfl
          · ac_rfl
        have hrhs : ofNat K 4 * R * (C.r1 * C.r1) * (C.r1 - R) * (R + 1) =
            (C.r1 - R) * (ofNat K 4 * R * (C.r1 * C.r1) * (R + 1)) := by ac_rfl
        rw [hlhs, hrhs]
        congr 1
        let P := R * R * (C.r1 - 1)
        let Q := ofNat K 2 * (C.r1 * C.r1)
        change (P - Q) * (C.r1 - R) + B + (R + C.r1) * (P + Q) = _
        rw [sub_mul, mul_sub, mul_sub, right_distrib, left_distrib, left_distrib,
            sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        have cP : -(P * R) + R * P = 0 := by rw [mul_comm P R, neg_add_cancel]
        have cQ : -(Q * C.r1) + C.r1 * Q = 0 := by rw [mul_comm Q C.r1, neg_add_cancel]
        calc P * C.r1 + -(P * R) + (-(Q * C.r1) + Q * R) + B +
              (R * P + R * Q + (C.r1 * P + C.r1 * Q))
            = (-(P * R) + R * P) + (-(Q * C.r1) + C.r1 * Q) +
              (B + (P * C.r1 + C.r1 * P) + (Q * R + R * Q)) := by ac_rfl
          _ = B + (P * C.r1 + C.r1 * P) + (Q * R + R * Q) := by
              rw [cP, cQ, zero_add', zero_add']
          _ = ofNat K 4 * R * (C.r1 * C.r1) * (R + 1) := by
              have hBP : B + (P * C.r1 + C.r1 * P) = ofNat K 4 * (R * R) * (C.r1 * C.r1) := by
                rw [mul_comm C.r1 P]
                show ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) +
                     (R * R * (C.r1 - 1) * C.r1 + R * R * (C.r1 - 1) * C.r1) = _
                have h2P : R * R * (C.r1 - 1) * C.r1 + R * R * (C.r1 - 1) * C.r1 =
                    ofNat K 2 * (R * R) * C.r1 * (C.r1 - 1) := by
                  rw [h2eq, right_distrib (1 : K) 1 (R * R), one_mul', right_distrib, right_distrib]
                  ac_rfl
                rw [h2P, left_distrib (ofNat K 2 * (R * R) * C.r1) C.r1 1, mul_one,
                    mul_sub (ofNat K 2 * (R * R) * C.r1) C.r1 1, mul_one, sub_eq_add_neg]
                have hc : ofNat K 2 * (R * R) * C.r1 + -(ofNat K 2 * (R * R) * C.r1) = 0 :=
                  add_neg_cancel' _
                calc ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 +
                      (ofNat K 2 * (R * R) * C.r1 * C.r1 + -(ofNat K 2 * (R * R) * C.r1))
                    = (ofNat K 2 * (R * R) * C.r1 + -(ofNat K 2 * (R * R) * C.r1)) +
                      (ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 * C.r1) := by ac_rfl
                  _ = ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 * C.r1 := by rw [hc, zero_add']
                  _ = ofNat K 4 * (R * R) * (C.r1 * C.r1) := by
                      have h2add : ∀ t : K, ofNat K 2 * t + ofNat K 2 * t = ofNat K 4 * t := by
                        intro t
                        rw [← right_distrib, ← ofNat_add]
                      calc ofNat K 2 * (R * R) * C.r1 * C.r1 + ofNat K 2 * (R * R) * C.r1 * C.r1
                          = ofNat K 2 * ((R * R) * (C.r1 * C.r1)) + ofNat K 2 * ((R * R) * (C.r1 * C.r1)) := by
                              congr 1 <;> ac_rfl
                        _ = ofNat K 4 * ((R * R) * (C.r1 * C.r1)) := h2add _
                        _ = ofNat K 4 * (R * R) * (C.r1 * C.r1) := by ac_rfl
              have hQQ : Q * R + R * Q = ofNat K 4 * R * (C.r1 * C.r1) := by
                rw [mul_comm R Q]
                have h2add : ∀ t : K, ofNat K 2 * t + ofNat K 2 * t = ofNat K 4 * t := by
                  intro t
                  rw [← right_distrib, ← ofNat_add]
                show ofNat K 2 * (C.r1 * C.r1) * R + ofNat K 2 * (C.r1 * C.r1) * R = _
                calc ofNat K 2 * (C.r1 * C.r1) * R + ofNat K 2 * (C.r1 * C.r1) * R
                    = ofNat K 2 * (R * (C.r1 * C.r1)) + ofNat K 2 * (R * (C.r1 * C.r1)) := by congr 1 <;> ac_rfl
                  _ = ofNat K 4 * (R * (C.r1 * C.r1)) := h2add _
                  _ = ofNat K 4 * R * (C.r1 * C.r1) := by ac_rfl
              rw [hBP, hQQ, left_distrib, mul_one]
              congr 1; ac_rfl
      have hQl_nn : (0 : K) ≤ A * ((C.r1 - R) * (C.r1 - R)) + B * (C.r1 - R) + C0 := by
        rw [hQl_eq]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 4) (le_of_lt hR_pos))
          (sq_nonneg C.r1)) hl_nn) (add_nonneg (le_of_lt hR_pos) zero_le_one)
      exact quad_nonneg_on_interval hl_nn hld hu_ge hlu hB_nn hQl_nn hQu_nn
  rw [C.Xk_eq k, hR2_eq]
  change ((C.r1 - 1) / (ofNat K 2 * C.r1)) * (1 - C.r1 + x) ≤
         C.r1 * x / (R * R) + ((C.r1 + 1) / (ofNat K 2 * C.r1)) * (d - 1)
  have hid : (C.r1 * x / (R * R) + (C.r1 + 1) / (ofNat K 2 * C.r1) * (d - 1) -
      (C.r1 - 1) / (ofNat K 2 * C.r1) * (1 - C.r1 + x)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R)) =
      A * (d * d) + B * d + C0 := by
    have h42 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
    have h2r1_ne : ofNat K 2 * C.r1 ≠ 0 := ne_of_gt (mul_pos h2pos C.r1_pos)
    have hR2_ne : R * R ≠ 0 := ne_of_gt (mul_pos hR_pos hR_pos)
    have hT1 : (C.r1 * x / (R * R)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R)) =
        ofNat K 2 * (C.r1 * C.r1) * (ofNat K 2 * C.r1 * x) := by
      calc (C.r1 * x / (R * R)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R))
          = (ofNat K 2 * ofNat K 2 * (C.r1 * C.r1)) * ((C.r1 * x / (R * R)) * (R * R)) := by rw [h42]; ac_rfl
        _ = (ofNat K 2 * ofNat K 2 * (C.r1 * C.r1)) * (C.r1 * x) := by rw [div_mul_cancel hR2_ne]
        _ = ofNat K 2 * (C.r1 * C.r1) * (ofNat K 2 * C.r1 * x) := by ac_rfl
    have hT2 : ((C.r1 + 1) / (ofNat K 2 * C.r1) * (d - 1)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R)) =
        ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * (d - 1) := by
      calc ((C.r1 + 1) / (ofNat K 2 * C.r1) * (d - 1)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R))
          = (((C.r1 + 1) / (ofNat K 2 * C.r1)) * (ofNat K 2 * C.r1)) *
            (ofNat K 2 * C.r1 * (R * R) * (d - 1)) := by rw [h42]; ac_rfl
        _ = (C.r1 + 1) * (ofNat K 2 * C.r1 * (R * R) * (d - 1)) := by rw [div_mul_cancel h2r1_ne]
        _ = ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * (d - 1) := by ac_rfl
    have hT3 : ((C.r1 - 1) / (ofNat K 2 * C.r1) * (1 - C.r1 + x)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R)) =
        R * R * (C.r1 - 1) * (ofNat K 2 * C.r1 * (1 - C.r1) + ofNat K 2 * C.r1 * x) := by
      calc ((C.r1 - 1) / (ofNat K 2 * C.r1) * (1 - C.r1 + x)) * (ofNat K 4 * (C.r1 * C.r1) * (R * R))
          = (((C.r1 - 1) / (ofNat K 2 * C.r1)) * (ofNat K 2 * C.r1)) *
            (R * R * (ofNat K 2 * C.r1 * (1 - C.r1 + x))) := by rw [h42]; ac_rfl
        _ = (C.r1 - 1) * (R * R * (ofNat K 2 * C.r1 * (1 - C.r1 + x))) := by rw [div_mul_cancel h2r1_ne]
        _ = R * R * (C.r1 - 1) * (ofNat K 2 * C.r1 * (1 - C.r1) + ofNat K 2 * C.r1 * x) := by
            rw [left_distrib (ofNat K 2 * C.r1)]; ac_rfl
    rw [sub_mul, right_distrib, hT1, hT2, hT3, hloc]
    show _ = (R * R * (C.r1 - 1) - ofNat K 2 * (C.r1 * C.r1)) * (d * d) +
             ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * d +
             (C.r1 * C.r1 - R * R) * (R * R * (C.r1 - 1) + ofNat K 2 * (C.r1 * C.r1))
    rw [sub_mul (R * R * (C.r1 - 1)) (ofNat K 2 * (C.r1 * C.r1)) (d * d),
        sub_mul (C.r1 * C.r1) (R * R),
        left_distrib (C.r1 * C.r1), left_distrib (R * R),
        mul_sub (ofNat K 2 * (C.r1 * C.r1)) (R * R + C.r1 * C.r1) (d * d),
        left_distrib (ofNat K 2 * (C.r1 * C.r1)) (R * R) (C.r1 * C.r1),
        mul_sub (ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1)) d 1, mul_one,
        left_distrib (R * R * (C.r1 - 1)),
        mul_sub (R * R * (C.r1 - 1)) (R * R + C.r1 * C.r1) (d * d),
        left_distrib (R * R * (C.r1 - 1)) (R * R) (C.r1 * C.r1)]
    have hmid :
        -(ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1)) +
        -(R * R * (C.r1 - 1) * (ofNat K 2 * C.r1 * (1 - C.r1))) +
        ofNat K 2 * (C.r1 * C.r1) * (R * R) +
        -(R * R * (C.r1 - 1) * (C.r1 * C.r1)) =
        C.r1 * C.r1 * (R * R * (C.r1 - 1)) + -(R * R * (ofNat K 2 * (C.r1 * C.r1))) := by
      have hfactor : ∀ (X : K),
          X * (-(ofNat K 2 * (C.r1 + 1)) + -(ofNat K 2 * (C.r1 - 1) * (1 - C.r1)) +
               ofNat K 2 * C.r1 + -((C.r1 - 1) * C.r1)) =
          X * (C.r1 * (C.r1 - 1) + -(ofNat K 2 * C.r1)) := by
        intro X; congr 1
        rw [h2eq, right_distrib (1 : K) 1 (C.r1 + 1), one_mul',
            right_distrib (1 : K) 1 (C.r1 - 1), one_mul',
            right_distrib (C.r1 - 1) (C.r1 - 1) (1 - C.r1),
            right_distrib (1 : K) 1 C.r1, one_mul',
            sub_mul C.r1 1 (1 - C.r1), one_mul', mul_sub C.r1 1 C.r1, mul_one,
            sub_mul C.r1 1 C.r1, one_mul', mul_sub C.r1 C.r1 1, mul_one,
            ]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        have c1 : -(1 : K) + -(1 : K) + (1 + 1) = 0 := by
          calc -(1 : K) + -(1 : K) + (1 + 1) = (-(1 : K) + 1) + (-(1 : K) + 1) := by ac_rfl
            _ = 0 := by rw [neg_add_cancel, add_zero]
        have c2 : C.r1 * C.r1 + -(C.r1 * C.r1) = 0 := add_neg_cancel' _
        have c3 : -(C.r1) + C.r1 = 0 := neg_add_cancel _
        calc -C.r1 + -(1 : K) + (-C.r1 + -(1 : K)) +
              ((-C.r1 + C.r1 * C.r1 + (1 + -C.r1)) + (-C.r1 + C.r1 * C.r1 + (1 + -C.r1))) +
              (C.r1 + C.r1) + (-(C.r1 * C.r1) + C.r1)
            = (-(1 : K) + -(1 : K) + (1 + 1)) + (C.r1 * C.r1 + -(C.r1 * C.r1)) +
              ((-C.r1 + C.r1) + (-C.r1 + C.r1) + (-C.r1 + C.r1)) +
              (C.r1 * C.r1 + -C.r1 + (-C.r1 + -C.r1)) := by ac_rfl
          _ = C.r1 * C.r1 + -C.r1 + (-C.r1 + -C.r1) := by
              rw [c1, c2, c3, zero_add', zero_add', add_zero, zero_add']
      have hX := hfactor (R * R * C.r1)
      rw [left_distrib (R * R * C.r1), left_distrib (R * R * C.r1),
          left_distrib (R * R * C.r1), left_distrib (R * R * C.r1)] at hX
      have e1 : R * R * C.r1 * -(ofNat K 2 * (C.r1 + 1)) = -(ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1)) := by
        rw [mul_neg]; congr 1; ac_rfl
      have e2 : R * R * C.r1 * -(ofNat K 2 * (C.r1 - 1) * (1 - C.r1)) =
          -(R * R * (C.r1 - 1) * (ofNat K 2 * C.r1 * (1 - C.r1))) := by
        rw [mul_neg]; congr 1; ac_rfl
      have e3 : R * R * C.r1 * (ofNat K 2 * C.r1) = ofNat K 2 * (C.r1 * C.r1) * (R * R) := by ac_rfl
      have e4 : R * R * C.r1 * -((C.r1 - 1) * C.r1) = -(R * R * (C.r1 - 1) * (C.r1 * C.r1)) := by
        rw [mul_neg]; congr 1; ac_rfl
      have e5 : R * R * C.r1 * (C.r1 * (C.r1 - 1)) = C.r1 * C.r1 * (R * R * (C.r1 - 1)) := by ac_rfl
      have e6 : R * R * C.r1 * -(ofNat K 2 * C.r1) = -(R * R * (ofNat K 2 * (C.r1 * C.r1))) := by
        rw [mul_neg]; congr 1; ac_rfl
      rw [e1, e2, e3, e4, e5, e6] at hX
      exact hX
    let s1 := C.r1 - 1
    let s2 := 1 - C.r1
    change ofNat K 2 * (C.r1 * C.r1) * (R * R) + ofNat K 2 * (C.r1 * C.r1) * (C.r1 * C.r1) -
      ofNat K 2 * (C.r1 * C.r1) * (d * d) +
      (ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * d - ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1)) -
      (R * R * s1 * (ofNat K 2 * C.r1 * s2) +
        (R * R * s1 * (R * R) + R * R * s1 * (C.r1 * C.r1) - R * R * s1 * (d * d))) =
      R * R * s1 * (d * d) - ofNat K 2 * (C.r1 * C.r1) * (d * d) +
      ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * d +
      (C.r1 * C.r1 * (R * R * s1) + C.r1 * C.r1 * (ofNat K 2 * (C.r1 * C.r1)) -
        (R * R * (R * R * s1) + R * R * (ofNat K 2 * (C.r1 * C.r1))))
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_add, neg_add, neg_neg]
    have e_r4 : ofNat K 2 * (C.r1 * C.r1) * (C.r1 * C.r1) = C.r1 * C.r1 * (ofNat K 2 * (C.r1 * C.r1)) := by ac_rfl
    have e_R4 : R * R * (C.r1 - 1) * (R * R) = R * R * (R * R * (C.r1 - 1)) := by ac_rfl
    calc ofNat K 2 * (C.r1 * C.r1) * (R * R) + ofNat K 2 * (C.r1 * C.r1) * (C.r1 * C.r1) +
          -(ofNat K 2 * (C.r1 * C.r1) * (d * d)) +
          (ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * d + -(ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1))) +
          (-(R * R * (C.r1 - 1) * (ofNat K 2 * C.r1 * (1 - C.r1))) +
            (-(R * R * (C.r1 - 1) * (R * R)) + -(R * R * (C.r1 - 1) * (C.r1 * C.r1)) +
              R * R * (C.r1 - 1) * (d * d)))
        = (R * R * (C.r1 - 1) * (d * d) + -(ofNat K 2 * (C.r1 * C.r1) * (d * d))) +
          ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * d +
          (ofNat K 2 * (C.r1 * C.r1) * (C.r1 * C.r1) + -(R * R * (C.r1 - 1) * (R * R)) +
            (-(ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1)) +
             -(R * R * (C.r1 - 1) * (ofNat K 2 * C.r1 * (1 - C.r1))) +
             ofNat K 2 * (C.r1 * C.r1) * (R * R) +
             -(R * R * (C.r1 - 1) * (C.r1 * C.r1)))) := by ac_rfl
      _ = (R * R * (C.r1 - 1) * (d * d) + -(ofNat K 2 * (C.r1 * C.r1) * (d * d))) +
          ofNat K 2 * (R * R) * C.r1 * (C.r1 + 1) * d +
          (C.r1 * C.r1 * (R * R * (C.r1 - 1)) + C.r1 * C.r1 * (ofNat K 2 * (C.r1 * C.r1)) +
            (-(R * R * (R * R * (C.r1 - 1))) + -(R * R * (ofNat K 2 * (C.r1 * C.r1))))) := by
          rw [hmid, e_r4, e_R4]; ac_rfl
  rw [← hid] at hQd_nn
  have hdiv := div_nonneg hQd_nn hden_pos
  rw [mul_div_cancel (ne_of_gt hden_pos)] at hdiv
  exact sub_nonneg.mp hdiv

/-- **Theorem 16c-Corollary**: For every `NormConfig K m` (unconditionally for all `r₁ > 0`),
    `Re(c μ) ≥ ((r₁ - 1) / (2 r₁)) ε_b`. -/
theorem thm16c_cor_re_cmu_lower :
    ((C.r1 - 1) / (ofNat K 2 * C.r1)) * C.epsB ≤ (C.cDiff * C.mu).re := by
  have h2r1_pos : (0 : K) < ofNat K 2 * C.r1 := mul_pos (ofNat_pos (by omega)) C.r1_pos
  have hsum := fsum_le_fsum C.thm16c_cor_pointwise
  rw [fsum_mul_left, C.fsum_epsB_term, fsum_add, C.fsum_Xk, fsum_mul_left,
      fsum_sub, fsum_const, mul_one] at hsum
  have hle : fsum m (fun k => absC (C.zeta k - C.b)) - C.mK ≤ 0 := by
    have := add_le_add_right (-C.mK) C.hL1_zeta
    rw [add_neg_cancel', ← sub_eq_add_neg] at this
    exact this
  have hneg : ((C.r1 + 1) / (ofNat K 2 * C.r1)) *
      (fsum m (fun k => absC (C.zeta k - C.b)) - C.mK) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hle
      (div_nonneg (add_nonneg C.r1_nonneg zero_le_one) h2r1_pos)
    rw [mul_zero] at this
    exact this
  have hR : C.mK * (C.cDiff * C.mu).re +
      ((C.r1 + 1) / (ofNat K 2 * C.r1)) *
        (fsum m (fun k => absC (C.zeta k - C.b)) - C.mK) ≤
      C.mK * (C.cDiff * C.mu).re := by
    have := add_le_add_left (C.mK * (C.cDiff * C.mu).re) hneg
    rw [add_zero] at this
    exact this
  have hcomb := le_trans hsum hR
  have hl : ((C.r1 - 1) / (ofNat K 2 * C.r1)) * (C.mK * C.epsB) =
      C.mK * (((C.r1 - 1) / (ofNat K 2 * C.r1)) * C.epsB) := by ac_rfl
  rw [hl] at hcomb
  have hdiv := div_le_div_of_nonneg_right hcomb C.mK_pos
  rw [mul_comm C.mK, mul_div_cancel C.mK_ne_zero, mul_comm C.mK, mul_div_cancel C.mK_ne_zero] at hdiv
  exact hdiv

/-! ## Theorem 27 (Regime III, `r₁ ≥ 40`) & Theorem 49 Algebraic Core -/

/-- Theorem 27 (`r₁ ≥ 40`): `s ≤ 42 / 1600`. -/
theorem thm27_s_le (hr40 : ofNat K 40 ≤ C.r1) :
    C.s ≤ ofNat K 42 / ofNat K 1600 := by
  have hs := C.lemma21d_s_le
  have h1600 : (0 : K) < ofNat K 1600 := ofNat_pos (by omega)
  have h2eq : (1 + 1 : K) = ofNat K 2 := by simp [ofNat, zero_add']
  have hstep : (C.r1 + (1 + 1)) / (C.r1 * C.r1) ≤ ofNat K 42 / ofNat K 1600 := by
    rw [h2eq, div_le_div_iff_pos (mul_pos C.r1_pos C.r1_pos) h1600]
    have hdiff : ofNat K 42 * (C.r1 * C.r1) - (C.r1 + ofNat K 2) * ofNat K 1600 =
        (C.r1 - ofNat K 40) * (ofNat K 42 * C.r1 + ofNat K 80) := by
      have h1 : ofNat K 40 * ofNat K 42 = ofNat K 1680 := by rw [← ofNat_mul]
      have h2 : ofNat K 40 * ofNat K 80 = ofNat K 3200 := by rw [← ofNat_mul]
      have h3 : ofNat K 2 * ofNat K 1600 = ofNat K 3200 := by rw [← ofNat_mul]
      have h4 : ofNat K 1600 + ofNat K 80 = ofNat K 1680 := by rw [← ofNat_add]
      rw [right_distrib, h3, sub_mul, left_distrib, left_distrib,
          ← mul_assoc (ofNat K 40) (ofNat K 42), h1, h2, ← h4,
          right_distrib (ofNat K 1600) (ofNat K 80) C.r1,
          sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_add, neg_add]
      have hc : C.r1 * ofNat K 80 + -(ofNat K 80 * C.r1) = 0 := by
        rw [mul_comm C.r1, add_neg_cancel']
      calc ofNat K 42 * (C.r1 * C.r1) + (-(C.r1 * ofNat K 1600) + -ofNat K 3200)
          = (C.r1 * ofNat K 80 + -(ofNat K 80 * C.r1)) +
            (ofNat K 42 * (C.r1 * C.r1) + (-(C.r1 * ofNat K 1600) + -ofNat K 3200)) := by
            rw [hc, zero_add']
        _ = C.r1 * (ofNat K 42 * C.r1) + C.r1 * ofNat K 80 +
            (-(ofNat K 1600 * C.r1) + -(ofNat K 80 * C.r1) + -ofNat K 3200) := by ac_rfl
    have hnn : (0 : K) ≤ ofNat K 42 * (C.r1 * C.r1) - (C.r1 + ofNat K 2) * ofNat K 1600 := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hr40)
        (add_nonneg (mul_nonneg (ofNat_nonneg 42) C.r1_nonneg) (ofNat_nonneg 80))
    exact sub_nonneg.mp hnn
  exact le_trans hs hstep

/-- Theorem 27 (`r₁ ≥ 40`): `Re(c μ) ≥ (39/80) ε_b` (direct from Theorem 16c-Corollary). -/
theorem thm27_re_cmu_ge (hr40 : ofNat K 40 ≤ C.r1) :
    (ofNat K 39 / ofNat K 80) * C.epsB ≤ (C.cDiff * C.mu).re := by
  have h16c := C.thm16c_cor_re_cmu_lower
  have h80 : (0 : K) < ofNat K 80 := ofNat_pos (by omega)
  have h2r1 : (0 : K) < ofNat K 2 * C.r1 := mul_pos (ofNat_pos (by omega)) C.r1_pos
  have hcoeff : ofNat K 39 / ofNat K 80 ≤ (C.r1 - 1) / (ofNat K 2 * C.r1) := by
    rw [div_le_div_iff_pos h80 h2r1]
    have hdiff : (C.r1 - 1) * ofNat K 80 - ofNat K 39 * (ofNat K 2 * C.r1) =
        ofNat K 2 * (C.r1 - ofNat K 40) := by
      have h78 : ofNat K 39 * ofNat K 2 = ofNat K 78 := by rw [← ofNat_mul]
      have h80_split : ofNat K 78 + ofNat K 2 = ofNat K 80 := by rw [← ofNat_add]
      have h240 : ofNat K 2 * ofNat K 40 = ofNat K 80 := by rw [← ofNat_mul]
      have h80r : C.r1 * ofNat K 80 = C.r1 * ofNat K 78 + C.r1 * ofNat K 2 := by
        rw [← h80_split, left_distrib]
      rw [sub_mul, one_mul', ← mul_assoc (ofNat K 39), h78, mul_sub, h240,
          h80r, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      have hc : C.r1 * ofNat K 78 + -(ofNat K 78 * C.r1) = 0 := by
        rw [mul_comm C.r1, add_neg_cancel']
      calc C.r1 * ofNat K 78 + C.r1 * ofNat K 2 + -ofNat K 80 + -(ofNat K 78 * C.r1)
          = (C.r1 * ofNat K 78 + -(ofNat K 78 * C.r1)) + (ofNat K 2 * C.r1 + -ofNat K 80) := by ac_rfl
        _ = ofNat K 2 * C.r1 + -ofNat K 80 := by rw [hc, zero_add']
    have hnn : (0 : K) ≤ (C.r1 - 1) * ofNat K 80 - ofNat K 39 * (ofNat K 2 * C.r1) := by
      rw [hdiff]
      exact mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hr40)
    exact sub_nonneg.mp hnn
  exact le_trans (mul_le_mul_of_nonneg_right hcoeff C.epsB_nonneg) h16c

/-- Theorem 27 (`r₁ ≥ 40`): `c_G = 1 - 16 / (3 r₁) ≥ 13/15 > 1/4`. -/
theorem thm27_cG_ge (hr40 : ofNat K 40 ≤ C.r1) :
    ofNat K 13 / ofNat K 15 ≤ 1 - ofNat K 16 / (ofNat K 3 * C.r1) := by
  have h15 : (0 : K) < ofNat K 15 := ofNat_pos (by omega)
  have h3r1 : (0 : K) < ofNat K 3 * C.r1 := mul_pos (ofNat_pos (by omega)) C.r1_pos
  have h120 : ofNat K 120 ≤ ofNat K 3 * C.r1 := by
    have h := mul_le_mul_of_nonneg_left hr40 (ofNat_nonneg 3)
    rw [← ofNat_mul] at h
    exact h
  have hfrac : ofNat K 16 / (ofNat K 3 * C.r1) ≤ ofNat K 2 / ofNat K 15 := by
    rw [div_le_div_iff_pos h3r1 h15]
    have h := mul_le_mul_of_nonneg_left h120 (ofNat_nonneg 2)
    rw [← ofNat_mul] at h
    have h1615 : ofNat K 16 * ofNat K 15 = ofNat K 240 := by rw [← ofNat_mul]
    rw [h1615]
    exact h
  have h1eq : (1 : K) - ofNat K 2 / ofNat K 15 = ofNat K 13 / ofNat K 15 := by
    have h1 : (1 : K) = ofNat K 15 / ofNat K 15 := (div_self (ne_of_gt h15)).symm
    rw [h1, ← sub_div, ← ofNat_sub (by omega)]
  rw [← h1eq, sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left 1 (neg_le_neg hfrac)

/-- Theorem 49 error-budget dominance: for `m ≥ 49` and `v ≥ 0`,
    `12 v / m ≤ v / 4` (with strict inequality whenever `v > 0`). -/
theorem thm49_error_budget (hm49 : 49 ≤ m) :
    (ofNat K 12 * C.v) / C.mK ≤ C.v / ofNat K 4 := by
  have h4 : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hm_ge : ofNat K 49 ≤ C.mK := ofNat_le_ofNat hm49
  rw [div_le_div_iff_pos C.mK_pos h4]
  have h48 : ofNat K 48 ≤ C.mK := le_trans (ofNat_le_ofNat (by omega : 48 ≤ 49)) hm_ge
  have hmul : ofNat K 12 * C.v * ofNat K 4 = ofNat K 48 * C.v := by
    have h124 : ofNat K 12 * ofNat K 4 = ofNat K 48 := by rw [← ofNat_mul]
    calc ofNat K 12 * C.v * ofNat K 4 = (ofNat K 12 * ofNat K 4) * C.v := by ac_rfl
      _ = ofNat K 48 * C.v := by rw [h124]
  rw [hmul, mul_comm C.v C.mK]
  exact mul_le_mul_of_nonneg_right h48 C.lemma21d_v_nonneg

end NormConfig

end BorceaP1
