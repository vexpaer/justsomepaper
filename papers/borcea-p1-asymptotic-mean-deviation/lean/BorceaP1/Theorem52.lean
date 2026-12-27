/-
  BorceaP1/Theorem52.lean

  Section 3.2 (Lemma 3.1 / Theorem 52) of "An Explicit Asymptotic Resolution of
  Borcea's p = 1 Mean Deviation Conjecture":
  For `c = a - b`, `w_k = c q_k = X_k + i Y_k`, and `μ₂ = (1/m) ∑ q_k²`:
  1. `thm52_imag_second_moment`:
       `(1/m) ∑ Y_k² ≤ 2 (1 + r₁) Re(c μ) + (1 + r₁) r₁⁴ / (4 (1 - r₁)³)`
  2. `thm52_real_c2_mu2`:
       `Re(c² μ₂) ≥ r₁² s - 4 (1 + r₁) Re(c μ) - (1 + r₁) r₁⁴ / (2 (1 - r₁)³)`
  proved for every `0 < r₁ < 1` in any `OrderedFieldWithSqrt K`.
-/

import BorceaP1.BasicGeometry

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx NormConfig

namespace NormConfig

variable {K : Type} [OrderedFieldWithSqrt K] {m : Nat} (C : NormConfig K m)

/-- Displacement `cDiff = a - b` (denoted `c` in Section 3.2 of the paper), with `|cDiff| = r₁`. -/
def cDiff : Cx K := ofReal C.a - C.b

theorem absC_cDiff : absC C.cDiff = C.r1 := rfl

theorem normSq_cDiff : normSq C.cDiff = C.r1 * C.r1 := (absC_sq C.cDiff).symm

/-- Scaled reciprocals `w_k = cDiff * q_k = (a - b) / (a - ζ_k)`. -/
def wk (k : Fin m) : Cx K := C.cDiff * C.q k

def Xk (k : Fin m) : K := (C.wk k).re
def Yk (k : Fin m) : K := (C.wk k).im

/-- Second reciprocal moment `μ₂ = (1/m) ∑ q_k²`. -/
def mu2 : Cx K := smul (1 / C.mK) (fsumC m (fun k => C.q k * C.q k))

theorem absC_wk_lt_r1 (k : Fin m) : absC (C.wk k) < C.r1 := by
  unfold wk
  rw [absC_mul, C.absC_cDiff]
  calc C.r1 * absC (C.q k) < C.r1 * 1 := mul_lt_mul_of_pos_left (C.absC_q_lt_one k) C.r1_pos
    _ = C.r1 := mul_one _

theorem one_sub_wk_absC_le (k : Fin m) : absC (1 - C.wk k) ≤ absC (C.zeta k - C.b) := by
  have hid : 1 - C.wk k = (C.b - C.zeta k) * C.q k := by
    unfold wk cDiff q
    have hmul : (ofReal C.a - C.zeta k) * Cx.inv (ofReal C.a - C.zeta k) = 1 :=
      mul_inv_cancelC (C.a_sub_zeta_ne_zero k)
    rw [← hmul, ← sub_mulC]
    congr 1
    apply Cx.ext
    · change (C.a - (C.zeta k).re) - (C.a - C.b.re) = C.b.re - (C.zeta k).re
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc C.a + -(C.zeta k).re + (-C.a + C.b.re)
          = (C.a + -C.a) + (C.b.re + -(C.zeta k).re) := by ac_rfl
        _ = C.b.re + -(C.zeta k).re := by rw [add_neg_cancel', zero_add']
    · change (0 - (C.zeta k).im) - (0 - C.b.im) = C.b.im - (C.zeta k).im
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          zero_add', neg_zero, zero_add', add_comm]
  rw [hid, absC_mul]
  have hneg : absC (C.b - C.zeta k) = absC (C.zeta k - C.b) := by
    have h : C.b - C.zeta k = -(C.zeta k - C.b) := by
      apply Cx.ext
      · change C.b.re - (C.zeta k).re = -((C.zeta k).re - C.b.re)
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      · change C.b.im - (C.zeta k).im = -((C.zeta k).im - C.b.im)
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [h, absC_neg]
  rw [hneg]
  calc absC (C.zeta k - C.b) * absC (C.q k)
      ≤ absC (C.zeta k - C.b) * 1 := mul_le_mul_of_nonneg_left (le_of_lt (C.absC_q_lt_one k)) (absC_nonneg _)
    _ = absC (C.zeta k - C.b) := mul_one _

theorem fsum_Xk : fsum m C.Xk = C.mK * (C.cDiff * C.mu).re := by
  have h1 : fsumC m C.wk = smul C.mK (C.cDiff * C.mu) := by
    unfold wk mu
    rw [fsumC_mul_left]
    apply Cx.ext
    · change C.cDiff.re * (fsumC m C.q).re - C.cDiff.im * (fsumC m C.q).im =
             C.mK * (C.cDiff.re * (1 / C.mK * (fsumC m C.q).re) - C.cDiff.im * (1 / C.mK * (fsumC m C.q).im))
      rw [mul_sub]
      congr 1
      · calc C.cDiff.re * (fsumC m C.q).re
            = (C.mK * (1 / C.mK)) * (C.cDiff.re * (fsumC m C.q).re) := by
              rw [mul_comm C.mK, div_mul_cancel C.mK_ne_zero, one_mul']
          _ = C.mK * (C.cDiff.re * (1 / C.mK * (fsumC m C.q).re)) := by ac_rfl
      · calc C.cDiff.im * (fsumC m C.q).im
            = (C.mK * (1 / C.mK)) * (C.cDiff.im * (fsumC m C.q).im) := by
              rw [mul_comm C.mK, div_mul_cancel C.mK_ne_zero, one_mul']
          _ = C.mK * (C.cDiff.im * (1 / C.mK * (fsumC m C.q).im)) := by ac_rfl
    · change C.cDiff.re * (fsumC m C.q).im + C.cDiff.im * (fsumC m C.q).re =
             C.mK * (C.cDiff.re * (1 / C.mK * (fsumC m C.q).im) + C.cDiff.im * (1 / C.mK * (fsumC m C.q).re))
      rw [left_distrib]
      congr 1
      · calc C.cDiff.re * (fsumC m C.q).im
            = (C.mK * (1 / C.mK)) * (C.cDiff.re * (fsumC m C.q).im) := by
              rw [mul_comm C.mK, div_mul_cancel C.mK_ne_zero, one_mul']
          _ = C.mK * (C.cDiff.re * (1 / C.mK * (fsumC m C.q).im)) := by ac_rfl
      · calc C.cDiff.im * (fsumC m C.q).re
            = (C.mK * (1 / C.mK)) * (C.cDiff.im * (fsumC m C.q).re) := by
              rw [mul_comm C.mK, div_mul_cancel C.mK_ne_zero, one_mul']
          _ = C.mK * (C.cDiff.im * (1 / C.mK * (fsumC m C.q).re)) := by ac_rfl
  have hre : fsum m C.Xk = (fsumC m C.wk).re := (fsumC_re m C.wk).symm
  rw [hre, h1]
  rfl

/-- Pointwise lower bound on `|1 - w_k|` for `0 < r₁ < 1` via `sqrt_lower_bound`. -/
theorem thm52_pointwise (hr1 : C.r1 < 1) (k : Fin m) :
    1 - C.Xk k + (C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) -
      pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3) ≤
    absC (1 - C.wk k) := by
  let x := C.Xk k
  let y := C.Yk k
  have h1r_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  have h1pr_pos : (0 : K) < 1 + C.r1 := add_pos zero_lt_one C.r1_pos
  have hx_lt : x < C.r1 := lt_of_le_of_lt (re_le_absC (C.wk k)) (C.absC_wk_lt_r1 k)
  have hnx_lt : -x < C.r1 := lt_of_le_of_lt (neg_re_le_absC (C.wk k)) (C.absC_wk_lt_r1 k)
  have h1mx_ge : 1 - C.r1 ≤ 1 - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg (le_of_lt hx_lt))
  have h1mx_pos : (0 : K) < 1 - x := lt_of_lt_of_le h1r_pos h1mx_ge
  have h1mx_le : 1 - x ≤ 1 + C.r1 := by
    rw [sub_eq_add_neg]
    exact add_le_add_left 1 (le_of_lt hnx_lt)
  have hy2_le : y * y ≤ C.r1 * C.r1 := by
    have h1 : y * y ≤ normSq (C.wk k) := im_sq_le_normSq (C.wk k)
    rw [← absC_sq] at h1
    have hlt := C.absC_wk_lt_r1 k
    have h2 : absC (C.wk k) * absC (C.wk k) ≤ C.r1 * C.r1 :=
      le_trans (mul_le_mul_of_nonneg_left (le_of_lt hlt) (absC_nonneg _))
        (mul_le_mul_of_nonneg_right (le_of_lt hlt) C.r1_nonneg)
    exact le_trans h1 h2
  -- |1 - w_k| = (1 - x) * sqrt(1 + u), where u = y² / (1 - x)² ≥ 0
  let u := (y * y) / ((1 - x) * (1 - x))
  have hu_nn : (0 : K) ≤ u := div_nonneg (sq_nonneg y) (mul_pos h1mx_pos h1mx_pos)
  have habs_eq : absC (1 - C.wk k) = (1 - x) * sqrt (1 + u) := by
    unfold absC normSq
    have hre : (1 - C.wk k).re = 1 - x := rfl
    have him : (1 - C.wk k).im = -y := by
      change 0 - y = -y; exact zero_sub y
    rw [hre, him, neg_mul_neg]
    have hfact : (1 - x) * (1 - x) + y * y = ((1 - x) * (1 - x)) * (1 + u) := by
      rw [left_distrib, mul_one]
      congr 1
      unfold u
      rw [mul_comm ((1 - x) * (1 - x)), div_mul_cancel (ne_of_gt (mul_pos h1mx_pos h1mx_pos))]
    rw [hfact, sqrt_mul (sq_nonneg _) (add_nonneg zero_le_one hu_nn),
        sqrt_mul_self (le_of_lt h1mx_pos)]
  rw [habs_eq]
  have hsq_lb := sqrt_lower_bound hu_nn
  have hmul_lb := mul_le_mul_of_nonneg_left hsq_lb (le_of_lt h1mx_pos)
  -- Simplify (1 - x) * (1 + u/2 - u²/8)
  have h2pos : (0 : K) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have hstep1 : (1 - x) * (1 + u / (1 + 1) - (u * u) / ofNat K 8) =
      1 - x + (y * y) / ((1 + 1) * (1 - x)) -
      ((y * y) * (y * y)) / (ofNat K 8 * pow (1 - x) 3) := by
    rw [mul_sub, left_distrib, mul_one]
    congr 1
    · congr 1
      unfold u
      rw [div_div _ _ _ (ne_of_gt (mul_pos h1mx_pos h1mx_pos)) (ne_of_gt h2pos),
          mul_div_assoc, div_eq_div_iff (ne_of_gt (mul_pos (mul_pos h1mx_pos h1mx_pos) h2pos))
            (ne_of_gt (mul_pos h2pos h1mx_pos))]
      ac_rfl
    · unfold u
      have hpow3 : pow (1 - x) 3 = ((1 - x) * (1 - x)) * (1 - x) := by
        simp only [pow, one_mul']
      rw [hpow3, div_mul_div _ _ _ _ (ne_of_gt (mul_pos h1mx_pos h1mx_pos)) (ne_of_gt (mul_pos h1mx_pos h1mx_pos)),
          div_div _ _ _ (ne_of_gt (mul_pos (mul_pos h1mx_pos h1mx_pos) (mul_pos h1mx_pos h1mx_pos))) (ne_of_gt h8pos),
          mul_div_assoc, div_eq_div_iff
            (ne_of_gt (mul_pos (mul_pos (mul_pos h1mx_pos h1mx_pos) (mul_pos h1mx_pos h1mx_pos)) h8pos))
            (ne_of_gt (mul_pos h8pos (mul_pos (mul_pos h1mx_pos h1mx_pos) h1mx_pos)))]
      ac_rfl
  -- Note: sqrt_lower_bound uses ((1 + 1) * ((1 + 1) * (1 + 1))) or ofNat K 8; match via h8eq
  have hstep1' : 1 - x + (y * y) / ((1 + 1) * (1 - x)) -
      ((y * y) * (y * y)) / (ofNat K 8 * pow (1 - x) 3) ≤ (1 - x) * sqrt (1 + u) := by
    rw [← hstep1]
    have h8match : (1 - x) * (1 + u / (1 + 1) - (u * u) / ofNat K 8) =
        (1 - x) * (1 + u / ofNat K 2 - (u * u) / ofNat K 8) := by
      have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
      rw [h2eq]
    rw [h8match]
    exact hmul_lb
  -- Compare each term with the r₁ bounds
  have hterm_y2 : (y * y) / ((1 + 1) * (1 + C.r1)) ≤ (y * y) / ((1 + 1) * (1 - x)) := by
    exact div_le_div_of_nonneg_left (sq_nonneg y) (mul_pos h2pos h1mx_pos)
      (mul_le_mul_of_nonneg_left h1mx_le (le_of_lt h2pos))
  have hterm_y4 : ((y * y) * (y * y)) / (ofNat K 8 * pow (1 - x) 3) ≤
      pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3) := by
    have hnum : (y * y) * (y * y) ≤ pow C.r1 4 := by
      have hr4 : pow C.r1 4 = (C.r1 * C.r1) * (C.r1 * C.r1) := by
        simp only [pow, one_mul']; ac_rfl
      rw [hr4]
      exact le_trans (mul_le_mul_of_nonneg_left hy2_le (sq_nonneg y))
        (mul_le_mul_of_nonneg_right hy2_le (sq_nonneg C.r1))
    have hden : ofNat K 8 * pow (1 - C.r1) 3 ≤ ofNat K 8 * pow (1 - x) 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow (le_of_lt h1r_pos) h1mx_ge 3) (le_of_lt h8pos)
    have h1 := div_le_div_of_nonneg_right hnum (mul_pos h8pos (pow_pos h1mx_pos 3))
    have h2 := div_le_div_of_nonneg_left (pow_nonneg C.r1_nonneg 4)
      (mul_pos h8pos (pow_pos h1r_pos 3)) hden
    exact le_trans h1 h2
  have hcomb : 1 - x + (y * y) / ((1 + 1) * (1 + C.r1)) - pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3) ≤
      1 - x + (y * y) / ((1 + 1) * (1 - x)) - ((y * y) * (y * y)) / (ofNat K 8 * pow (1 - x) 3) := by
    have h1 := add_le_add (add_le_add_left (1 - x) hterm_y2) (neg_le_neg hterm_y4)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
    exact h1
  exact le_trans hcomb hstep1'

/-- **Theorem 52 (Part 1 — Imaginary Second Moment Bound)**:
    For every `0 < r₁ < 1`,
    `(1/m) ∑ Y_k² ≤ 2 (1 + r₁) Re(c μ) + (1 + r₁) r₁⁴ / (4 (1 - r₁)³)`. -/
theorem thm52_imag_second_moment (hr1 : C.r1 < 1) :
    fsum m (fun k => C.Yk k * C.Yk k) / C.mK ≤
    (1 + 1) * (1 + C.r1) * (C.cDiff * C.mu).re +
      ((1 + C.r1) * pow C.r1 4) / (ofNat K 4 * pow (1 - C.r1) 3) := by
  have h1r_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  have h1pr_pos : (0 : K) < 1 + C.r1 := add_pos zero_lt_one C.r1_pos
  have h2pos : (0 : K) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h8pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have hsum_pt : fsum m (fun k =>
      1 - C.Xk k + (C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) -
        pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) ≤ C.mK := by
    have h1 := fsum_le_fsum (C.thm52_pointwise hr1)
    have h2 := fsum_le_fsum C.one_sub_wk_absC_le
    exact le_trans (le_trans h1 h2) C.hL1_zeta
  -- Expand the LHS sum
  have hexp : fsum m (fun k =>
      1 - C.Xk k + (C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) -
        pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) =
      C.mK - C.mK * (C.cDiff * C.mu).re +
        fsum m (fun k => C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) -
        C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) := by
    rw [fsum_sub, fsum_add, fsum_sub, fsum_const, mul_one, C.fsum_Xk, fsum_const]
    congr 2
    have hdiv_sum : fsum m (fun k => (C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1))) =
        (1 / ((1 + 1) * (1 + C.r1))) * fsum m (fun k => C.Yk k * C.Yk k) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro k
      rw [div_mul_eq_mul_div, one_mul']
    rw [hdiv_sum, div_mul_eq_mul_div, one_mul']
  rw [hexp] at hsum_pt
  -- Cancel C.mK from both sides and divide by C.mK
  have hstep : fsum m (fun k => C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) ≤
      C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) := by
    have hadd := add_le_add_right
      (C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) - C.mK)
      hsum_pt
    have hl : C.mK - C.mK * (C.cDiff * C.mu).re +
        fsum m (fun k => C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) -
        C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) +
        (C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) - C.mK) =
        fsum m (fun k => C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1)) := by
      let A := C.mK
      let B := C.mK * (C.cDiff * C.mu).re
      let D := fsum m (fun k => C.Yk k * C.Yk k) / ((1 + 1) * (1 + C.r1))
      let E := C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3))
      change A - B + D - E + (B + E - A) = D
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      calc A + -B + D + -E + (B + E + -A)
          = (A + -A) + (B + -B) + (E + -E) + D := by ac_rfl
        _ = D := by rw [add_neg_cancel', add_neg_cancel', add_neg_cancel', zero_add', zero_add', zero_add']
    have hr : C.mK + (C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) - C.mK) =
        C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) := by
      rw [sub_eq_add_neg]
      calc C.mK + (C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) + -C.mK)
          = (C.mK + -C.mK) + (C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3))) := by ac_rfl
        _ = C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3)) := by rw [add_neg_cancel', zero_add']
    rw [hl, hr] at hadd
    exact hadd
  -- Multiply by (1 + 1) * (1 + r₁) and divide by mK
  have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt (mul_pos h2pos h1pr_pos))
  rw [div_mul_cancel (ne_of_gt (mul_pos h2pos h1pr_pos))] at hmul
  rw [div_le_iff C.mK_pos]
  have hrhs_eq :
      ((1 + 1) * (1 + C.r1) * (C.cDiff * C.mu).re +
        ((1 + C.r1) * pow C.r1 4) / (ofNat K 4 * pow (1 - C.r1) 3)) * C.mK =
      (C.mK * (C.cDiff * C.mu).re + C.mK * (pow C.r1 4 / (ofNat K 8 * pow (1 - C.r1) 3))) *
        ((1 + 1) * (1 + C.r1)) := by
    rw [right_distrib, right_distrib (C.mK * (C.cDiff * C.mu).re)]
    congr 1
    · ac_rfl
    · have h8eq4 : ofNat K 8 = (1 + 1) * ofNat K 4 := by
        simp only [ofNat, zero_add']
        rw [left_distrib, left_distrib, left_distrib, right_distrib, one_mul']
        ac_rfl
      rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_eq_mul_div,
          div_eq_div_iff (ne_of_gt (mul_pos h4pos (pow_pos h1r_pos 3)))
            (ne_of_gt (mul_pos h8pos (pow_pos h1r_pos 3)))]
      rw [h8eq4]
      ac_rfl
  rw [hrhs_eq]
  exact hmul

/-- Exact algebraic identity: `Re(c² μ₂) = r₁² s - 2 · (1/m) ∑ Y_k²`. -/
theorem re_c2_mu2_identity :
    (C.cDiff * C.cDiff * C.mu2).re =
    (C.r1 * C.r1) * C.s - (1 + 1) * (fsum m (fun k => C.Yk k * C.Yk k) / C.mK) := by
  have h1 : C.cDiff * C.cDiff * C.mu2 = smul (1 / C.mK) (fsumC m (fun k => C.wk k * C.wk k)) := by
    unfold mu2 wk
    have hsmul : C.cDiff * C.cDiff * smul (1 / C.mK) (fsumC m (fun k => C.q k * C.q k)) =
        smul (1 / C.mK) (C.cDiff * C.cDiff * fsumC m (fun k => C.q k * C.q k)) := by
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
    rw [hsmul, ← fsumC_mul_left]
    congr 1
    apply fsumC_congr; intro k
    rw [mul_assocC, mul_commC C.cDiff (C.q k * C.q k), mul_assocC, mul_commC (C.q k) C.cDiff,
        ← mul_assocC, mul_assocC]
  rw [h1]
  change (1 / C.mK) * (fsumC m (fun k => C.wk k * C.wk k)).re = _
  rw [fsumC_re]
  have hterm : ∀ k : Fin m, (C.wk k * C.wk k).re =
      (C.r1 * C.r1) * normSq (C.q k) - (1 + 1) * (C.Yk k * C.Yk k) := by
    intro k
    have hre : (C.wk k * C.wk k).re = C.Xk k * C.Xk k - C.Yk k * C.Yk k := rfl
    have hns : C.Xk k * C.Xk k + C.Yk k * C.Yk k = (C.r1 * C.r1) * normSq (C.q k) := by
      have : normSq (C.wk k) = (C.r1 * C.r1) * normSq (C.q k) := by
        unfold wk; rw [normSq_mul, C.normSq_cDiff]
      exact this
    rw [hre, ← hns, right_distrib, one_mul', sub_eq_add_neg, sub_eq_add_neg, neg_add]
    calc C.Xk k * C.Xk k + -(C.Yk k * C.Yk k)
        = C.Xk k * C.Xk k + (C.Yk k * C.Yk k + -(C.Yk k * C.Yk k)) + -(C.Yk k * C.Yk k) := by
          rw [add_neg_cancel', add_zero]
      _ = C.Xk k * C.Xk k + C.Yk k * C.Yk k + (-(C.Yk k * C.Yk k) + -(C.Yk k * C.Yk k)) := by ac_rfl
  rw [fsum_congr hterm, fsum_sub, fsum_mul_left, fsum_mul_left, mul_sub]
  unfold s
  congr 1
  · rw [div_mul_eq_mul_div, one_mul', ← mul_div_assoc]
  · rw [div_mul_eq_mul_div, one_mul', ← mul_div_assoc]

/-- **Theorem 52 (Part 2 — Lower Bound on `Re(c² μ₂)`)**:
    For every `0 < r₁ < 1`,
    `Re(c² μ₂) ≥ r₁² s - 4 (1 + r₁) Re(c μ) - (1 + r₁) r₁⁴ / (2 (1 - r₁)³)`. -/
theorem thm52_real_c2_mu2 (hr1 : C.r1 < 1) :
    (C.r1 * C.r1) * C.s - ofNat K 4 * (1 + C.r1) * (C.cDiff * C.mu).re -
      ((1 + C.r1) * pow C.r1 4) / ((1 + 1) * pow (1 - C.r1) 3) ≤
    (C.cDiff * C.cDiff * C.mu2).re := by
  rw [C.re_c2_mu2_identity]
  have h1r_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  have h2pos : (0 : K) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hmul := mul_le_mul_of_nonneg_left (C.thm52_imag_second_moment hr1) (le_of_lt h2pos)
  have hneg := neg_le_neg hmul
  have hadd := add_le_add_left ((C.r1 * C.r1) * C.s) hneg
  rw [← sub_eq_add_neg ((C.r1 * C.r1) * C.s) ((1 + 1) * (fsum m (fun k => C.Yk k * C.Yk k) / C.mK))] at hadd
  have hlhs_eq :
      (C.r1 * C.r1) * C.s - ofNat K 4 * (1 + C.r1) * (C.cDiff * C.mu).re -
        ((1 + C.r1) * pow C.r1 4) / ((1 + 1) * pow (1 - C.r1) 3) =
      (C.r1 * C.r1) * C.s + -((1 + 1) * ((1 + 1) * (1 + C.r1) * (C.cDiff * C.mu).re +
        ((1 + C.r1) * pow C.r1 4) / (ofNat K 4 * pow (1 - C.r1) 3))) := by
    rw [left_distrib (1 + 1), neg_add, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    congr 1
    congr 1
    · congr 1
      have h4eq : ofNat K 4 = (1 + 1) * (1 + 1) := by
        simp only [ofNat, zero_add']
        rw [left_distrib, right_distrib, one_mul']
        ac_rfl
      rw [h4eq]; ac_rfl
    · congr 1
      rw [mul_div_assoc, div_eq_div_iff (ne_of_gt (mul_pos h2pos (pow_pos h1r_pos 3)))
            (ne_of_gt (mul_pos h4pos (pow_pos h1r_pos 3)))]
      have h4eq : ofNat K 4 = (1 + 1) * (1 + 1) := by
        simp only [ofNat, zero_add']
        rw [left_distrib, right_distrib, one_mul']
        ac_rfl
      rw [h4eq]; ac_rfl
  rw [hlhs_eq]
  exact hadd

end NormConfig

end BorceaP1
