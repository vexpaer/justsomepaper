/-
  BorceaP1/Theorem54Closure.lean

  Exact complex log-derivative bounds and Theorem 54 Case 1a-B / Case 2
  closure directly on `NormConfig K m` (Section 4 of `paper.tex` and
  `verify/audit_thm54.py`):
  - Exact definitions of `W(t) = ∑ w_k / (1 - t w_k)`, `Z = ∑ w_k`,
    `Γ = ∑ w_k²`, and `R² = m r₁²`
  - Exact complex deviation bounds for all `0 < r₁ < 1` and `t ∈ [0, 1]`:
      `W(0) = Z`,
      `|W(t) - Z| ≤ R² t / (1 - r₁)`,
      `|W(1) - W(t)| ≤ R² (1 - t) / (1 - r₁)²`,
      `|W(1) - (Z + Γ)| ≤ r₁ R² / (1 - r₁)` (`≤ 0.000501 R²` on `(0, 0.0005]`),
      `|Γ| ≤ R²`
  - Theorem 54 Case 1a-B (`|W(1)| ≤ 0.15 |Z|` on `(0, 0.0005]`):
      `|Z| ≤ 1.19 R²`, `Re(Γ) ≤ -Z₁ + 0.19 R²`, and `Z₁ ≥ 0.265 R²`
  - Theorem 54 Case 2 (`α ≤ 0.12 r₁`, `Z₁ ≤ 0.10 R²` on `(0, 0.0005]`):
      `1 - s ≤ 10⁻⁷`, `Re(Γ) ≥ 0.599 R²`, `|Im(Γ)| ≤ 0.897 R²`,
      `Re(W(1)) ≥ 0.598 R²`, and `|Z| ≤ 1.19 R² ⟹ |W(1)| ≥ 0.50 |Z|`
-/

import BorceaP1.LinearLowerBounds
import BorceaP1.RegimeBounds

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx NormConfig

namespace NormConfig

variable {K : Type} [OrderedFieldWithSqrt K] {m : Nat} (C : NormConfig K m)

/-! ## Complex Log-Derivative `W(t)` and Moment Sums `Z`, `Γ`, `R²` -/

/-- First-order scaled reciprocal sum `Z = ∑_{k=1}^m w_k = m c μ`. -/
def Z : Cx K := fsumC m C.wk

/-- Second-order scaled reciprocal sum `Γ = ∑_{k=1}^m w_k² = m c² μ₂`. -/
def Gamma : Cx K := fsumC m (fun k => C.wk k * C.wk k)

/-- Scaled variance scale `R² = m r₁²`. -/
def Rsq : K := C.mK * (C.r1 * C.r1)

/-- Complex log-derivative along the segment `[a, b]`:
    `W(t) = ∑_{k=1}^m w_k / (1 - t w_k)`. -/
def W (t : K) : Cx K := fsumC m (fun k => C.wk k * Cx.inv (1 - smul t (C.wk k)))

theorem Rsq_pos : (0 : K) < C.Rsq :=
  mul_pos C.mK_pos (mul_pos C.r1_pos C.r1_pos)

theorem Rsq_nonneg : (0 : K) ≤ C.Rsq := le_of_lt C.Rsq_pos

theorem re_Z_eq : C.Z.re = C.mK * (C.cDiff * C.mu).re := by
  unfold Z
  rw [fsumC_re]
  exact C.fsum_Xk

theorem re_Gamma_eq : C.Gamma.re = C.mK * (C.cDiff * C.cDiff * C.mu2).re := by
  unfold Gamma mu2
  have hwk2 : ∀ k : Fin m, C.cDiff * C.cDiff * (C.q k * C.q k) = C.wk k * C.wk k := by
    intro k; unfold wk
    calc C.cDiff * C.cDiff * (C.q k * C.q k)
        = C.cDiff * (C.cDiff * (C.q k * C.q k)) := mul_assocC _ _ _
      _ = C.cDiff * ((C.cDiff * C.q k) * C.q k) := by rw [mul_assocC]
      _ = (C.cDiff * (C.cDiff * C.q k)) * C.q k := (mul_assocC _ _ _).symm
      _ = ((C.cDiff * C.q k) * C.cDiff) * C.q k := by rw [mul_commC C.cDiff (C.cDiff * C.q k)]
      _ = (C.cDiff * C.q k) * (C.cDiff * C.q k) := mul_assocC _ _ _
  have h1 : fsumC m (fun k => C.wk k * C.wk k) =
      (C.cDiff * C.cDiff) * fsumC m (fun k => C.q k * C.q k) := by
    rw [← fsumC_mul_left]
    exact fsumC_congr (fun k => (hwk2 k).symm)
  have h2 : C.cDiff * C.cDiff * smul (1 / C.mK) (fsumC m (fun k => C.q k * C.q k)) =
      smul (1 / C.mK) ((C.cDiff * C.cDiff) * fsumC m (fun k => C.q k * C.q k)) := by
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
  rw [h2, ← h1]
  change (fsumC m (fun k => C.wk k * C.wk k)).re =
         C.mK * ((1 / C.mK) * (fsumC m (fun k => C.wk k * C.wk k)).re)
  rw [← mul_assoc, mul_comm C.mK, div_mul_cancel C.mK_ne_zero, one_mul']

theorem W_zero : C.W 0 = C.Z := by
  unfold W Z
  apply fsumC_congr; intro k
  have hsmul : smul (0 : K) (C.wk k) = 0 := by
    apply Cx.ext
    · change 0 * (C.wk k).re = 0; exact zero_mul _
    · change 0 * (C.wk k).im = 0; exact zero_mul _
  have h1 : (1 : Cx K) - smul (0 : K) (C.wk k) = 1 := by
    rw [hsmul]
    apply Cx.ext
    · change 1 - 0 = 1; exact sub_zero _
    · change 0 - 0 = 0; exact sub_zero _
  have hinv1 : Cx.inv (1 : Cx K) = 1 := by
    apply Cx.ext
    · change (1 : K) / normSq (1 : Cx K) = 1
      rw [normSq_one, div_self one_ne_zero]
    · change -(0 : K) / normSq (1 : Cx K) = 0
      rw [neg_zero, normSq_one, div_eq_mul_inv, zero_mul]
  rw [h1, hinv1, mul_oneC]

theorem absC_one_sub_smul_wk_ge {t : K} (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1) (k : Fin m) :
    1 - C.r1 ≤ absC (1 - smul t (C.wk k)) := by
  have h1 := absC_sub_ge (1 : Cx K) (smul t (C.wk k))
  rw [absC_one, absC_smul ht0] at h1
  have htw : t * absC (C.wk k) ≤ C.r1 := by
    calc t * absC (C.wk k) ≤ 1 * absC (C.wk k) :=
            mul_le_mul_of_nonneg_right ht1 (absC_nonneg _)
      _ = absC (C.wk k) := one_mul' _
      _ ≤ C.r1 := le_of_lt (C.absC_wk_lt_r1 k)
  have h2 : 1 - C.r1 ≤ 1 - t * absC (C.wk k) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg htw)
  exact le_trans h2 h1

theorem one_sub_smul_wk_ne_zero (hr1 : C.r1 < 1) {t : K}
    (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1) (k : Fin m) :
    1 - smul t (C.wk k) ≠ 0 := by
  intro h
  have hge := C.absC_one_sub_smul_wk_ge ht0 ht1 k
  rw [h, absC_zero] at hge
  exact not_le_of_lt (sub_pos.mpr hr1) hge

theorem absC_inv_eq {z : Cx K} (hz : z ≠ 0) : absC (Cx.inv z) = 1 / absC z := by
  unfold absC
  rw [normSq_inv hz, sqrt_div zero_le_one (normSq_pos hz), sqrt_one]

/-- Exact complex bound `|Γ| ≤ R² = m r₁²`. -/
theorem absC_Gamma_le_Rsq : absC C.Gamma ≤ C.Rsq := by
  unfold Gamma Rsq
  have htri := absC_fsumC_le m (fun k => C.wk k * C.wk k)
  have hpt : ∀ k : Fin m, absC (C.wk k * C.wk k) ≤ C.r1 * C.r1 := by
    intro k
    rw [absC_mul]
    have hlt := le_of_lt (C.absC_wk_lt_r1 k)
    exact le_trans (mul_le_mul_of_nonneg_left hlt (absC_nonneg _))
      (mul_le_mul_of_nonneg_right hlt C.r1_nonneg)
  have hsum := fsum_le_fsum hpt
  rw [fsum_const] at hsum
  exact le_trans htri hsum

/-- Exact complex bound `|W(t) - Z| ≤ R² t / (1 - r₁)` for `0 < r₁ < 1` and `t ∈ [0, 1]`. -/
theorem absC_W_sub_Z_le (hr1 : C.r1 < 1) {t : K} (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1) :
    absC (C.W t - C.Z) ≤ C.Rsq * t / (1 - C.r1) := by
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  unfold W Z
  rw [← fsumC_sub]
  have hpt : ∀ k : Fin m,
      absC (C.wk k * Cx.inv (1 - smul t (C.wk k)) - C.wk k) ≤ (C.r1 * C.r1) * t / (1 - C.r1) := by
    intro k
    have hne := C.one_sub_smul_wk_ne_zero hr1 ht0 ht1 k
    have hid : C.wk k * Cx.inv (1 - smul t (C.wk k)) - C.wk k =
        (smul t (C.wk k * C.wk k)) * Cx.inv (1 - smul t (C.wk k)) := by
      have h1 : C.wk k = (C.wk k * (1 - smul t (C.wk k))) * Cx.inv (1 - smul t (C.wk k)) := by
        rw [mul_assocC, mul_inv_cancelC hne, mul_oneC]
      conv => lhs; rhs; rw [h1]
      rw [← sub_mulC]
      congr 1
      have h2 : C.wk k - C.wk k * (1 - smul t (C.wk k)) = C.wk k * smul t (C.wk k) := by
        rw [mul_subC, mul_oneC]
        apply Cx.ext
        · change (C.wk k).re - ((C.wk k).re - (C.wk k * smul t (C.wk k)).re) =
                 (C.wk k * smul t (C.wk k)).re
          simp only [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
        · change (C.wk k).im - ((C.wk k).im - (C.wk k * smul t (C.wk k)).im) =
                 (C.wk k * smul t (C.wk k)).im
          simp only [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
      rw [h2]
      apply Cx.ext
      · change (C.wk k).re * (t * (C.wk k).re) - (C.wk k).im * (t * (C.wk k).im) =
               t * ((C.wk k).re * (C.wk k).re - (C.wk k).im * (C.wk k).im)
        rw [mul_sub]; congr 1 <;> ac_rfl
      · change (C.wk k).re * (t * (C.wk k).im) + (C.wk k).im * (t * (C.wk k).re) =
               t * ((C.wk k).re * (C.wk k).im + (C.wk k).im * (C.wk k).re)
        rw [left_distrib]; congr 1 <;> ac_rfl
    rw [hid, absC_mul, absC_smul ht0, absC_mul, absC_inv_eq hne,
        mul_div_assoc, mul_one]
    have hnum : t * (absC (C.wk k) * absC (C.wk k)) ≤ (C.r1 * C.r1) * t := by
      have hlt := le_of_lt (C.absC_wk_lt_r1 k)
      have hsq : absC (C.wk k) * absC (C.wk k) ≤ C.r1 * C.r1 :=
        le_trans (mul_le_mul_of_nonneg_left hlt (absC_nonneg _))
          (mul_le_mul_of_nonneg_right hlt C.r1_nonneg)
      rw [mul_comm (C.r1 * C.r1) t]
      exact mul_le_mul_of_nonneg_left hsq ht0
    have hden_ge := C.absC_one_sub_smul_wk_ge ht0 ht1 k
    have hden_pos : (0 : K) < absC (1 - smul t (C.wk k)) := lt_of_lt_of_le h1mr_pos hden_ge
    exact le_trans (div_le_div_of_nonneg_right hnum hden_pos)
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg C.r1) ht0) h1mr_pos hden_ge)
  have hsum := le_trans (absC_fsumC_le m _) (fsum_le_fsum hpt)
  rw [fsum_const] at hsum
  have hrhs : C.mK * ((C.r1 * C.r1) * t / (1 - C.r1)) = C.Rsq * t / (1 - C.r1) := by
    unfold Rsq
    rw [mul_div_assoc]; congr 1; ac_rfl
  rw [hrhs] at hsum
  exact hsum

/-- Exact complex bound `|W(1) - W(t)| ≤ R² (1 - t) / (1 - r₁)²` for `0 < r₁ < 1` and `t ∈ [0, 1]`. -/
theorem absC_W1_sub_Wt_le (hr1 : C.r1 < 1) {t : K} (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1) :
    absC (C.W 1 - C.W t) ≤ C.Rsq * (1 - t) / ((1 - C.r1) * (1 - C.r1)) := by
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  have h1mt_nn : (0 : K) ≤ 1 - t := sub_nonneg.mpr ht1
  unfold W
  rw [← fsumC_sub]
  have hpt : ∀ k : Fin m,
      absC (C.wk k * Cx.inv (1 - smul 1 (C.wk k)) - C.wk k * Cx.inv (1 - smul t (C.wk k))) ≤
      (C.r1 * C.r1) * (1 - t) / ((1 - C.r1) * (1 - C.r1)) := by
    intro k
    have hne1 := C.one_sub_smul_wk_ne_zero hr1 zero_le_one (le_refl 1) k
    have hnet := C.one_sub_smul_wk_ne_zero hr1 ht0 ht1 k
    have hid : C.wk k * Cx.inv (1 - smul 1 (C.wk k)) - C.wk k * Cx.inv (1 - smul t (C.wk k)) =
        (smul (1 - t) (C.wk k * C.wk k)) *
          (Cx.inv (1 - smul 1 (C.wk k)) * Cx.inv (1 - smul t (C.wk k))) := by
      -- Multiply difference by (1 - w_k)(1 - t w_k)
      have hterm1 : C.wk k * Cx.inv (1 - smul 1 (C.wk k)) =
          (C.wk k * (1 - smul t (C.wk k))) *
            (Cx.inv (1 - smul 1 (C.wk k)) * Cx.inv (1 - smul t (C.wk k))) := by
        calc C.wk k * Cx.inv (1 - smul 1 (C.wk k))
            = (C.wk k * Cx.inv (1 - smul 1 (C.wk k))) * 1 := (mul_oneC _).symm
          _ = (C.wk k * Cx.inv (1 - smul 1 (C.wk k))) *
              ((1 - smul t (C.wk k)) * Cx.inv (1 - smul t (C.wk k))) := by rw [mul_inv_cancelC hnet]
          _ = (C.wk k * (1 - smul t (C.wk k))) *
              (Cx.inv (1 - smul 1 (C.wk k)) * Cx.inv (1 - smul t (C.wk k))) := by
              rw [mul_assocC, ← mul_assocC (Cx.inv (1 - smul 1 (C.wk k))),
                  mul_commC (Cx.inv (1 - smul 1 (C.wk k))) (1 - smul t (C.wk k)),
                  mul_assocC, ← mul_assocC]
      have hterm2 : C.wk k * Cx.inv (1 - smul t (C.wk k)) =
          (C.wk k * (1 - smul 1 (C.wk k))) *
            (Cx.inv (1 - smul 1 (C.wk k)) * Cx.inv (1 - smul t (C.wk k))) := by
        calc C.wk k * Cx.inv (1 - smul t (C.wk k))
            = (C.wk k * Cx.inv (1 - smul t (C.wk k))) * 1 := (mul_oneC _).symm
          _ = (C.wk k * Cx.inv (1 - smul t (C.wk k))) *
              ((1 - smul 1 (C.wk k)) * Cx.inv (1 - smul 1 (C.wk k))) := by rw [mul_inv_cancelC hne1]
          _ = (C.wk k * (1 - smul 1 (C.wk k))) *
              (Cx.inv (1 - smul 1 (C.wk k)) * Cx.inv (1 - smul t (C.wk k))) := by
              rw [mul_assocC, ← mul_assocC (Cx.inv (1 - smul t (C.wk k))),
                  mul_commC (Cx.inv (1 - smul t (C.wk k))) (1 - smul 1 (C.wk k)),
                  mul_assocC, mul_commC (Cx.inv (1 - smul t (C.wk k))), ← mul_assocC]
      rw [hterm1, hterm2, ← sub_mulC]
      congr 1
      rw [← mul_subC]
      have hsub : (1 - smul t (C.wk k)) - (1 - smul 1 (C.wk k)) = smul (1 - t) (C.wk k) := by
        apply Cx.ext
        · change (1 - t * (C.wk k).re) - (1 - 1 * (C.wk k).re) = (1 - t) * (C.wk k).re
          rw [sub_mul, one_mul']
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          calc 1 + -(t * (C.wk k).re) + (-(1 : K) + (C.wk k).re)
              = (1 + -(1 : K)) + ((C.wk k).re + -(t * (C.wk k).re)) := by ac_rfl
            _ = (C.wk k).re + -(t * (C.wk k).re) := by rw [add_neg_cancel', zero_add']
        · change (0 - t * (C.wk k).im) - (0 - 1 * (C.wk k).im) = (1 - t) * (C.wk k).im
          rw [sub_mul, one_mul', zero_sub, zero_sub]
          simp only [sub_eq_add_neg, neg_neg, add_comm]
      rw [hsub]
      apply Cx.ext
      · change (C.wk k).re * ((1 - t) * (C.wk k).re) - (C.wk k).im * ((1 - t) * (C.wk k).im) =
               (1 - t) * ((C.wk k).re * (C.wk k).re - (C.wk k).im * (C.wk k).im)
        rw [mul_sub]; congr 1 <;> ac_rfl
      · change (C.wk k).re * ((1 - t) * (C.wk k).im) + (C.wk k).im * ((1 - t) * (C.wk k).re) =
               (1 - t) * ((C.wk k).re * (C.wk k).im + (C.wk k).im * (C.wk k).re)
        rw [left_distrib]; congr 1 <;> ac_rfl
    rw [hid, absC_mul, absC_smul h1mt_nn, absC_mul, absC_mul, absC_inv_eq hne1, absC_inv_eq hnet]
    have hd1 := C.absC_one_sub_smul_wk_ge zero_le_one (le_refl 1) k
    have hdt := C.absC_one_sub_smul_wk_ge ht0 ht1 k
    have hd1_pos : (0 : K) < absC (1 - smul 1 (C.wk k)) := lt_of_lt_of_le h1mr_pos hd1
    have hdt_pos : (0 : K) < absC (1 - smul t (C.wk k)) := lt_of_lt_of_le h1mr_pos hdt
    rw [div_mul_div _ _ _ _ (ne_of_gt hd1_pos) (ne_of_gt hdt_pos), mul_one, mul_div_assoc, mul_one]
    have hnum : (1 - t) * (absC (C.wk k) * absC (C.wk k)) ≤ (C.r1 * C.r1) * (1 - t) := by
      have hlt := le_of_lt (C.absC_wk_lt_r1 k)
      have hsq : absC (C.wk k) * absC (C.wk k) ≤ C.r1 * C.r1 :=
        le_trans (mul_le_mul_of_nonneg_left hlt (absC_nonneg _))
          (mul_le_mul_of_nonneg_right hlt C.r1_nonneg)
      rw [mul_comm (C.r1 * C.r1) (1 - t)]
      exact mul_le_mul_of_nonneg_left hsq h1mt_nn
    have hden_le : (1 - C.r1) * (1 - C.r1) ≤
        absC (1 - smul 1 (C.wk k)) * absC (1 - smul t (C.wk k)) :=
      le_trans (mul_le_mul_of_nonneg_left hdt (le_of_lt h1mr_pos))
        (mul_le_mul_of_nonneg_right hd1 (le_of_lt hdt_pos))
    exact le_trans (div_le_div_of_nonneg_right hnum (mul_pos hd1_pos hdt_pos))
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg C.r1) h1mt_nn)
        (mul_pos h1mr_pos h1mr_pos) hden_le)
  have hsum := le_trans (absC_fsumC_le m _) (fsum_le_fsum hpt)
  rw [fsum_const] at hsum
  have hrhs : C.mK * ((C.r1 * C.r1) * (1 - t) / ((1 - C.r1) * (1 - C.r1))) =
      C.Rsq * (1 - t) / ((1 - C.r1) * (1 - C.r1)) := by
    unfold Rsq
    rw [mul_div_assoc]; congr 1; ac_rfl
  rw [hrhs] at hsum
  exact hsum

/-- Exact complex bound `|W(1) - (Z + Γ)| ≤ r₁ R² / (1 - r₁)` for `0 < r₁ < 1`. -/
theorem absC_W1_sub_Z_add_Gamma_le (hr1 : C.r1 < 1) :
    absC (C.W 1 - (C.Z + C.Gamma)) ≤ C.r1 * C.Rsq / (1 - C.r1) := by
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  unfold W Z Gamma
  rw [← fsumC_add, ← fsumC_sub]
  have hpt : ∀ k : Fin m,
      absC (C.wk k * Cx.inv (1 - smul 1 (C.wk k)) - (C.wk k + C.wk k * C.wk k)) ≤
      (C.r1 * (C.r1 * C.r1)) / (1 - C.r1) := by
    intro k
    have hne := C.one_sub_smul_wk_ne_zero hr1 zero_le_one (le_refl 1) k
    have hsm1 : smul (1 : K) (C.wk k) = C.wk k := by
      apply Cx.ext
      · change 1 * (C.wk k).re = (C.wk k).re; exact one_mul' _
      · change 1 * (C.wk k).im = (C.wk k).im; exact one_mul' _
    have hid : C.wk k * Cx.inv (1 - smul 1 (C.wk k)) - (C.wk k + C.wk k * C.wk k) =
        (C.wk k * C.wk k * C.wk k) * Cx.inv (1 - smul 1 (C.wk k)) := by
      have h1 : C.wk k + C.wk k * C.wk k =
          ((C.wk k + C.wk k * C.wk k) * (1 - smul 1 (C.wk k))) * Cx.inv (1 - smul 1 (C.wk k)) := by
        rw [mul_assocC, mul_inv_cancelC hne, mul_oneC]
      conv => lhs; rhs; rw [h1]
      rw [← sub_mulC]
      congr 1
      rw [hsm1, right_distribC, mul_subC, mul_subC, mul_oneC, mul_oneC]
      apply Cx.ext
      · change (C.wk k).re - (((C.wk k).re - (C.wk k * C.wk k).re) +
                 ((C.wk k * C.wk k).re - (C.wk k * C.wk k * C.wk k).re)) =
               (C.wk k * C.wk k * C.wk k).re
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        let a := (C.wk k).re; let b := (C.wk k * C.wk k).re; let c := (C.wk k * C.wk k * C.wk k).re
        calc a + (-a + b + (-b + c))
            = (a + -a) + (b + -b) + c := by ac_rfl
          _ = c := by rw [add_neg_cancel', add_neg_cancel', add_zero, zero_add']
      · change (C.wk k).im - (((C.wk k).im - (C.wk k * C.wk k).im) +
                 ((C.wk k * C.wk k).im - (C.wk k * C.wk k * C.wk k).im)) =
               (C.wk k * C.wk k * C.wk k).im
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        let a := (C.wk k).im; let b := (C.wk k * C.wk k).im; let c := (C.wk k * C.wk k * C.wk k).im
        calc a + (-a + b + (-b + c))
            = (a + -a) + (b + -b) + c := by ac_rfl
          _ = c := by rw [add_neg_cancel', add_neg_cancel', add_zero, zero_add']
    rw [hid, absC_mul, absC_mul, absC_mul, absC_inv_eq hne, mul_div_assoc, mul_one]
    have hlt := le_of_lt (C.absC_wk_lt_r1 k)
    have hsq : absC (C.wk k) * absC (C.wk k) ≤ C.r1 * C.r1 :=
      le_trans (mul_le_mul_of_nonneg_left hlt (absC_nonneg _))
        (mul_le_mul_of_nonneg_right hlt C.r1_nonneg)
    have hcub : absC (C.wk k) * absC (C.wk k) * absC (C.wk k) ≤ C.r1 * (C.r1 * C.r1) := by
      have h := le_trans (mul_le_mul_of_nonneg_right hsq (absC_nonneg _))
        (mul_le_mul_of_nonneg_left hlt (sq_nonneg C.r1))
      have heq : C.r1 * C.r1 * C.r1 = C.r1 * (C.r1 * C.r1) := by ac_rfl
      rw [heq] at h; exact h
    have hd1 := C.absC_one_sub_smul_wk_ge zero_le_one (le_refl 1) k
    have hd1_pos : (0 : K) < absC (1 - smul 1 (C.wk k)) := lt_of_lt_of_le h1mr_pos hd1
    exact le_trans (div_le_div_of_nonneg_right hcub hd1_pos)
      (div_le_div_of_nonneg_left (mul_nonneg C.r1_nonneg (sq_nonneg C.r1)) h1mr_pos hd1)
  have hsum := le_trans (absC_fsumC_le m _) (fsum_le_fsum hpt)
  rw [fsum_const] at hsum
  have hrhs : C.mK * (C.r1 * (C.r1 * C.r1) / (1 - C.r1)) = C.r1 * C.Rsq / (1 - C.r1) := by
    unfold Rsq
    rw [mul_div_assoc]; congr 1; ac_rfl
  rw [hrhs] at hsum
  exact hsum

/-- Helper: on `0 < r₁ ≤ 0.0005`, `r₁ / (1 - r₁) ≤ 501 / 1000000`. -/
theorem r1_div_one_sub_r1_tiny (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000) :
    C.r1 / (1 - C.r1) ≤ ofNat K 501 / ofNat K 1000000 := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr_lt1
  have h1mr_ge : ofNat K 9995 / ofNat K 10000 ≤ 1 - C.r1 := by
    have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
    have hsub : ofNat K 10000 / ofNat K 10000 - ofNat K 5 / ofNat K 10000 =
        ofNat K 9995 / ofNat K 10000 := by rw [← sub_div, ← ofNat_sub (by omega)]
    rw [← hsub, ← h1eq, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hr)
  rw [div_le_div_iff_pos h1mr_pos h1m]
  have h1 : C.r1 * ofNat K 1000000 ≤ ofNat K 500 := by
    have h := mul_le_mul_of_nonneg_right hr (ofNat_nonneg 1000000)
    have heq : (ofNat K 5 / ofNat K 10000) * ofNat K 1000000 = ofNat K 500 := by
      rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt h10k), ← ofNat_mul, ← ofNat_mul]
    rw [heq] at h; exact h
  have h2 : ofNat K 500 ≤ ofNat K 501 * (ofNat K 9995 / ofNat K 10000) := by
    rw [mul_div_assoc, le_div_iff h10k, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h1mr_ge (ofNat_nonneg 501)))

/-- Numerical specialization on `(0, 0.0005]`: `|W(1) - (Z + Γ)| ≤ 0.000501 R²`. -/
theorem absC_W1_sub_Z_add_Gamma_tiny (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000) :
    absC (C.W 1 - (C.Z + C.Gamma)) ≤ (ofNat K 501 / ofNat K 1000000) * C.Rsq := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h := C.absC_W1_sub_Z_add_Gamma_le hr_lt1
  have hrw : C.r1 * C.Rsq / (1 - C.r1) = (C.r1 / (1 - C.r1)) * C.Rsq := by
    rw [div_mul_eq_mul_div]
  rw [hrw] at h
  exact le_trans h (mul_le_mul_of_nonneg_right (C.r1_div_one_sub_r1_tiny hr) C.Rsq_nonneg)

/-! ## Theorem 54 Case 1a-B Closure (`|W(1)| ≤ 0.15 |Z|` on `(0, 0.0005]`) -/

/-- Theorem 54 Case 1a-B: on `(0, 0.0005]`, if `|W(1)| ≤ 0.15 |Z|`, then `|Z| ≤ 1.19 R²`. -/
theorem thm54_case1aB_absZ_le (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (hW1 : absC (C.W 1) ≤ (ofNat K 15 / ofNat K 100) * absC C.Z) :
    absC C.Z ≤ (ofNat K 119 / ofNat K 100) * C.Rsq := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr_lt1
  -- |Z| - |W(1)| ≤ |W(1) - Z| ≤ R² / (1 - r₁)
  have hdiff := C.absC_W_sub_Z_le hr_lt1 zero_le_one (le_refl 1)
  rw [mul_one] at hdiff
  have htri : absC C.Z - absC (C.W 1) ≤ absC (C.W 1 - C.Z) := by
    have h := absC_sub_ge C.Z (C.W 1)
    have hneg : C.Z - C.W 1 = -(C.W 1 - C.Z) := by
      apply Cx.ext
      · change C.Z.re - (C.W 1).re = -((C.W 1).re - C.Z.re)
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_comm]
      · change C.Z.im - (C.W 1).im = -((C.W 1).im - C.Z.im)
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [hneg, absC_neg] at h
    exact h
  have h85 : (ofNat K 85 / ofNat K 100) * absC C.Z ≤ absC C.Z - absC (C.W 1) := by
    have h1eq : (1 : K) - ofNat K 15 / ofNat K 100 = ofNat K 85 / ofNat K 100 := by
      have h1 : (1 : K) = ofNat K 100 / ofNat K 100 := (div_self (ne_of_gt h100)).symm
      rw [h1, ← sub_div, ← ofNat_sub (by omega)]
    rw [← h1eq, sub_mul, one_mul', sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left (absC C.Z) (neg_le_neg hW1)
  have hcomb : (ofNat K 85 / ofNat K 100) * absC C.Z ≤ C.Rsq / (1 - C.r1) :=
    le_trans h85 (le_trans htri hdiff)
  -- Show R² / (1 - r₁) ≤ (85/100) * (119/100) * R² since 1 - r₁ ≥ 9995/10000 and 85*119*9995 > 10^8
  have h1mr_ge : ofNat K 9995 / ofNat K 10000 ≤ 1 - C.r1 := by
    have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
    have hsub : ofNat K 10000 / ofNat K 10000 - ofNat K 5 / ofNat K 10000 =
        ofNat K 9995 / ofNat K 10000 := by rw [← sub_div, ← ofNat_sub (by omega)]
    rw [← hsub, ← h1eq, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hr)
  have hinv_le : 1 / (1 - C.r1) ≤ (ofNat K 85 / ofNat K 100) * (ofNat K 119 / ofNat K 100) := by
    rw [div_le_iff h1mr_pos]
    have hnum : (1 : K) ≤ (ofNat K 85 / ofNat K 100) * (ofNat K 119 / ofNat K 100) *
        (ofNat K 9995 / ofNat K 10000) := by
      rw [div_mul_div _ _ _ _ (ne_of_gt h100) (ne_of_gt h100),
          div_mul_div _ _ _ _ (ne_of_gt (mul_pos h100 h100)) (ne_of_gt h10k),
          le_div_iff (mul_pos (mul_pos h100 h100) h10k), one_mul',
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      exact ofNat_le_ofNat (by omega)
    exact le_trans hnum (mul_le_mul_of_nonneg_left h1mr_ge
      (mul_nonneg (div_nonneg (ofNat_nonneg 85) h100) (div_nonneg (ofNat_nonneg 119) h100)))
  have hR_le : C.Rsq / (1 - C.r1) ≤
      (ofNat K 85 / ofNat K 100) * ((ofNat K 119 / ofNat K 100) * C.Rsq) := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le C.Rsq_nonneg
    rw [div_mul_eq_mul_div, one_mul'] at h1
    have h2 : (ofNat K 85 / ofNat K 100) * (ofNat K 119 / ofNat K 100) * C.Rsq =
        (ofNat K 85 / ofNat K 100) * ((ofNat K 119 / ofNat K 100) * C.Rsq) := by ac_rfl
    rw [h2] at h1
    exact h1
  have hfin := le_trans hcomb hR_le
  have h85pos : (0 : K) < ofNat K 85 / ofNat K 100 := div_pos (ofNat_pos (by omega)) h100
  have hdiv := div_le_div_of_nonneg_right hfin h85pos
  rw [mul_comm (ofNat K 85 / ofNat K 100), mul_div_cancel (ne_of_gt h85pos),
      mul_comm (ofNat K 85 / ofNat K 100), mul_div_cancel (ne_of_gt h85pos)] at hdiv
  exact hdiv

/-- Theorem 54 Case 1a-B: on `(0, 0.0005]`, if `|W(1)| ≤ 0.15 |Z|`, then
    `Re(Γ) ≤ -Z₁ + 0.19 R²`. -/
theorem thm54_case1aB_re_Gamma_le (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (hW1 : absC (C.W 1) ≤ (ofNat K 15 / ofNat K 100) * absC C.Z) :
    C.Gamma.re ≤ -C.Z.re + (ofNat K 19 / ofNat K 100) * C.Rsq := by
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have hZ_le := C.thm54_case1aB_absZ_le hr hW1
  have hW1_le : absC (C.W 1) ≤ (ofNat K 15 / ofNat K 100) * ((ofNat K 119 / ofNat K 100) * C.Rsq) :=
    le_trans hW1 (mul_le_mul_of_nonneg_left hZ_le (div_nonneg (ofNat_nonneg 15) h100))
  have herr := C.absC_W1_sub_Z_add_Gamma_tiny hr
  -- Re(Z + Γ) = Re(W(1)) - Re(W(1) - (Z + Γ)) ≤ |W(1)| + |W(1) - (Z + Γ)|
  have hre_le : C.Z.re + C.Gamma.re ≤ absC (C.W 1) + absC (C.W 1 - (C.Z + C.Gamma)) := by
    have h1 : (C.W 1).re ≤ absC (C.W 1) := re_le_absC _
    have h2 : -((C.W 1 - (C.Z + C.Gamma)).re) ≤ absC (C.W 1 - (C.Z + C.Gamma)) := neg_re_le_absC _
    have hsum := add_le_add h1 h2
    have hid : (C.W 1).re + -((C.W 1 - (C.Z + C.Gamma)).re) = C.Z.re + C.Gamma.re := by
      change (C.W 1).re + -((C.W 1).re - (C.Z.re + C.Gamma.re)) = C.Z.re + C.Gamma.re
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      calc (C.W 1).re + (-(C.W 1).re + (C.Z.re + C.Gamma.re))
          = ((C.W 1).re + -(C.W 1).re) + (C.Z.re + C.Gamma.re) := by ac_rfl
        _ = C.Z.re + C.Gamma.re := by rw [add_neg_cancel', zero_add']
    rw [hid] at hsum
    exact hsum
  -- Bound (15/100)*(119/100) + 501/1000000 = 0.1785 + 0.000501 = 0.179001 ≤ 19/100
  have hcoeff : (ofNat K 15 / ofNat K 100) * (ofNat K 119 / ofNat K 100) +
      ofNat K 501 / ofNat K 1000000 ≤ ofNat K 19 / ofNat K 100 := by
    have h1 : (ofNat K 15 / ofNat K 100) * (ofNat K 119 / ofNat K 100) =
        ofNat K 178500 / ofNat K 1000000 := by
      rw [div_mul_div _ _ _ _ (ne_of_gt h100) (ne_of_gt h100),
          div_eq_div_iff (ne_of_gt (mul_pos h100 h100)) (ne_of_gt h1m),
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    have h2 : ofNat K 19 / ofNat K 100 = ofNat K 190000 / ofNat K 1000000 := by
      rw [div_eq_div_iff (ne_of_gt h100) (ne_of_gt h1m), ← ofNat_mul, ← ofNat_mul]
    rw [h1, h2, ← add_div, ← ofNat_add]
    exact div_le_div_of_nonneg_right (ofNat_le_ofNat (by omega)) h1m
  have htot : C.Z.re + C.Gamma.re ≤ (ofNat K 19 / ofNat K 100) * C.Rsq := by
    have h1 := le_trans hre_le (add_le_add hW1_le herr)
    have hrw : (ofNat K 15 / ofNat K 100) * ((ofNat K 119 / ofNat K 100) * C.Rsq) +
        (ofNat K 501 / ofNat K 1000000) * C.Rsq =
        ((ofNat K 15 / ofNat K 100) * (ofNat K 119 / ofNat K 100) +
          ofNat K 501 / ofNat K 1000000) * C.Rsq := by
      rw [right_distrib]; congr 1; ac_rfl
    rw [hrw] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff C.Rsq_nonneg)
  have hsub := add_le_add_left (-C.Z.re) htot
  have hl : -C.Z.re + (C.Z.re + C.Gamma.re) = C.Gamma.re := by
    rw [← add_assoc, neg_add_cancel, zero_add']
  rw [hl] at hsub
  exact hsub

/-! ## Theorem 54 Case 2 Closure (`α ≤ 0.12 r₁`, `Z₁ ≤ 0.10 R²` on `(0, 0.0005]`) -/

/-- Theorem 54 Case 2: on `(0, 0.0005]` with `α ≤ 0.12 r₁`, `1 - s ≤ 10⁻⁷`. -/
theorem thm54_case2_one_sub_s_le (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (halpha : C.alpha ≤ (ofNat K 12 / ofNat K 100) * C.r1) :
    1 - C.s ≤ ofNat K 1 / ofNat K 10000000 := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h10m : (0 : K) < ofNat K 10000000 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr_lt1
  have h16b := C.theorem16b_one_sub_s_le hr_lt1
  have h2eq : (1 + 1 : K) = ofNat K 2 := by simp [ofNat, zero_add']
  rw [h2eq] at h16b
  -- 2 r₁ α / (1 - r₁) ≤ (24/100) * (r₁ / (1 - r₁)) * r₁ ≤ (24/100) * (501/10^6) * (5/10^4) < 10⁻⁷
  have hnum : ofNat K 2 * C.r1 * C.alpha ≤
      (ofNat K 24 / ofNat K 100) * (C.r1 * C.r1) := by
    have h1 := mul_le_mul_of_nonneg_left halpha (mul_nonneg (ofNat_nonneg 2) C.r1_nonneg)
    have h2 : ofNat K 2 * C.r1 * ((ofNat K 12 / ofNat K 100) * C.r1) =
        (ofNat K 24 / ofNat K 100) * (C.r1 * C.r1) := by
      have h212 : ofNat K 2 * ofNat K 12 = ofNat K 24 := by rw [← ofNat_mul]
      rw [← h212, div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
    rw [h2] at h1; exact h1
  have hstep1 : ofNat K 2 * C.r1 * C.alpha / (1 - C.r1) ≤
      (ofNat K 24 / ofNat K 100) * (C.r1 / (1 - C.r1)) * C.r1 := by
    have h := div_le_div_of_nonneg_right hnum h1mr_pos
    have hrw : (ofNat K 24 / ofNat K 100) * (C.r1 * C.r1) / (1 - C.r1) =
        (ofNat K 24 / ofNat K 100) * (C.r1 / (1 - C.r1)) * C.r1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
    rw [hrw] at h; exact h
  have hstep2 : (ofNat K 24 / ofNat K 100) * (C.r1 / (1 - C.r1)) * C.r1 ≤
      (ofNat K 24 / ofNat K 100) * (ofNat K 501 / ofNat K 1000000) * (ofNat K 5 / ofNat K 10000) := by
    have h1 := mul_le_mul_of_nonneg_left (C.r1_div_one_sub_r1_tiny hr) (div_nonneg (ofNat_nonneg 24) h100)
    have h2 := mul_le_mul_of_nonneg_right h1 C.r1_nonneg
    have h3 := mul_le_mul_of_nonneg_left hr
      (mul_nonneg (div_nonneg (ofNat_nonneg 24) h100) (div_nonneg (ofNat_nonneg 501) (ofNat_pos (n := 1000000) (by omega))))
    exact le_trans h2 h3
  have hstep3 : (ofNat K 24 / ofNat K 100) * (ofNat K 501 / ofNat K 1000000) *
      (ofNat K 5 / ofNat K 10000) ≤ ofNat K 1 / ofNat K 10000000 := by
    have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
    rw [div_mul_div _ _ _ _ (ne_of_gt h100) (ne_of_gt h1m),
        div_mul_div _ _ _ _ (ne_of_gt (mul_pos h100 h1m)) (ne_of_gt h10k),
        div_le_div_iff_pos (mul_pos (mul_pos h100 h1m) h10k) h10m,
        ofNat_one_eq, one_mul', ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  exact le_trans h16b (le_trans hstep1 (le_trans hstep2 hstep3))

/-- Helper: Theorem 52 error term `(1 + r₁) r₁² / (2 (1 - r₁)³) ≤ 1 / 1000000` on `(0, 0.0005]`. -/
theorem thm52_err_tiny (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000) :
    ((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3) ≤
    ofNat K 1 / ofNat K 1000000 := by
  have h2 : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr_lt1
  -- 1 + r₁ ≤ 2, r₁² ≤ 25/10^8, (1 - r₁)³ ≥ (9/10)³ = 729/1000
  have h1pr_le : 1 + C.r1 ≤ ofNat K 2 := by
    have h2eq : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
    rw [h2eq]; exact add_le_add_left 1 (le_of_lt hr_lt1)
  have hr2_le : C.r1 * C.r1 ≤ (ofNat K 5 / ofNat K 10000) * (ofNat K 5 / ofNat K 10000) :=
    le_trans (mul_le_mul_of_nonneg_left hr C.r1_nonneg)
      (mul_le_mul_of_nonneg_right hr (div_nonneg (ofNat_nonneg 5) h10k))
  have hnum : (1 + C.r1) * (C.r1 * C.r1) ≤
      ofNat K 2 * ((ofNat K 5 / ofNat K 10000) * (ofNat K 5 / ofNat K 10000)) :=
    le_trans (mul_le_mul_of_nonneg_left hr2_le (add_nonneg zero_le_one C.r1_nonneg))
      (mul_le_mul_of_nonneg_right h1pr_le
        (mul_nonneg (div_nonneg (ofNat_nonneg 5) h10k) (div_nonneg (ofNat_nonneg 5) h10k)))
  have h1mr_ge : ofNat K 9 / ofNat K 10 ≤ 1 - C.r1 := by
    have h10 : (0 : K) < ofNat K 10 := ofNat_pos (by omega)
    have h1eq : (1 : K) = ofNat K 10 / ofNat K 10 := (div_self (ne_of_gt h10)).symm
    have hsub : ofNat K 10 / ofNat K 10 - ofNat K 1 / ofNat K 10 = ofNat K 9 / ofNat K 10 := by
      rw [← sub_div, ← ofNat_sub (by omega)]
    have hr_le10 : C.r1 ≤ ofNat K 1 / ofNat K 10 := le_trans hr (by
      rw [div_le_div_iff_pos h10k h10, ← ofNat_mul, ← ofNat_mul]; exact ofNat_le_ofNat (by omega))
    rw [← hsub, ← h1eq, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hr_le10)
  have h10 : (0 : K) < ofNat K 10 := ofNat_pos (by omega)
  have hden_ge : ofNat K 2 * pow (ofNat K 9 / ofNat K 10) 3 ≤ ofNat K 2 * pow (1 - C.r1) 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow (div_nonneg (ofNat_nonneg 9) h10) h1mr_ge 3) (le_of_lt h2)
  have hden_lo_pos : (0 : K) < ofNat K 2 * pow (ofNat K 9 / ofNat K 10) 3 :=
    mul_pos h2 (pow_pos (div_pos (ofNat_pos (by omega)) h10) 3)
  have hstep1 := le_trans (div_le_div_of_nonneg_right hnum (mul_pos h2 (pow_pos h1mr_pos 3)))
    (div_le_div_of_nonneg_left
      (mul_nonneg (ofNat_nonneg 2) (mul_nonneg (div_nonneg (ofNat_nonneg 5) h10k) (div_nonneg (ofNat_nonneg 5) h10k)))
      hden_lo_pos hden_ge)
  have hstep2 : ofNat K 2 * ((ofNat K 5 / ofNat K 10000) * (ofNat K 5 / ofNat K 10000)) /
      (ofNat K 2 * pow (ofNat K 9 / ofNat K 10) 3) ≤ ofNat K 1 / ofNat K 1000000 := by
    rw [div_le_div_iff_pos hden_lo_pos h1m, ofNat_one_eq, one_mul']
    -- LHS = 2 * (25 / 10^8) * 10^6 = 50 / 100 = 1/2
    -- RHS = 2 * (729 / 1000) = 1458 / 1000 > 1/2
    have hL : ofNat K 2 * ((ofNat K 5 / ofNat K 10000) * (ofNat K 5 / ofNat K 10000)) * ofNat K 1000000 =
        ofNat K 50 / ofNat K 100 := by
      have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
      rw [div_mul_div _ _ _ _ (ne_of_gt h10k) (ne_of_gt h10k), mul_div_assoc, div_mul_eq_mul_div,
          div_eq_div_iff (ne_of_gt (mul_pos h10k h10k)) (ne_of_gt h100),
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    have hR : ofNat K 2 * pow (ofNat K 9 / ofNat K 10) 3 = ofNat K 1458 / ofNat K 1000 := by
      have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
      have hp3 : pow (ofNat K 9 / ofNat K 10) 3 = ofNat K 729 / ofNat K 1000 := by
        simp only [pow, one_mul']
        rw [div_mul_div _ _ _ _ (ne_of_gt h10) (ne_of_gt h10),
            div_mul_div _ _ _ _ (ne_of_gt (mul_pos h10 h10)) (ne_of_gt h10),
            ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      rw [hp3, mul_div_assoc, ← ofNat_mul]
    rw [hL, hR, div_le_div_iff_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)),
        ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  exact le_trans hstep1 hstep2

/-- **Theorem 54 Case 2 (`Re(Γ) ≥ 0.599 R²`)**:
    For `0 < r₁ ≤ 0.0005`, `α ≤ 0.12 r₁`, and `Z₁ ≤ 0.10 R²`,
    `Re(Γ) ≥ (599 / 1000) R²` directly on `NormConfig K m`. -/
theorem thm54_case2_re_Gamma_ge (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (halpha : C.alpha ≤ (ofNat K 12 / ofNat K 100) * C.r1)
    (hZ1 : C.Z.re ≤ (ofNat K 10 / ofNat K 100) * C.Rsq) :
    (ofNat K 599 / ofNat K 1000) * C.Rsq ≤ C.Gamma.re := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have h10m : (0 : K) < ofNat K 10000000 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  -- Multiply thm52_real_c2_mu2 by mK > 0:
  -- Re(Γ) ≥ R² s - 4 (1 + r₁) Z₁ - R² * ((1 + r₁) r₁² / (2 (1 - r₁)³))
  have h52 := mul_le_mul_of_nonneg_left (C.thm52_real_c2_mu2 hr_lt1) (le_of_lt C.mK_pos)
  rw [← C.re_Gamma_eq, mul_sub, mul_sub] at h52
  have hterm1 : C.mK * (C.r1 * C.r1 * C.s) = C.Rsq * C.s := by unfold Rsq; ac_rfl
  have hterm2 : C.mK * (ofNat K 4 * (1 + C.r1) * (C.cDiff * C.mu).re) =
      ofNat K 4 * (1 + C.r1) * C.Z.re := by
    rw [C.re_Z_eq]; ac_rfl
  have hterm3 : C.mK * (((1 + C.r1) * pow C.r1 4) / (ofNat K 2 * pow (1 - C.r1) 3)) =
      C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) := by
    have hr4 : pow C.r1 4 = (C.r1 * C.r1) * (C.r1 * C.r1) := by simp only [pow, one_mul']; ac_rfl
    unfold Rsq
    rw [hr4, mul_div_assoc, mul_div_assoc]
    congr 1; ac_rfl
  have h2eq : (1 + 1 : K) = ofNat K 2 := by simp [ofNat, zero_add']
  rw [h2eq, hterm1, hterm2, hterm3] at h52
  -- Lower bound s ≥ 1 - 10⁻⁷
  have hs_ge : 1 - ofNat K 1 / ofNat K 10000000 ≤ C.s := by
    have h := C.thm54_case2_one_sub_s_le hr halpha
    have h1 := add_le_add_left C.s (add_le_add_right (- (ofNat K 1 / ofNat K 10000000)) h)
    -- Direct rearrangement from 1 - s ≤ eps
    have h2 := add_le_add_right (C.s - ofNat K 1 / ofNat K 10000000) h
    have hl : (1 - C.s) + (C.s - ofNat K 1 / ofNat K 10000000) =
        1 - ofNat K 1 / ofNat K 10000000 := by
      simp only [sub_eq_add_neg]
      calc 1 + -C.s + (C.s + -(ofNat K 1 / ofNat K 10000000))
          = 1 + (-C.s + C.s) + -(ofNat K 1 / ofNat K 10000000) := by ac_rfl
        _ = 1 + -(ofNat K 1 / ofNat K 10000000) := by rw [neg_add_cancel, add_zero]
    have hr' : ofNat K 1 / ofNat K 10000000 + (C.s - ofNat K 1 / ofNat K 10000000) = C.s := by
      simp only [sub_eq_add_neg]
      calc ofNat K 1 / ofNat K 10000000 + (C.s + -(ofNat K 1 / ofNat K 10000000))
          = (ofNat K 1 / ofNat K 10000000 + -(ofNat K 1 / ofNat K 10000000)) + C.s := by ac_rfl
        _ = C.s := by rw [add_neg_cancel', zero_add']
    rw [hl, hr'] at h2; exact h2
  -- Upper bound 4 (1 + r₁) Z₁ ≤ 4 * (10005/10000) * (10/100) * R²
  have h1pr_le : 1 + C.r1 ≤ ofNat K 10005 / ofNat K 10000 := by
    have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
    have hadd : ofNat K 10000 / ofNat K 10000 + ofNat K 5 / ofNat K 10000 =
        ofNat K 10005 / ofNat K 10000 := by rw [← add_div, ← ofNat_add]
    rw [← hadd, ← h1eq]
    exact add_le_add_left 1 hr
  have h4Z1 : ofNat K 4 * (1 + C.r1) * C.Z.re ≤
      ofNat K 4 * (ofNat K 10005 / ofNat K 10000) * ((ofNat K 10 / ofNat K 100) * C.Rsq) := by
    have h1 := mul_le_mul_of_nonneg_left hZ1 (mul_nonneg (ofNat_nonneg 4) (add_nonneg zero_le_one C.r1_nonneg))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pr_le (ofNat_nonneg 4))
      (mul_nonneg (div_nonneg (ofNat_nonneg 10) h100) C.Rsq_nonneg)
    exact le_trans h1 h2
  -- Upper bound error term ≤ (1/10^6) * R²
  have herr : C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) ≤
      C.Rsq * (ofNat K 1 / ofNat K 1000000) :=
    mul_le_mul_of_nonneg_left (C.thm52_err_tiny hr) C.Rsq_nonneg
  -- Combine all three bounds
  have hcomb : C.Rsq * (1 - ofNat K 1 / ofNat K 10000000) -
      ofNat K 4 * (ofNat K 10005 / ofNat K 10000) * ((ofNat K 10 / ofNat K 100) * C.Rsq) -
      C.Rsq * (ofNat K 1 / ofNat K 1000000) ≤ C.Gamma.re := by
    have h1 := mul_le_mul_of_nonneg_left hs_ge C.Rsq_nonneg
    have h2 := add_le_add h1 (neg_le_neg h4Z1)
    have h3 := add_le_add h2 (neg_le_neg herr)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
    exact le_trans h3 h52
  -- Rational check: (1 - 1/10^7) - 4*(10005/10^4)*(10/100) - 1/10^6 ≥ 599/1000
  have hcoeff : ofNat K 599 / ofNat K 1000 ≤
      (1 - ofNat K 1 / ofNat K 10000000) -
      ofNat K 4 * (ofNat K 10005 / ofNat K 10000) * (ofNat K 10 / ofNat K 100) -
      ofNat K 1 / ofNat K 1000000 := by
    -- Express every term over 10^7
    have t1 : (1 : K) - ofNat K 1 / ofNat K 10000000 = ofNat K 9999999 / ofNat K 10000000 := by
      have h1 : (1 : K) = ofNat K 10000000 / ofNat K 10000000 := (div_self (ne_of_gt h10m)).symm
      rw [h1, ← sub_div, ← ofNat_sub (by omega)]
    have t2 : ofNat K 4 * (ofNat K 10005 / ofNat K 10000) * (ofNat K 10 / ofNat K 100) =
        ofNat K 4002000 / ofNat K 10000000 := by
      rw [mul_assoc, div_mul_div _ _ _ _ (ne_of_gt h10k) (ne_of_gt h100),
          mul_div_assoc, div_eq_div_iff (ne_of_gt (mul_pos h10k h100)) (ne_of_gt h10m),
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    have t3 : ofNat K 1 / ofNat K 1000000 = ofNat K 10 / ofNat K 10000000 := by
      rw [div_eq_div_iff (ne_of_gt h1m) (ne_of_gt h10m), ← ofNat_mul, ← ofNat_mul]
    have t0 : ofNat K 599 / ofNat K 1000 = ofNat K 5990000 / ofNat K 10000000 := by
      rw [div_eq_div_iff (ne_of_gt h1000) (ne_of_gt h10m), ← ofNat_mul, ← ofNat_mul]
    rw [t1, t2, t3, t0, ← sub_div, ← ofNat_sub (by omega), ← sub_div, ← ofNat_sub (by omega)]
    exact div_le_div_of_nonneg_right (ofNat_le_ofNat (by omega)) h10m
  have hfac := mul_le_mul_of_nonneg_right hcoeff C.Rsq_nonneg
  have hrw : ((1 - ofNat K 1 / ofNat K 10000000) -
      ofNat K 4 * (ofNat K 10005 / ofNat K 10000) * (ofNat K 10 / ofNat K 100) -
      ofNat K 1 / ofNat K 1000000) * C.Rsq =
      C.Rsq * (1 - ofNat K 1 / ofNat K 10000000) -
      ofNat K 4 * (ofNat K 10005 / ofNat K 10000) * ((ofNat K 10 / ofNat K 100) * C.Rsq) -
      C.Rsq * (ofNat K 1 / ofNat K 1000000) := by
    rw [sub_mul, sub_mul]; congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  rw [hrw] at hfac
  exact le_trans hfac hcomb

/-- **Theorem 54 Case 2 (`|Im(Γ)| ≤ 0.897 R²`)**:
    From `Re(Γ) ≥ 0.599 R²` and `|Γ| ≤ R²`, `Im(Γ)² ≤ (0.897 R²)²`. -/
theorem thm54_case2_im_Gamma_sq_le (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (halpha : C.alpha ≤ (ofNat K 12 / ofNat K 100) * C.r1)
    (hZ1 : C.Z.re ≤ (ofNat K 10 / ofNat K 100) * C.Rsq) :
    C.Gamma.im * C.Gamma.im ≤
    ((ofNat K 897 / ofNat K 1000) * C.Rsq) * ((ofNat K 897 / ofNat K 1000) * C.Rsq) := by
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have hre := C.thm54_case2_re_Gamma_ge hr halpha hZ1
  have habs := C.absC_Gamma_le_Rsq
  have hns : C.Gamma.re * C.Gamma.re + C.Gamma.im * C.Gamma.im ≤ C.Rsq * C.Rsq := by
    change normSq C.Gamma ≤ C.Rsq * C.Rsq
    rw [← absC_sq]
    exact le_trans (mul_le_mul_of_nonneg_left habs (absC_nonneg _))
      (mul_le_mul_of_nonneg_right habs C.Rsq_nonneg)
  have hre_nn : (0 : K) ≤ (ofNat K 599 / ofNat K 1000) * C.Rsq :=
    mul_nonneg (div_nonneg (ofNat_nonneg 599) h1000) C.Rsq_nonneg
  have hre2 : ((ofNat K 599 / ofNat K 1000) * C.Rsq) * ((ofNat K 599 / ofNat K 1000) * C.Rsq) ≤
      C.Gamma.re * C.Gamma.re :=
    le_trans (mul_le_mul_of_nonneg_left hre hre_nn)
      (mul_le_mul_of_nonneg_right hre (le_trans hre_nn hre))
  -- 0.599² + 0.897² = (358801 + 804609) / 10^6 = 1163410 / 10^6 ≥ 1
  have hpyth : C.Rsq * C.Rsq ≤
      ((ofNat K 599 / ofNat K 1000) * C.Rsq) * ((ofNat K 599 / ofNat K 1000) * C.Rsq) +
      ((ofNat K 897 / ofNat K 1000) * C.Rsq) * ((ofNat K 897 / ofNat K 1000) * C.Rsq) := by
    have hnum : (1 : K) ≤ (ofNat K 599 / ofNat K 1000) * (ofNat K 599 / ofNat K 1000) +
        (ofNat K 897 / ofNat K 1000) * (ofNat K 897 / ofNat K 1000) := by
      rw [div_mul_div _ _ _ _ (ne_of_gt h1000) (ne_of_gt h1000),
          div_mul_div _ _ _ _ (ne_of_gt h1000) (ne_of_gt h1000),
          ← add_div, le_div_iff (mul_pos h1000 h1000), one_mul',
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
      exact ofNat_le_ofNat (by omega)
    have h := mul_le_mul_of_nonneg_right hnum (sq_nonneg C.Rsq)
    rw [one_mul', right_distrib] at h
    have hrw : (ofNat K 599 / ofNat K 1000) * (ofNat K 599 / ofNat K 1000) * (C.Rsq * C.Rsq) +
        (ofNat K 897 / ofNat K 1000) * (ofNat K 897 / ofNat K 1000) * (C.Rsq * C.Rsq) =
        ((ofNat K 599 / ofNat K 1000) * C.Rsq) * ((ofNat K 599 / ofNat K 1000) * C.Rsq) +
        ((ofNat K 897 / ofNat K 1000) * C.Rsq) * ((ofNat K 897 / ofNat K 1000) * C.Rsq) := by
      congr 1 <;> ac_rfl
    rw [hrw] at h; exact h
  have hcomb := le_trans (add_le_add_right (C.Gamma.im * C.Gamma.im) hre2) (le_trans hns hpyth)
  have hsub := add_le_add_left (-(((ofNat K 599 / ofNat K 1000) * C.Rsq) * ((ofNat K 599 / ofNat K 1000) * C.Rsq))) hcomb
  rw [← add_assoc, neg_add_cancel, zero_add', ← add_assoc, neg_add_cancel, zero_add'] at hsub
  exact hsub

/-- **Theorem 54 Case 2 (`Re(W(1)) ≥ 0.598 R²`, unconditional in `Z₁ ≤ 0.10 R²`)**:
    Even without assuming `Z₁ ≥ 0`, `Re(W(1)) ≥ 0.598 R²` holds because
    `Z₁ + Re(Γ) ≥ R² s - (3 + 4 r₁) Z₁ - err ≥ 0.698 R²`. -/
theorem thm54_case2_re_W1_ge (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (halpha : C.alpha ≤ (ofNat K 12 / ofNat K 100) * C.r1)
    (hZ1 : C.Z.re ≤ (ofNat K 10 / ofNat K 100) * C.Rsq) :
    (ofNat K 598 / ofNat K 1000) * C.Rsq ≤ (C.W 1).re := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have h1m : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have h10m : (0 : K) < ofNat K 10000000 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  -- From thm52_real_c2_mu2 multiplied by mK:
  -- Z₁ + Re(Γ) ≥ R² s - (3 + 4 r₁) Z₁ - R² * err
  have h52 := mul_le_mul_of_nonneg_left (C.thm52_real_c2_mu2 hr_lt1) (le_of_lt C.mK_pos)
  rw [← C.re_Gamma_eq, mul_sub, mul_sub] at h52
  have hterm1 : C.mK * (C.r1 * C.r1 * C.s) = C.Rsq * C.s := by unfold Rsq; ac_rfl
  have hterm2 : C.mK * (ofNat K 4 * (1 + C.r1) * (C.cDiff * C.mu).re) =
      ofNat K 4 * (1 + C.r1) * C.Z.re := by rw [C.re_Z_eq]; ac_rfl
  have hterm3 : C.mK * (((1 + C.r1) * pow C.r1 4) / (ofNat K 2 * pow (1 - C.r1) 3)) =
      C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) := by
    have hr4 : pow C.r1 4 = (C.r1 * C.r1) * (C.r1 * C.r1) := by simp only [pow, one_mul']; ac_rfl
    unfold Rsq; rw [hr4, mul_div_assoc, mul_div_assoc]; congr 1; ac_rfl
  have h2eq : (1 + 1 : K) = ofNat K 2 := by simp [ofNat, zero_add']
  rw [h2eq, hterm1, hterm2, hterm3] at h52
  have hZG : C.Rsq * C.s - (ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re -
      C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) ≤
      C.Z.re + C.Gamma.re := by
    have hadd := add_le_add_left C.Z.re h52
    have hid : C.Z.re + (C.Rsq * C.s - ofNat K 4 * (1 + C.r1) * C.Z.re -
        C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3))) =
        C.Rsq * C.s - (ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re -
        C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) := by
      let E := C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3))
      change C.Z.re + (C.Rsq * C.s - ofNat K 4 * (1 + C.r1) * C.Z.re - E) =
             C.Rsq * C.s - (ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re - E
      have hcoef : ofNat K 4 * (1 + C.r1) * C.Z.re =
          C.Z.re + (ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re := by
        have h4 : ofNat K 4 * C.Z.re = C.Z.re + ofNat K 3 * C.Z.re := by
          have h4s : ofNat K 4 = (1 : K) + ofNat K 3 := by
            rw [← ofNat_one_eq (K := K), ← ofNat_add]
          rw [h4s, right_distrib, one_mul']
        rw [left_distrib (ofNat K 4) 1 C.r1, mul_one, right_distrib (ofNat K 4),
            right_distrib (ofNat K 3), h4, add_assoc]
      rw [hcoef, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      calc C.Z.re + (C.Rsq * C.s + (-C.Z.re + -((ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re)) + -E)
          = (C.Z.re + -C.Z.re) +
            (C.Rsq * C.s + -((ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re) + -E) := by ac_rfl
        _ = C.Rsq * C.s + -((ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re) + -E := by
            rw [add_neg_cancel', zero_add']
    rw [hid] at hadd; exact hadd
  -- Also Re(W(1)) ≥ (Z₁ + Re(Γ)) - |W(1) - (Z + Γ)|
  have hW1_ge : (C.Z.re + C.Gamma.re) - absC (C.W 1 - (C.Z + C.Gamma)) ≤ (C.W 1).re := by
    have h := neg_re_le_absC (C.W 1 - (C.Z + C.Gamma))
    change -((C.W 1).re - (C.Z.re + C.Gamma.re)) ≤ absC (C.W 1 - (C.Z + C.Gamma)) at h
    have h1 := add_le_add_right ((C.W 1).re - absC (C.W 1 - (C.Z + C.Gamma))) h
    simp only [sub_eq_add_neg, neg_add, neg_neg] at h1
    have hl : -(C.W 1).re + (C.Z.re + C.Gamma.re) + ((C.W 1).re + -absC (C.W 1 - (C.Z + C.Gamma))) =
        C.Z.re + C.Gamma.re + -absC (C.W 1 - (C.Z + C.Gamma)) := by
      calc -(C.W 1).re + (C.Z.re + C.Gamma.re) + ((C.W 1).re + -absC (C.W 1 - (C.Z + C.Gamma)))
          = (-(C.W 1).re + (C.W 1).re) + (C.Z.re + C.Gamma.re + -absC (C.W 1 - (C.Z + C.Gamma))) := by ac_rfl
        _ = C.Z.re + C.Gamma.re + -absC (C.W 1 - (C.Z + C.Gamma)) := by rw [neg_add_cancel, zero_add']
    have hr' : absC (C.W 1 - (C.Z + C.Gamma)) + ((C.W 1).re + -absC (C.W 1 - (C.Z + C.Gamma))) =
        (C.W 1).re := by
      calc absC (C.W 1 - (C.Z + C.Gamma)) + ((C.W 1).re + -absC (C.W 1 - (C.Z + C.Gamma)))
          = (absC (C.W 1 - (C.Z + C.Gamma)) + -absC (C.W 1 - (C.Z + C.Gamma))) + (C.W 1).re := by ac_rfl
        _ = (C.W 1).re := by rw [add_neg_cancel', zero_add']
    rw [hl, hr', ← sub_eq_add_neg] at h1
    exact h1
  -- Bound each piece: s ≥ 1 - 10⁻⁷, (3 + 4 r₁) Z₁ ≤ 4 * (10/100) * R², err ≤ 10⁻⁶ R², W1-Z-Γ ≤ 501/10⁶ R²
  have hs_ge : 1 - ofNat K 1 / ofNat K 10000000 ≤ C.s := by
    have h := C.thm54_case2_one_sub_s_le hr halpha
    have h2 := add_le_add_right (C.s - ofNat K 1 / ofNat K 10000000) h
    have hl : (1 - C.s) + (C.s - ofNat K 1 / ofNat K 10000000) =
        1 - ofNat K 1 / ofNat K 10000000 := by
      simp only [sub_eq_add_neg]
      calc 1 + -C.s + (C.s + -(ofNat K 1 / ofNat K 10000000))
          = 1 + (-C.s + C.s) + -(ofNat K 1 / ofNat K 10000000) := by ac_rfl
        _ = 1 + -(ofNat K 1 / ofNat K 10000000) := by rw [neg_add_cancel, add_zero]
    have hr' : ofNat K 1 / ofNat K 10000000 + (C.s - ofNat K 1 / ofNat K 10000000) = C.s := by
      simp only [sub_eq_add_neg]
      calc ofNat K 1 / ofNat K 10000000 + (C.s + -(ofNat K 1 / ofNat K 10000000))
          = (ofNat K 1 / ofNat K 10000000 + -(ofNat K 1 / ofNat K 10000000)) + C.s := by ac_rfl
        _ = C.s := by rw [add_neg_cancel', zero_add']
    rw [hl, hr'] at h2; exact h2
  have h34_le : ofNat K 3 + ofNat K 4 * C.r1 ≤ ofNat K 4 := by
    have h4r : ofNat K 4 * C.r1 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hr (ofNat_nonneg 4)
      have hle : ofNat K 4 * (ofNat K 5 / ofNat K 10000) ≤ 1 := by
        rw [mul_div_assoc, div_le_iff h10k, one_mul', ← ofNat_mul]
        exact ofNat_le_ofNat (by omega)
      exact le_trans h hle
    have h4split : ofNat K 3 + (1 : K) = ofNat K 4 := by
      rw [← ofNat_one_eq (K := K), ← ofNat_add]
    rw [← h4split]
    exact add_le_add_left (ofNat K 3) h4r
  have h34Z1 : (ofNat K 3 + ofNat K 4 * C.r1) * C.Z.re ≤
      ofNat K 4 * ((ofNat K 10 / ofNat K 100) * C.Rsq) := by
    have h1 := mul_le_mul_of_nonneg_left hZ1
      (add_nonneg (ofNat_nonneg 3) (mul_nonneg (ofNat_nonneg 4) C.r1_nonneg))
    have h2 := mul_le_mul_of_nonneg_right h34_le
      (mul_nonneg (div_nonneg (ofNat_nonneg 10) h100) C.Rsq_nonneg)
    exact le_trans h1 h2
  have herr1 := mul_le_mul_of_nonneg_left (C.thm52_err_tiny hr) C.Rsq_nonneg
  have herr2 := C.absC_W1_sub_Z_add_Gamma_tiny hr
  -- Combine: (1 - 10⁻⁷ - 4/10 - 10⁻⁶ - 501/10⁶) R² = (0.5994989) R² ≥ 0.598 R²
  have hcomb : C.Rsq * (1 - ofNat K 1 / ofNat K 10000000) -
      ofNat K 4 * ((ofNat K 10 / ofNat K 100) * C.Rsq) -
      C.Rsq * (ofNat K 1 / ofNat K 1000000) -
      (ofNat K 501 / ofNat K 1000000) * C.Rsq ≤ (C.W 1).re := by
    have h1 := mul_le_mul_of_nonneg_left hs_ge C.Rsq_nonneg
    have h2 := add_le_add (add_le_add (add_le_add h1 (neg_le_neg h34Z1)) (neg_le_neg herr1)) (neg_le_neg herr2)
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
        ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h2
    have h3 := add_le_add_right (-absC (C.W 1 - (C.Z + C.Gamma))) hZG
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h3
    exact le_trans (le_trans h2 h3) hW1_ge
  have hcoeff : ofNat K 598 / ofNat K 1000 ≤
      (1 - ofNat K 1 / ofNat K 10000000) - ofNat K 4 * (ofNat K 10 / ofNat K 100) -
      ofNat K 1 / ofNat K 1000000 - ofNat K 501 / ofNat K 1000000 := by
    have t1 : (1 : K) - ofNat K 1 / ofNat K 10000000 = ofNat K 9999999 / ofNat K 10000000 := by
      have h1 : (1 : K) = ofNat K 10000000 / ofNat K 10000000 := (div_self (ne_of_gt h10m)).symm
      rw [h1, ← sub_div, ← ofNat_sub (by omega)]
    have t2 : ofNat K 4 * (ofNat K 10 / ofNat K 100) = ofNat K 4000000 / ofNat K 10000000 := by
      rw [mul_div_assoc, div_eq_div_iff (ne_of_gt h100) (ne_of_gt h10m),
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    have t3 : ofNat K 1 / ofNat K 1000000 = ofNat K 10 / ofNat K 10000000 := by
      rw [div_eq_div_iff (ne_of_gt h1m) (ne_of_gt h10m), ← ofNat_mul, ← ofNat_mul]
    have t4 : ofNat K 501 / ofNat K 1000000 = ofNat K 5010 / ofNat K 10000000 := by
      rw [div_eq_div_iff (ne_of_gt h1m) (ne_of_gt h10m), ← ofNat_mul, ← ofNat_mul]
    have t0 : ofNat K 598 / ofNat K 1000 = ofNat K 5980000 / ofNat K 10000000 := by
      rw [div_eq_div_iff (ne_of_gt h1000) (ne_of_gt h10m), ← ofNat_mul, ← ofNat_mul]
    rw [t1, t2, t3, t4, t0, ← sub_div, ← ofNat_sub (by omega),
        ← sub_div, ← ofNat_sub (by omega), ← sub_div, ← ofNat_sub (by omega)]
    exact div_le_div_of_nonneg_right (ofNat_le_ofNat (by omega)) h10m
  have hfac := mul_le_mul_of_nonneg_right hcoeff C.Rsq_nonneg
  have hrw : ((1 - ofNat K 1 / ofNat K 10000000) - ofNat K 4 * (ofNat K 10 / ofNat K 100) -
      ofNat K 1 / ofNat K 1000000 - ofNat K 501 / ofNat K 1000000) * C.Rsq =
      C.Rsq * (1 - ofNat K 1 / ofNat K 10000000) -
      ofNat K 4 * ((ofNat K 10 / ofNat K 100) * C.Rsq) -
      C.Rsq * (ofNat K 1 / ofNat K 1000000) -
      (ofNat K 501 / ofNat K 1000000) * C.Rsq := by
    rw [sub_mul, sub_mul, sub_mul]; congr 1
    · congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl
  rw [hrw] at hfac
  exact le_trans hfac hcomb

/-- **Theorem 54 Case 2 (`|W(1)| ≥ 0.50 |Z|` whenever `|Z| ≤ 1.19 R²`)**:
    Follows directly from `|W(1)| ≥ Re(W(1)) ≥ 0.598 R² ≥ 0.50 * 1.19 R² ≥ 0.50 |Z|`. -/
theorem thm54_case2_W1_ge_half_Z (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (halpha : C.alpha ≤ (ofNat K 12 / ofNat K 100) * C.r1)
    (hZ1 : C.Z.re ≤ (ofNat K 10 / ofNat K 100) * C.Rsq)
    (hZ_le : absC C.Z ≤ (ofNat K 119 / ofNat K 100) * C.Rsq) :
    (ofNat K 50 / ofNat K 100) * absC C.Z ≤ absC (C.W 1) := by
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have h1 := mul_le_mul_of_nonneg_left hZ_le (div_nonneg (ofNat_nonneg 50) h100)
  have h2 : (ofNat K 50 / ofNat K 100) * (ofNat K 119 / ofNat K 100) ≤
      ofNat K 598 / ofNat K 1000 := by
    rw [div_mul_div _ _ _ _ (ne_of_gt h100) (ne_of_gt h100),
        div_le_div_iff_pos (mul_pos h100 h100) h1000,
        ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  have h3 : (ofNat K 50 / ofNat K 100) * ((ofNat K 119 / ofNat K 100) * C.Rsq) ≤
      (ofNat K 598 / ofNat K 1000) * C.Rsq := by
    have hrw : (ofNat K 50 / ofNat K 100) * ((ofNat K 119 / ofNat K 100) * C.Rsq) =
        ((ofNat K 50 / ofNat K 100) * (ofNat K 119 / ofNat K 100)) * C.Rsq := by ac_rfl
    rw [hrw]
    exact mul_le_mul_of_nonneg_right h2 C.Rsq_nonneg
  exact le_trans h1 (le_trans h3 (le_trans (C.thm54_case2_re_W1_ge hr halpha hZ1) (re_le_absC _)))

end NormConfig

end BorceaP1
