/-
  BorceaP1/EndToEndPolynomialBridges.lean

  End-to-end concrete polynomial, Gauss–Lucas, Walsh two-circle, Theorem 49 local
  stability, and Theorem 54 Case 1a-B bridges directly on `NormConfig K m` over
  any `OrderedFieldWithSqrt K`:

  1. Concrete Polynomial & Derivative Bridge (`fprodC`, `polyEval`, `derivFactorEval`, `F`):
     - `polyEval_at_b_absC`: `|P(b)| = r₁ ∏_{j=2}^n |b - z_j|`
     - `derivFactorEval_at_a_absC`: `|P'(a)| = n ∏_{k=1}^m |a - ζ_k|`
     - `derivFactorEval_along_segment`: `P'(a - c t) = P'(a) · F(t)`
     - `absC_F_one_eq_ratio`: `|F(1)| = |P'(b)| / |P'(a)|`
     - `poly_E7_ratio_sq_bound`: `(|P(b)| / (r₁ |P'(a)|))² ≤ ((n - r₁)/m)^(2m) · s^m / n²`
  2. Exact Algebraic Gauss–Lucas & Walsh Two-Circle Theorem (Lemma 2.1(b) / Regime IV):
     - `gauss_lucas_halfplane_nonzero`: half-plane separation implies `∑ 1/(w - z_j) ≠ 0`
     - `mobius_disk_normSq_identity` & `mobius_disk_inversion_iff`: exact Möbius disk inversion
     - `walsh_two_circle_disk_containment`: `|w - b| > R` and `1/(w - a) + ∑ 1/(w - z_j) = 0`
       implies `|n w - (m a + b)| ≤ R`
     - `walsh_two_circle_forces_close_to_a`: `|w - b| > n - r₁` forces `|w - a| ≤ 1`
     - `walsh_two_circle_all_crit_in_majority_disk`: every critical point of `NormConfig`
       satisfying `∑_{j=0}^m 1/(ζ_k - z_j) = 0` must lie in `|ζ_k - b| ≤ n - r₁`
       (and strictly `< n / 2` when `r₁ > n / 2`)
  3. Theorem 49 Local Stability & Theorem 54 Case 1a-B Algebraic Closure:
     - `thm49_local_re_cmu_ge_413`: `|r₁ - 1| ≤ 0.03`, `|ε_b - 1| ≤ 0.03`, `s ≥ 0.97`
       implies `Re(c μ) ≥ 0.413`
     - `thm54_case1aB_Z1_ge_265`: `r₁ ≤ 0.0005`, `Z₁ ≥ 0`, `|W(1)| ≤ 0.15 |Z|`
       implies `Z₁ ≥ 0.265 R²`
-/

import BorceaP1.MainTheorem
import BorceaP1.LinearLowerBounds
import BorceaP1.Theorem54Closure

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx NormConfig

private theorem mul_le_mul {K : Type} [OrderedField K] {a b c d : K}
    (h1 : a ≤ b) (h2 : c ≤ d) (hc : (0 : K) ≤ c) (hb : (0 : K) ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

private theorem le_of_mul_le_mul_left {K : Type} [OrderedField K] {a b c : K}
    (h : c * a ≤ c * b) (hc : (0 : K) < c) : a ≤ b := by
  have hinv : (0 : K) ≤ (1 : K) / c := div_nonneg (le_of_lt zero_lt_one) hc
  have hm := mul_le_mul_of_nonneg_left h hinv
  rw [← mul_assoc, ← mul_assoc, div_mul_cancel (ne_of_gt hc), one_mul', one_mul'] at hm
  exact hm

private theorem sub_le_sub_right {K : Type} [OrderedField K] {a b : K} (c : K) (h : a ≤ b) :
    a - c ≤ b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_right (-c) h

private theorem not_lt_of_ge {K : Type} [OrderedField K] {a b : K} (h : b ≤ a) : ¬ a < b :=
  fun hlt => lt_irrefl a (lt_of_lt_of_le hlt h)

private theorem ofNat_succ {K : Type} [OrderedField K] (n : Nat) :
    ofNat K (n + 1) = ofNat K n + 1 := rfl

private theorem fprod_one {K : Type} [OrderedField K] (n : Nat) :
    fprod n (fun _ => (1 : K)) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fprod]; rw [ih, mul_one]

/-! ## Section 1: Concrete Complex Products & Polynomial Evaluation Bridge -/

section ComplexProd

variable {K : Type} [OrderedField K]

/-- Finite product in `Cx K`. -/
def fprodC : (n : Nat) → (Fin n → Cx K) → Cx K
  | 0, _ => 1
  | n + 1, f => fprodC n (fun i => f i.castSucc) * f (Fin.last n)

theorem fprodC_congr {n : Nat} {f g : Fin n → Cx K} (h : ∀ i, f i = g i) :
    fprodC n f = fprodC n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [fprodC]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem fprodC_mul {n : Nat} (f g : Fin n → Cx K) :
    fprodC n (fun i => f i * g i) = fprodC n f * fprodC n g := by
  induction n with
  | zero => simp only [fprodC]; exact (one_mulC 1).symm
  | succ k ih =>
      simp only [fprodC]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rw [mul_assocC, mul_assocC]
      congr 1
      rw [← mul_assocC, mul_commC (fprodC k (fun i => g i.castSucc)), mul_assocC]

theorem fprodC_succ_zero (m : Nat) (f : Fin (m + 1) → Cx K) :
    fprodC (m + 1) f = f ⟨0, Nat.zero_lt_succ m⟩ * fprodC m (fun j => f j.succ) := by
  induction m with
  | zero =>
      simp only [fprodC, one_mulC, mul_oneC]
      rfl
  | succ k ih =>
      have h1 : fprodC (k + 2) f = fprodC (k + 1) (fun j => f j.castSucc) * f (Fin.last (k + 1)) := rfl
      have h2 : fprodC (k + 1) (fun j => f j.succ) =
          fprodC k (fun j => f j.castSucc.succ) * f (Fin.last k).succ := rfl
      rw [h1, ih (fun j => f j.castSucc), h2, mul_assocC]
      rfl

theorem fprodC_ne_zero {n : Nat} {f : Fin n → Cx K} (hf : ∀ i, f i ≠ 0) :
    fprodC n f ≠ 0 := by
  induction n with
  | zero =>
      simp only [fprodC]
      intro h
      have hre := congrArg Cx.re h
      exact zero_ne_one hre.symm
  | succ k ih =>
      simp only [fprodC]
      intro hprod
      have hns := congrArg normSq hprod
      rw [normSq_mul] at hns
      have h0 : normSq (0 : Cx K) = 0 := by
        unfold normSq; change 0 * 0 + 0 * 0 = 0; rw [zero_mul, add_zero]
      rw [h0] at hns
      have h1 : (0 : K) < normSq (fprodC k (fun i => f i.castSucc)) :=
        normSq_pos (ih (fun i => hf i.castSucc))
      have h2 : (0 : K) < normSq (f (Fin.last k)) := normSq_pos (hf (Fin.last k))
      exact ne_of_gt (mul_pos h1 h2) hns

/-- Monic complex polynomial evaluation `P(w) = ∏_{j=0}^{n-1} (w - z_j)`. -/
def polyEval {n : Nat} (z : Fin n → Cx K) (w : Cx K) : Cx K :=
  fprodC n (fun j => w - z j)

/-- Factored derivative evaluation `P'(w) = (m + 1) ∏_{k=0}^{m-1} (w - ζ_k)`. -/
def derivFactorEval {m : Nat} (zeta : Fin m → Cx K) (w : Cx K) : Cx K :=
  smul (ofNat K (m + 1)) (fprodC m (fun k => w - zeta k))

end ComplexProd

section PolyBridge

variable {K : Type} [OrderedFieldWithSqrt K]

theorem absC_fprodC : ∀ {n : Nat} (f : Fin n → Cx K),
    absC (fprodC n f) = fprod n (fun i => absC (f i))
  | 0, _ => absC_one
  | n + 1, f => by
      simp only [fprodC, fprod]
      rw [absC_mul, absC_fprodC (fun i => f i.castSucc)]

namespace NormConfig

variable {m : Nat} (C : NormConfig K m)

/-- Normalized derivative ratio polynomial `F(t) = ∏_{k=1}^m (1 - t w_k)` where `w_k = c q_k`. -/
def F (t : K) : Cx K :=
  fprodC m (fun k => (1 : Cx K) - smul t (C.wk k))

theorem polyEval_at_b_absC :
    absC (polyEval C.z C.b) = C.r1 * fprod m (fun j => absC (C.b - C.z j.succ)) := by
  unfold polyEval
  rw [fprodC_succ_zero, absC_mul, absC_fprodC, C.hz0]
  have hneg : C.b - ofReal C.a = -(ofReal C.a - C.b) := by
    apply Cx.ext
    · change C.b.re - C.a = -(C.a - C.b.re)
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    · change C.b.im - 0 = -(0 - C.b.im)
      rw [sub_zero, zero_sub, neg_neg]
  rw [hneg, absC_neg]
  rfl

theorem derivFactorEval_at_a_absC :
    absC (derivFactorEval C.zeta (ofReal C.a)) =
    C.nK * fprod m (fun k => absC (ofReal C.a - C.zeta k)) := by
  unfold derivFactorEval
  rw [absC_smul (le_of_lt C.nK_pos), absC_fprodC]

theorem derivFactorEval_at_a_ne_zero :
    derivFactorEval C.zeta (ofReal C.a) ≠ 0 := by
  intro h
  have habs := congrArg absC h
  rw [C.derivFactorEval_at_a_absC, absC_zero] at habs
  have hprod_pos : (0 : K) < fprod m (fun k => absC (ofReal C.a - C.zeta k)) :=
    fprod_pos (fun k => lt_trans zero_lt_one (C.hsep k))
  exact ne_of_gt (mul_pos C.nK_pos hprod_pos) habs

/-- Exact polynomial identity `P'(a - c t) = P'(a) · F(t)` for every `t ∈ K`. -/
theorem derivFactorEval_along_segment (t : K) :
    derivFactorEval C.zeta (ofReal C.a - smul t C.cDiff) =
    derivFactorEval C.zeta (ofReal C.a) * C.F t := by
  unfold derivFactorEval F
  have hsmul : ∀ (s : K) (z w : Cx K), smul s (z * w) = smul s z * w := by
    intro s z w
    apply Cx.ext
    · change s * (z.re * w.re - z.im * w.im) = (s * z.re) * w.re - (s * z.im) * w.im
      rw [mul_sub, mul_assoc, mul_assoc]
    · change s * (z.re * w.im + z.im * w.re) = (s * z.re) * w.im + (s * z.im) * w.re
      rw [left_distrib, mul_assoc, mul_assoc]
  rw [← hsmul, ← fprodC_mul]
  congr 1
  apply fprodC_congr
  intro k
  have hfac : (ofReal C.a - C.zeta k) * ((1 : Cx K) - smul t (C.wk k)) =
      (ofReal C.a - C.zeta k) - smul t C.cDiff := by
    rw [mul_subC, mul_oneC]
    congr 1
    have hsmul_r : ∀ (s : K) (z w : Cx K), z * smul s w = smul s (z * w) := by
      intro s z w
      apply Cx.ext
      · change z.re * (s * w.re) - z.im * (s * w.im) = s * (z.re * w.re - z.im * w.im)
        rw [mul_sub]; congr 1 <;> ac_rfl
      · change z.re * (s * w.im) + z.im * (s * w.re) = s * (z.re * w.im + z.im * w.re)
        rw [left_distrib]; congr 1 <;> ac_rfl
    rw [hsmul_r]
    congr 1
    change (ofReal C.a - C.zeta k) * (C.cDiff * Cx.inv (ofReal C.a - C.zeta k)) = C.cDiff
    rw [mul_commC C.cDiff, ← mul_assocC, mul_inv_cancelC (C.a_sub_zeta_ne_zero k), one_mulC]
  rw [hfac]
  apply Cx.ext
  · change (C.a - t * C.cDiff.re) - (C.zeta k).re = (C.a - (C.zeta k).re) - t * C.cDiff.re
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
  · change (0 - t * C.cDiff.im) - (C.zeta k).im = (0 - (C.zeta k).im) - t * C.cDiff.im
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl

/-- Exact endpoint ratio identity `|F(1)| = |P'(b)| / |P'(a)|` (Lemma 2.1(f)). -/
theorem absC_F_one_eq_ratio :
    absC (C.F 1) =
    absC (derivFactorEval C.zeta C.b) / absC (derivFactorEval C.zeta (ofReal C.a)) := by
  have h1 := C.derivFactorEval_along_segment 1
  have hab : ofReal C.a - smul 1 C.cDiff = C.b := by
    apply Cx.ext
    · change C.a - 1 * (C.a - C.b.re) = C.b.re
      rw [one_mul', sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    · change 0 - 1 * (0 - C.b.im) = C.b.im
      rw [one_mul', zero_sub, zero_sub, neg_neg]
  rw [hab] at h1
  have habs := congrArg absC h1
  rw [absC_mul] at habs
  have hpos : (0 : K) < absC (derivFactorEval C.zeta (ofReal C.a)) := by
    have hns := normSq_pos C.derivFactorEval_at_a_ne_zero
    exact sqrt_pos hns
  rw [eq_comm, div_eq_iff (ne_of_gt hpos), mul_comm]
  exact habs

/-- **Concrete Polynomial E7 Bound (Lemma 2.1(e))**:
    Directly on `polyEval` and `derivFactorEval`:
    `(|P(b)| / (r₁ |P'(a)|))² ≤ ((n - r₁)/m)^(2m) · s^m / n²`. -/
theorem poly_E7_ratio_sq_bound :
    let ratio := absC (polyEval C.z C.b) / (C.r1 * absC (derivFactorEval C.zeta (ofReal C.a)))
    ratio * ratio ≤
    (pow ((C.nK - C.r1) / C.mK) m * pow ((C.nK - C.r1) / C.mK) m) * pow C.s m / (C.nK * C.nK) := by
  intro ratio
  have hpa_pos : (0 : K) < absC (derivFactorEval C.zeta (ofReal C.a)) :=
    sqrt_pos (normSq_pos C.derivFactorEval_at_a_ne_zero)
  have hden_pos : (0 : K) < C.r1 * absC (derivFactorEval C.zeta (ofReal C.a)) :=
    mul_pos C.r1_pos hpa_pos
  have hprod_a_pos : (0 : K) < fprod m (fun k => absC (ofReal C.a - C.zeta k)) :=
    fprod_pos (fun k => lt_trans zero_lt_one (C.hsep k))
  have hq_prod_eq : fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (ofReal C.a - C.zeta k)) = 1 := by
    rw [← fprod_mul]
    have h1 : fprod m (fun k => absC (C.q k) * absC (ofReal C.a - C.zeta k)) = fprod m (fun _ => (1 : K)) := by
      apply fprod_congr; intro k
      rw [C.absC_q k, div_mul_cancel (ne_of_gt (lt_trans zero_lt_one (C.hsep k)))]
    rw [h1]; exact fprod_one m
  have hratio_eq : ratio =
      fprod m (fun j => absC (C.b - C.z j.succ)) * fprod m (fun k => absC (C.q k)) / C.nK := by
    change absC (polyEval C.z C.b) / (C.r1 * absC (derivFactorEval C.zeta (ofReal C.a))) = _
    rw [C.polyEval_at_b_absC, C.derivFactorEval_at_a_absC]
    rw [div_eq_div_iff (ne_of_gt (mul_pos C.r1_pos (mul_pos C.nK_pos hprod_a_pos))) C.nK_ne_zero]
    calc C.r1 * fprod m (fun j => absC (C.b - C.z j.succ)) * C.nK
        = C.r1 * fprod m (fun j => absC (C.b - C.z j.succ)) * C.nK * 1 := (mul_one _).symm
      _ = C.r1 * fprod m (fun j => absC (C.b - C.z j.succ)) * C.nK *
          (fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (ofReal C.a - C.zeta k))) := by
          rw [hq_prod_eq]
      _ = fprod m (fun j => absC (C.b - C.z j.succ)) * fprod m (fun k => absC (C.q k)) *
          (C.r1 * (C.nK * fprod m (fun k => absC (ofReal C.a - C.zeta k)))) := by ac_rfl
  rw [hratio_eq, div_mul_div _ _ _ _ C.nK_ne_zero C.nK_ne_zero]
  apply div_le_div_of_nonneg_right _ (mul_pos C.nK_pos C.nK_pos)
  have hbz_le : fprod m (fun j => absC (C.b - C.z j.succ)) ≤ pow ((C.nK - C.r1) / C.mK) m := by
    have hcongr : fprod m (fun j => absC (C.b - C.z j.succ)) =
        fprod m (fun j => absC (C.z j.succ - C.b)) := by
      apply fprod_congr; intro j
      have : C.b - C.z j.succ = -(C.z j.succ - C.b) := by
        apply Cx.ext
        · change C.b.re - (C.z j.succ).re = -((C.z j.succ).re - C.b.re)
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        · change C.b.im - (C.z j.succ).im = -((C.z j.succ).im - C.b.im)
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [this, absC_neg]
    rw [hcongr]
    exact C.lemma21e_prod_b_sub_z_le
  have hbz_nn : (0 : K) ≤ fprod m (fun j => absC (C.b - C.z j.succ)) :=
    fprod_nonneg (fun _ => absC_nonneg _)
  have hbz_sq : fprod m (fun j => absC (C.b - C.z j.succ)) * fprod m (fun j => absC (C.b - C.z j.succ)) ≤
      pow ((C.nK - C.r1) / C.mK) m * pow ((C.nK - C.r1) / C.mK) m :=
    mul_le_mul hbz_le hbz_le hbz_nn (le_trans hbz_nn hbz_le)
  have hq_sq : fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k)) ≤ pow C.s m := by
    have h := C.lemma21e_prod_q_sq_le
    simp only [pow, one_mul'] at h
    exact h
  have hq_sq_nn : (0 : K) ≤ fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k)) :=
    mul_nonneg (fprod_nonneg (fun _ => absC_nonneg _)) (fprod_nonneg (fun _ => absC_nonneg _))
  have hrearr :
      (fprod m (fun j => absC (C.b - C.z j.succ)) * fprod m (fun k => absC (C.q k))) *
      (fprod m (fun j => absC (C.b - C.z j.succ)) * fprod m (fun k => absC (C.q k))) =
      (fprod m (fun j => absC (C.b - C.z j.succ)) * fprod m (fun j => absC (C.b - C.z j.succ))) *
      (fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k))) := by ac_rfl
  rw [hrearr]
  exact mul_le_mul hbz_sq hq_sq hq_sq_nn (le_trans (mul_nonneg hbz_nn hbz_nn) hbz_sq)

end NormConfig

end PolyBridge

/-! ## Section 2: Exact Algebraic Gauss–Lucas & Walsh Two-Circle Theorem (Lemma 2.1(b)) -/

section GaussLucasWalsh

variable {K : Type} [OrderedFieldWithSqrt K]

/-- **Gauss–Lucas Open Half-Plane Exclusion**:
    If `w` lies strictly on one side of a line separating it from all roots `z_j`
    (`∀ j, 0 < Re(conj(η) (w - z_j))`), then `∑_j 1 / (w - z_j) ≠ 0`. -/
theorem gauss_lucas_halfplane_nonzero {n : Nat} (hn : 0 < n)
    (z : Fin n → Cx K) (w eta : Cx K)
    (hsep : ∀ j : Fin n, (0 : K) < (conj eta * (w - z j)).re) :
    fsumC n (fun j => Cx.inv (w - z j)) ≠ 0 := by
  intro hzero
  have hmul : eta * fsumC n (fun j => Cx.inv (w - z j)) = 0 := by
    rw [hzero]
    apply Cx.ext
    · change eta.re * 0 - eta.im * 0 = 0; rw [mul_zero, mul_zero, sub_zero]
    · change eta.re * 0 + eta.im * 0 = 0; rw [mul_zero, mul_zero, add_zero]
  rw [← fsumC_mul_left] at hmul
  have hre := congrArg Cx.re hmul
  rw [fsumC_re] at hre
  have hterm_pos : ∀ j : Fin n, (0 : K) < (eta * Cx.inv (w - z j)).re := by
    intro j
    have hwz_ne : w - z j ≠ 0 := by
      intro h0
      have hhj := hsep j
      rw [h0] at hhj
      have hzero_re : (conj eta * (0 : Cx K)).re = 0 := by
        change eta.re * 0 - (-eta.im) * 0 = 0; rw [mul_zero, mul_zero, sub_zero]
      rw [hzero_re] at hhj
      exact lt_irrefl 0 hhj
    have hns_pos : (0 : K) < normSq (w - z j) := normSq_pos hwz_ne
    have hre_eq : (eta * Cx.inv (w - z j)).re = (conj eta * (w - z j)).re / normSq (w - z j) := by
      change eta.re * ((w - z j).re / normSq (w - z j)) -
             eta.im * ((-(w - z j).im) / normSq (w - z j)) =
             (eta.re * (w - z j).re - (-eta.im) * (w - z j).im) / normSq (w - z j)
      rw [mul_div_assoc, mul_div_assoc, ← sub_div]
      congr 1
      rw [mul_neg, neg_mul]
    rw [hre_eq]
    exact div_pos (hsep j) hns_pos
  have hsum_pos : (0 : K) < fsum n (fun j => (eta * Cx.inv (w - z j)).re) := by
    cases n with
    | zero => omega
    | succ k =>
        rw [fsum_succ_zero]
        have h0 := hterm_pos ⟨0, Nat.zero_lt_succ k⟩
        have hrest : (0 : K) ≤ fsum k (fun j => (eta * Cx.inv (w - z j.succ)).re) :=
          fsum_nonneg (fun j => le_of_lt (hterm_pos j.succ))
        exact lt_of_lt_of_le h0 (by
          have h := add_le_add_left (eta * Cx.inv (w - z ⟨0, Nat.zero_lt_succ k⟩)).re hrest
          rw [add_zero] at h; exact h)
  exact ne_of_gt hsum_pos hre

/-- **Exact Möbius Disk-Inversion Identity**:
    `|d̄ w - R²|² - R² |d - w|² = (|d|² - R²)(|w|² - R²)`. -/
theorem mobius_disk_normSq_identity (d w : Cx K) (R : K) :
    normSq (conj d * w - ofReal (R * R)) - (R * R) * normSq (d - w) =
    (normSq d - R * R) * (normSq w - R * R) := by
  have h1 : normSq (conj d * w - ofReal (R * R)) =
      normSq d * normSq w - (1 + 1) * (R * R) * (d.re * w.re + d.im * w.im) + (R * R) * (R * R) := by
    have hre : (conj d * w - ofReal (R * R)).re = (d.re * w.re + d.im * w.im) - R * R := by
      change (d.re * w.re - (-d.im) * w.im) - R * R = _
      rw [neg_mul, sub_eq_add_neg (d.re * w.re), neg_neg]
    have him : (conj d * w - ofReal (R * R)).im = d.re * w.im - d.im * w.re := by
      change (d.re * w.im + (-d.im) * w.re) - 0 = _
      rw [sub_zero, neg_mul, ← sub_eq_add_neg]
    unfold normSq
    rw [hre, him]
    have hns_prod : (d.re * w.re + d.im * w.im) * (d.re * w.re + d.im * w.im) +
        (d.re * w.im - d.im * w.re) * (d.re * w.im - d.im * w.re) =
        (d.re * d.re + d.im * d.im) * (w.re * w.re + w.im * w.im) := by
      rw [left_distrib, right_distrib, right_distrib,
          mul_sub, sub_mul, sub_mul,
          left_distrib, right_distrib, right_distrib]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      have hc : (d.re * w.re) * (d.im * w.im) = (d.re * w.im) * (d.im * w.re) := by ac_rfl
      have hd : (d.im * w.im) * (d.re * w.re) = (d.im * w.re) * (d.re * w.im) := by ac_rfl
      rw [hc, hd]
      calc (d.re * w.re) * (d.re * w.re) + (d.im * w.re) * (d.re * w.im) +
           ((d.re * w.im) * (d.im * w.re) + (d.im * w.im) * (d.im * w.im)) +
           ((d.re * w.im) * (d.re * w.im) + -((d.im * w.re) * (d.re * w.im)) +
            (-((d.re * w.im) * (d.im * w.re)) + (d.im * w.re) * (d.im * w.re)))
          = ((d.re * w.re) * (d.re * w.re) + (d.im * w.im) * (d.im * w.im) +
             (d.re * w.im) * (d.re * w.im) + (d.im * w.re) * (d.im * w.re)) +
            (((d.re * w.im) * (d.im * w.re) + -((d.re * w.im) * (d.im * w.re))) +
             ((d.im * w.re) * (d.re * w.im) + -((d.im * w.re) * (d.re * w.im)))) := by ac_rfl
        _ = (d.re * w.re) * (d.re * w.re) + (d.im * w.im) * (d.im * w.im) +
            (d.re * w.im) * (d.re * w.im) + (d.im * w.re) * (d.im * w.re) := by
            rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
        _ = (d.re * d.re) * (w.re * w.re) + (d.im * d.im) * (w.re * w.re) +
            ((d.re * d.re) * (w.im * w.im) + (d.im * d.im) * (w.im * w.im)) := by ac_rfl
    have hsq_sub : ∀ (A B : K), (A - B) * (A - B) = A * A - (1 + 1) * B * A + B * B := by
      intro A B
      rw [mul_sub, sub_mul, sub_mul, right_distrib, one_mul', right_distrib,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_add, neg_neg, mul_comm B A]
      ac_rfl
    rw [hsq_sub (d.re * w.re + d.im * w.im) (R * R)]
    rw [← hns_prod]
    rw [sub_eq_add_neg, sub_eq_add_neg]
    simp only [sub_eq_add_neg]
    ac_rfl
  have h2 : normSq (d - w) = normSq d - (1 + 1) * (d.re * w.re + d.im * w.im) + normSq w := by
    unfold normSq
    change (d.re - w.re) * (d.re - w.re) + (d.im - w.im) * (d.im - w.im) = _
    have hsq_sub : ∀ (A B : K), (A - B) * (A - B) = A * A - (1 + 1) * (A * B) + B * B := by
      intro A B
      rw [mul_sub, sub_mul, sub_mul, right_distrib, one_mul',
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_add, neg_neg, mul_comm B A]
      ac_rfl
    rw [hsq_sub d.re w.re, hsq_sub d.im w.im, left_distrib,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    ac_rfl
  rw [h1, h2, left_distrib (R * R), mul_sub (R * R), mul_sub (normSq d - R * R), sub_mul, sub_mul]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have hcancel : (R * R) * ((1 + 1) * (d.re * w.re + d.im * w.im)) =
      (1 + 1) * (R * R) * (d.re * w.re + d.im * w.im) := by ac_rfl
  rw [hcancel]
  calc normSq d * normSq w + -((1 + 1) * (R * R) * (d.re * w.re + d.im * w.im)) + (R * R) * (R * R) +
       (-((R * R) * normSq d) + (1 + 1) * (R * R) * (d.re * w.re + d.im * w.im) + -((R * R) * normSq w))
      = (normSq d * normSq w + -((R * R) * normSq w) + -((R * R) * normSq d) + (R * R) * (R * R)) +
        ((1 + 1) * (R * R) * (d.re * w.re + d.im * w.im) + -((1 + 1) * (R * R) * (d.re * w.re + d.im * w.im))) := by ac_rfl
    _ = normSq d * normSq w + -((R * R) * normSq w) + -((R * R) * normSq d) + (R * R) * (R * R) := by
        rw [add_neg_cancel', add_zero]
    _ = normSq d * normSq w + -(R * R * normSq w) + (-(normSq d * (R * R)) + R * R * (R * R)) := by ac_rfl

/-- **Exact Möbius Disk Inversion Equivalence**:
    For `0 ≤ R < |d|` and `w ≠ d`,
    `|w| ≤ R ↔ |1/(d - w) - d̄/(|d|² - R²)| ≤ R / (|d|² - R²)`. -/
theorem mobius_disk_inversion_iff {d w : Cx K} {R : K}
    (hR : (0 : K) ≤ R) (hdR : R < absC d) (hwd : d - w ≠ 0) :
    absC w ≤ R ↔
    absC (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) ≤ R / (normSq d - R * R) := by
  have hden_pos : (0 : K) < normSq d - R * R := by
    rw [sub_pos, ← absC_sq d]
    have hd_pos : (0 : K) < absC d := lt_of_le_of_lt hR hdR
    calc R * R ≤ R * absC d := mul_le_mul_of_nonneg_left (le_of_lt hdR) hR
      _ < absC d * absC d := mul_lt_mul_of_pos_right hdR hd_pos
  have hden_ne : normSq d - R * R ≠ 0 := ne_of_gt hden_pos
  have hdw_pos : (0 : K) < absC (d - w) := sqrt_pos (normSq_pos hwd)
  have halg : (d - w) * smul (normSq d - R * R)
      (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) =
      conj d * w - ofReal (R * R) := by
    have hsmul_sub : ∀ (s : K) (x y : Cx K), smul s (x - y) = smul s x - smul s y := by
      intro s x y; apply Cx.ext
      · change s * (x.re - y.re) = s * x.re - s * y.re; exact mul_sub ..
      · change s * (x.im - y.im) = s * x.im - s * y.im; exact mul_sub ..
    have hsmul_mul : ∀ (s t : K) (x : Cx K), smul s (smul t x) = smul (s * t) x := by
      intro s t x; apply Cx.ext
      · change s * (t * x.re) = (s * t) * x.re; exact (mul_assoc ..).symm
      · change s * (t * x.im) = (s * t) * x.im; exact (mul_assoc ..).symm
    have hsmul_one : ∀ (x : Cx K), smul (1 : K) x = x := by
      intro x; apply Cx.ext
      · change 1 * x.re = x.re; exact one_mul' _
      · change 1 * x.im = x.im; exact one_mul' _
    have hmul_smul : ∀ (s : K) (x y : Cx K), x * smul s y = smul s (x * y) := by
      intro s x y; apply Cx.ext
      · change x.re * (s * y.re) - x.im * (s * y.im) = s * (x.re * y.re - x.im * y.im)
        rw [mul_sub]; congr 1 <;> ac_rfl
      · change x.re * (s * y.im) + x.im * (s * y.re) = s * (x.re * y.im + x.im * y.re)
        rw [left_distrib]; congr 1 <;> ac_rfl
    rw [hsmul_sub, hsmul_mul, mul_div_assoc, mul_one, div_self hden_ne, hsmul_one,
        mul_subC, hmul_smul, mul_inv_cancelC hwd]
    apply Cx.ext
    · change (normSq d - R * R) * 1 - ((d.re - w.re) * d.re - (d.im - w.im) * (-d.im)) =
             (d.re * w.re - (-d.im) * w.im) - R * R
      unfold normSq
      rw [mul_one, sub_mul, sub_mul, mul_neg, mul_neg, neg_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hre_c : d.re * d.re + d.im * d.im + -(R * R) +
          (-(d.re * d.re) + w.re * d.re + (-(d.im * d.im) + w.im * d.im)) =
          d.re * w.re + d.im * w.im + -(R * R) := by
        calc d.re * d.re + d.im * d.im + -(R * R) +
             (-(d.re * d.re) + w.re * d.re + (-(d.im * d.im) + w.im * d.im))
            = (w.re * d.re + w.im * d.im + -(R * R)) +
              ((d.re * d.re + -(d.re * d.re)) + (d.im * d.im + -(d.im * d.im))) := by ac_rfl
          _ = w.re * d.re + w.im * d.im + -(R * R) := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
          _ = d.re * w.re + d.im * w.im + -(R * R) := by ac_rfl
      exact hre_c
    · change (normSq d - R * R) * 0 - ((d.re - w.re) * (-d.im) + (d.im - w.im) * d.re) =
             (d.re * w.im + (-d.im) * w.re) - 0
      rw [mul_zero, zero_sub, sub_zero, sub_mul, sub_mul, mul_neg, mul_neg, neg_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have him_c : d.re * d.im + -(w.re * d.im) + (-(d.im * d.re) + w.im * d.re) =
          d.re * w.im + -(d.im * w.re) := by
        calc d.re * d.im + -(w.re * d.im) + (-(d.im * d.re) + w.im * d.re)
            = (w.im * d.re + -(w.re * d.im)) + (d.re * d.im + -(d.im * d.re)) := by ac_rfl
          _ = w.im * d.re + -(w.re * d.im) := by rw [mul_comm d.im d.re, add_neg_cancel', add_zero]
          _ = d.re * w.im + -(d.im * w.re) := by ac_rfl
      exact him_c
  have hnorm_eq : normSq (conj d * w - ofReal (R * R)) =
      normSq (d - w) * ((normSq d - R * R) * (normSq d - R * R)) *
      normSq (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) := by
    rw [← halg, normSq_mul]
    have hsmul_ns : ∀ (s : K) (x : Cx K), normSq (smul s x) = (s * s) * normSq x := by
      intro s x; unfold normSq
      change (s * x.re) * (s * x.re) + (s * x.im) * (s * x.im) = (s * s) * (x.re * x.re + x.im * x.im)
      rw [left_distrib]; congr 1 <;> ac_rfl
    rw [hsmul_ns, ← mul_assoc]
  have hrhs_iff :
      absC (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) ≤ R / (normSq d - R * R) ↔
      normSq (conj d * w - ofReal (R * R)) ≤ (R * R) * normSq (d - w) := by
    constructor
    · intro hle
      have hsq : normSq (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) ≤
          (R / (normSq d - R * R)) * (R / (normSq d - R * R)) := by
        rw [← absC_sq]
        exact mul_le_mul hle hle (absC_nonneg _) (div_nonneg hR hden_pos)
      rw [div_mul_div _ _ _ _ hden_ne hden_ne] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (normSq_nonneg (d - w)) (le_of_lt (mul_pos hden_pos hden_pos)))
      rw [← hnorm_eq] at hmul
      have hrhs_simp : normSq (d - w) * ((normSq d - R * R) * (normSq d - R * R)) *
          ((R * R) / ((normSq d - R * R) * (normSq d - R * R))) = (R * R) * normSq (d - w) := by
        rw [mul_assoc, mul_div_assoc, mul_comm ((normSq d - R * R) * (normSq d - R * R)),
            mul_div_cancel (ne_of_gt (mul_pos hden_pos hden_pos)), mul_comm]
      rwa [hrhs_simp] at hmul
    · intro hle
      have hsq : normSq (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) ≤
          (R / (normSq d - R * R)) * (R / (normSq d - R * R)) := by
        rw [hnorm_eq] at hle
        rw [div_mul_div _ _ _ _ hden_ne hden_ne, le_div_iff (mul_pos hden_pos hden_pos)]
        have h1 : normSq (d - w) * (normSq (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) *
            ((normSq d - R * R) * (normSq d - R * R))) ≤ normSq (d - w) * (R * R) := by
          have hl : normSq (d - w) * (normSq (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) *
              ((normSq d - R * R) * (normSq d - R * R))) =
              normSq (d - w) * ((normSq d - R * R) * (normSq d - R * R)) *
              normSq (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) := by ac_rfl
          rw [hl, mul_comm (normSq (d - w)) (R * R)]
          exact hle
        exact le_of_mul_le_mul_left h1 (normSq_pos hwd)
      have hsq' : absC (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) *
          absC (Cx.inv (d - w) - smul (1 / (normSq d - R * R)) (conj d)) ≤
          (R / (normSq d - R * R)) * (R / (normSq d - R * R)) := by
        rw [absC_sq]; exact hsq
      exact le_of_sq_le_sq_nonneg hsq' (div_nonneg hR hden_pos)
  rw [hrhs_iff]
  have hid := mobius_disk_normSq_identity d w R
  constructor
  · intro hwR
    have hw_sq : normSq w ≤ R * R := by
      rw [← absC_sq w]; exact mul_le_mul hwR hwR (absC_nonneg w) hR
    have hdiff_le : (normSq d - R * R) * (normSq w - R * R) ≤ 0 := by
      have hwn : normSq w - R * R ≤ 0 := by
        have := sub_le_sub_right (R * R) hw_sq; rwa [sub_self] at this
      have := mul_le_mul_of_nonneg_left hwn (le_of_lt hden_pos)
      rwa [mul_zero] at this
    rw [← hid] at hdiff_le
    have := add_le_add_right ((R * R) * normSq (d - w)) hdiff_le
    rwa [sub_add_cancel, zero_add'] at this
  · intro hle
    have hdiff_le : (normSq d - R * R) * (normSq w - R * R) ≤ 0 := by
      rw [← hid]
      have := sub_le_sub_right ((R * R) * normSq (d - w)) hle
      rwa [sub_self] at this
    have hwn : normSq w - R * R ≤ 0 := by
      have h1 : (normSq d - R * R) * (normSq w - R * R) ≤ (normSq d - R * R) * 0 := by
        rw [mul_zero]; exact hdiff_le
      exact le_of_mul_le_mul_left h1 hden_pos
    have hw_sq : absC w * absC w ≤ R * R := by
      rw [absC_sq]
      have := add_le_add_right (R * R) hwn
      rwa [sub_add_cancel, zero_add'] at this
    exact le_of_sq_le_sq_nonneg hw_sq hR

/-- **Exact Algebraic Walsh Two-Circle Containment Theorem**:
    If `w ≠ a` satisfies `1/(w - a) + ∑_{j=1}^m 1/(w - z_j) = 0`, all `z_j` lie in `D̄(b, R)`,
    and `w` lies outside `D̄(b, R)` (`|w - b| > R`), then `w` MUST lie in the Walsh companion disk
    `|n w - (m a + b)| ≤ R` (where `n = m + 1`). -/
theorem walsh_two_circle_disk_containment {m : Nat} (hm : 0 < m) {R : K} (hR : (0 : K) ≤ R)
    (a b w : Cx K) (z : Fin m → Cx K)
    (hwa : w ≠ a)
    (hzR : ∀ j : Fin m, absC (z j - b) ≤ R)
    (hwR : R < absC (w - b))
    (hcrit : Cx.inv (w - a) + fsumC m (fun j => Cx.inv (w - z j)) = 0) :
    absC (smul (ofNat K (m + 1)) w - (smul (ofNat K m) a + b)) ≤ R := by
  have hm_pos : (0 : K) < ofNat K m := ofNat_pos hm
  let d : Cx K := w - b
  have hdR : R < absC d := hwR
  let Cinv : Cx K := smul (1 / (normSq d - R * R)) (conj d)
  let Rinv : K := R / (normSq d - R * R)
  have hpt : ∀ j : Fin m, absC (Cx.inv (w - z j) - Cinv) ≤ Rinv := by
    intro j
    have hwzj_eq : w - z j = d - (z j - b) := by
      apply Cx.ext
      · change w.re - (z j).re = (w.re - b.re) - ((z j).re - b.re)
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        calc w.re + -(z j).re = w.re + -(z j).re + (b.re + -b.re) := by rw [add_neg_cancel', add_zero]
          _ = w.re + -b.re + (-(z j).re + b.re) := by ac_rfl
      · change w.im - (z j).im = (w.im - b.im) - ((z j).im - b.im)
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        calc w.im + -(z j).im = w.im + -(z j).im + (b.im + -b.im) := by rw [add_neg_cancel', add_zero]
          _ = w.im + -b.im + (-(z j).im + b.im) := by ac_rfl
    have hne : d - (z j - b) ≠ 0 := by
      intro h0
      have hdeq : d = z j - b := by
        apply Cx.ext
        · have hr := congrArg Cx.re h0
          change d.re - (z j - b).re = 0 at hr
          have h1 := congrArg (· + (z j - b).re) hr
          rw [sub_add_cancel, zero_add'] at h1; exact h1
        · have hi := congrArg Cx.im h0
          change d.im - (z j - b).im = 0 at hi
          have h1 := congrArg (· + (z j - b).im) hi
          rw [sub_add_cancel, zero_add'] at h1; exact h1
      rw [hdeq] at hdR
      exact not_lt_of_ge (hzR j) hdR
    rw [hwzj_eq]
    exact (mobius_disk_inversion_iff hR hdR hne).mp (hzR j)
  let zStar : Cx K := smul (ofNat K (m + 1)) w - smul (ofNat K m) a
  have hsum_eq : fsumC m (fun j => Cx.inv (w - z j)) = -(Cx.inv (w - a)) := by
    have h := congrArg (fun x => x - Cx.inv (w - a)) hcrit
    apply Cx.ext
    · have hr := congrArg Cx.re h
      change ((Cx.inv (w - a)).re + (fsumC m (fun j => Cx.inv (w - z j))).re) - (Cx.inv (w - a)).re =
             0 - (Cx.inv (w - a)).re at hr
      rw [add_comm, add_sub_cancel, zero_sub] at hr; exact hr
    · have hi := congrArg Cx.im h
      change ((Cx.inv (w - a)).im + (fsumC m (fun j => Cx.inv (w - z j))).im) - (Cx.inv (w - a)).im =
             0 - (Cx.inv (w - a)).im at hi
      rw [add_comm, add_sub_cancel, zero_sub] at hi; exact hi
  have hwa_ne : w - a ≠ 0 := by
    intro h0; apply hwa; apply Cx.ext
    · have hr := congrArg Cx.re h0; change w.re - a.re = 0 at hr
      have h1 := congrArg (· + a.re) hr; rwa [sub_add_cancel, zero_add'] at h1
    · have hi := congrArg Cx.im h0; change w.im - a.im = 0 at hi
      have h1 := congrArg (· + a.im) hi; rwa [sub_add_cancel, zero_add'] at h1
  have hwzStar : w - zStar = smul (-(ofNat K m)) (w - a) := by
    apply Cx.ext
    · change w.re - (ofNat K (m + 1) * w.re - ofNat K m * a.re) = (-(ofNat K m)) * (w.re - a.re)
      have hn : ofNat K (m + 1) = ofNat K m + 1 := ofNat_succ m
      rw [hn, right_distrib, one_mul', mul_sub, neg_mul, neg_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      calc w.re + (-(ofNat K m * w.re) + -w.re + ofNat K m * a.re)
          = (-(ofNat K m * w.re) + ofNat K m * a.re) + (w.re + -w.re) := by ac_rfl
        _ = -(ofNat K m * w.re) + ofNat K m * a.re := by rw [add_neg_cancel', add_zero]
    · change w.im - (ofNat K (m + 1) * w.im - ofNat K m * a.im) = (-(ofNat K m)) * (w.im - a.im)
      have hn : ofNat K (m + 1) = ofNat K m + 1 := ofNat_succ m
      rw [hn, right_distrib, one_mul', mul_sub, neg_mul, neg_mul]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      calc w.im + (-(ofNat K m * w.im) + -w.im + ofNat K m * a.im)
          = (-(ofNat K m * w.im) + ofNat K m * a.im) + (w.im + -w.im) := by ac_rfl
        _ = -(ofNat K m * w.im) + ofNat K m * a.im := by rw [add_neg_cancel', add_zero]
  have hwzStar_ne : w - zStar ≠ 0 := by
    rw [hwzStar]
    intro h0
    have hns := congrArg normSq h0
    have hsmul_ns : normSq (smul (-(ofNat K m)) (w - a)) = (ofNat K m * ofNat K m) * normSq (w - a) := by
      unfold normSq
      change (-(ofNat K m) * (w - a).re) * (-(ofNat K m) * (w - a).re) +
             (-(ofNat K m) * (w - a).im) * (-(ofNat K m) * (w - a).im) =
             (ofNat K m * ofNat K m) * ((w - a).re * (w - a).re + (w - a).im * (w - a).im)
      simp only [neg_mul, mul_neg, neg_neg, left_distrib]
      congr 1 <;> ac_rfl
    have h0ns : normSq (0 : Cx K) = 0 := by
      unfold normSq; change 0 * 0 + 0 * 0 = 0; rw [zero_mul, add_zero]
    rw [hsmul_ns, h0ns] at hns
    exact ne_of_gt (mul_pos (mul_pos hm_pos hm_pos) (normSq_pos hwa_ne)) hns
  have hinv_zStar : smul (ofNat K m) (Cx.inv (w - zStar)) = -(Cx.inv (w - a)) := by
    have h1 : (w - zStar) * smul (ofNat K m) (Cx.inv (w - zStar)) = smul (ofNat K m) (1 : Cx K) := by
      have hmul_smul : ∀ (s : K) (x y : Cx K), x * smul s y = smul s (x * y) := by
        intro s x y; apply Cx.ext
        · change x.re * (s * y.re) - x.im * (s * y.im) = s * (x.re * y.re - x.im * y.im)
          rw [mul_sub]; congr 1 <;> ac_rfl
        · change x.re * (s * y.im) + x.im * (s * y.re) = s * (x.re * y.im + x.im * y.re)
          rw [left_distrib]; congr 1 <;> ac_rfl
      rw [hmul_smul, mul_inv_cancelC hwzStar_ne]
    have h2 : (w - zStar) * (-(Cx.inv (w - a))) = smul (ofNat K m) (1 : Cx K) := by
      rw [hwzStar]
      have hmul_neg : ∀ (s : K) (x y : Cx K), smul (-s) x * (-y) = smul s (x * y) := by
        intro s x y; apply Cx.ext
        · change (-s * x.re) * (-y.re) - (-s * x.im) * (-y.im) = s * (x.re * y.re - x.im * y.im)
          simp only [neg_mul, mul_neg, neg_neg, mul_sub]; congr 1 <;> ac_rfl
        · change (-s * x.re) * (-y.im) + (-s * x.im) * (-y.re) = s * (x.re * y.im + x.im * y.re)
          simp only [neg_mul, mul_neg, neg_neg, left_distrib]; congr 1 <;> ac_rfl
      rw [hmul_neg, mul_inv_cancelC hwa_ne]
    have h3 : (w - zStar) * smul (ofNat K m) (Cx.inv (w - zStar)) = (w - zStar) * (-(Cx.inv (w - a))) :=
      h1.trans h2.symm
    have h4 := congrArg (Cx.inv (w - zStar) * ·) h3
    rw [← mul_assocC, ← mul_assocC, mul_commC (Cx.inv (w - zStar)), mul_inv_cancelC hwzStar_ne,
        one_mulC, one_mulC] at h4
    exact h4
  have hsum_diff : fsumC m (fun j => Cx.inv (w - z j) - Cinv) =
      smul (ofNat K m) (Cx.inv (w - zStar) - Cinv) := by
    rw [fsumC_sub, fsumC_const, hsum_eq, ← hinv_zStar]
    apply Cx.ext
    · change ofNat K m * (Cx.inv (w - zStar)).re - ofNat K m * Cinv.re =
             ofNat K m * ((Cx.inv (w - zStar)).re - Cinv.re)
      exact (mul_sub ..).symm
    · change ofNat K m * (Cx.inv (w - zStar)).im - ofNat K m * Cinv.im =
             ofNat K m * ((Cx.inv (w - zStar)).im - Cinv.im)
      exact (mul_sub ..).symm
  have htri : absC (smul (ofNat K m) (Cx.inv (w - zStar) - Cinv)) ≤ ofNat K m * Rinv := by
    rw [← hsum_diff]
    calc absC (fsumC m (fun j => Cx.inv (w - z j) - Cinv))
        ≤ fsum m (fun j => absC (Cx.inv (w - z j) - Cinv)) := absC_fsumC_le m _
      _ ≤ fsum m (fun _ => Rinv) := fsum_le_fsum hpt
      _ = ofNat K m * Rinv := fsum_const m Rinv
  rw [absC_smul (le_of_lt hm_pos)] at htri
  have havg_le : absC (Cx.inv (w - zStar) - Cinv) ≤ Rinv := le_of_mul_le_mul_left htri hm_pos
  have hd_sub_eq : d - (zStar - b) = w - zStar := by
    apply Cx.ext
    · change (w.re - b.re) - (zStar.re - b.re) = w.re - zStar.re
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc w.re + -b.re + (-zStar.re + b.re) = (w.re + -zStar.re) + (b.re + -b.re) := by ac_rfl
        _ = w.re + -zStar.re := by rw [add_neg_cancel', add_zero]
    · change (w.im - b.im) - (zStar.im - b.im) = w.im - zStar.im
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc w.im + -b.im + (-zStar.im + b.im) = (w.im + -zStar.im) + (b.im + -b.im) := by ac_rfl
        _ = w.im + -zStar.im := by rw [add_neg_cancel', add_zero]
  have hne_star : d - (zStar - b) ≠ 0 := by rw [hd_sub_eq]; exact hwzStar_ne
  rw [← hd_sub_eq] at havg_le
  have hres := (mobius_disk_inversion_iff hR hdR hne_star).mpr havg_le
  have hsub_eq : zStar - b = smul (ofNat K (m + 1)) w - (smul (ofNat K m) a + b) := by
    apply Cx.ext
    · change (ofNat K (m + 1) * w.re - ofNat K m * a.re) - b.re =
             ofNat K (m + 1) * w.re - (ofNat K m * a.re + b.re)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
    · change (ofNat K (m + 1) * w.im - ofNat K m * a.im) - b.im =
             ofNat K (m + 1) * w.im - (ofNat K m * a.im + b.im)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
  rwa [hsub_eq] at hres

/-- **Walsh Two-Circle Consequence on `NormConfig`**:
    If `w ≠ a` satisfies the critical-point equation `1/(w - a) + ∑_{j=2}^n 1/(w - z_j) = 0`
    and lies outside `D̄(b, n - r₁)`, then `|w - a| ≤ 1` (contradicting `C.hsep`). -/
theorem NormConfig.walsh_two_circle_forces_close_to_a {m : Nat} (C : NormConfig K m)
    {w : Cx K} (hwa : w ≠ ofReal C.a)
    (hwR : C.nK - C.r1 < absC (w - C.b))
    (hcrit : Cx.inv (w - ofReal C.a) + fsumC m (fun j => Cx.inv (w - C.z j.succ)) = 0) :
    absC (w - ofReal C.a) ≤ 1 := by
  have hR_nn : (0 : K) ≤ C.nK - C.r1 := by
    rw [sub_nonneg]; exact C.regime4_r1_le_n
  have hzR : ∀ j : Fin m, absC (C.z j.succ - C.b) ≤ C.nK - C.r1 := by
    intro j
    rw [← C.lemma21e_sum_b_sub_z]
    have haux : ∀ (k : Nat) (f : Fin k → K), (∀ i, (0 : K) ≤ f i) → ∀ i : Fin k, f i ≤ fsum k f := by
      intro k f hf
      induction k with
      | zero => intro i; exact Fin.elim0 i
      | succ k' ih =>
          intro i
          simp only [fsum]
          by_cases hlast : i = Fin.last k'
          · subst hlast
            have hnn : (0 : K) ≤ fsum k' (fun j => f j.castSucc) :=
              fsum_nonneg (fun j => hf j.castSucc)
            have h := add_le_add_right (f (Fin.last k')) hnn
            rwa [zero_add'] at h
          · have hlt : i.val < k' := by
              have := i.isLt
              have hne : i.val ≠ k' := fun heq => hlast (Fin.ext heq)
              omega
            have hi' : f i ≤ fsum k' (fun j => f j.castSucc) :=
              ih (fun j => f j.castSucc) (fun j => hf j.castSucc) ⟨i.val, hlt⟩
            have h := add_le_add hi' (hf (Fin.last k'))
            rwa [add_zero] at h
    exact haux m (fun i => absC (C.z i.succ - C.b)) (fun _ => absC_nonneg _) j
  have hwalsh := walsh_two_circle_disk_containment C.hm hR_nn (ofReal C.a) C.b w
    (fun j => C.z j.succ) hwa hzR hwR hcrit
  have hdecomp : smul C.nK (w - ofReal C.a) =
      (smul C.nK w - (smul C.mK (ofReal C.a) + C.b)) - (ofReal C.a - C.b) := by
    have hn : C.nK = C.mK + 1 := ofNat_succ m
    apply Cx.ext
    · change C.nK * (w.re - C.a) = (C.nK * w.re - (C.mK * C.a + C.b.re)) - (C.a - C.b.re)
      rw [hn, mul_sub, right_distrib C.mK 1 C.a, one_mul']
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      calc (C.mK + 1) * w.re + (-(C.mK * C.a) + -C.a)
          = (C.mK + 1) * w.re + (-(C.mK * C.a) + -C.a) + (C.b.re + -C.b.re) := by
              rw [add_neg_cancel', add_zero]
        _ = (C.mK + 1) * w.re + (-(C.mK * C.a) + -C.b.re) + (-C.a + C.b.re) := by ac_rfl
    · change C.nK * (w.im - 0) = (C.nK * w.im - (C.mK * 0 + C.b.im)) - (0 - C.b.im)
      rw [sub_zero, mul_zero, zero_add', zero_sub, sub_eq_add_neg, sub_eq_add_neg, neg_neg,
          add_assoc, neg_add_cancel, add_zero]
  have htri : absC (smul C.nK (w - ofReal C.a)) ≤ C.nK := by
    rw [hdecomp]
    have h1 := absC_sub_tri (smul C.nK w - (smul C.mK (ofReal C.a) + C.b)) (ofReal C.a - C.b)
    have h2 : (C.nK - C.r1) + C.r1 = C.nK := sub_add_cancel ..
    calc absC ((smul C.nK w - (smul C.mK (ofReal C.a) + C.b)) - (ofReal C.a - C.b))
        ≤ absC (smul C.nK w - (smul C.mK (ofReal C.a) + C.b)) + absC (ofReal C.a - C.b) := h1
      _ ≤ (C.nK - C.r1) + C.r1 := add_le_add hwalsh (le_refl _)
      _ = C.nK := h2
  rw [absC_smul (le_of_lt C.nK_pos)] at htri
  have hmul1 : C.nK * absC (w - ofReal C.a) ≤ C.nK * 1 := by rwa [mul_one]
  exact le_of_mul_le_mul_left hmul1 C.nK_pos

/-- **Walsh Majority-Disk Confinement on `NormConfig`**:
    Every critical point `C.zeta k` satisfying `∑_{j=0}^m 1/(ζ_k - z_j) = 0` must lie in
    the closed majority disk `|ζ_k - b| ≤ n - r₁` (and strictly `< n / 2` when `r₁ > n / 2`). -/
theorem NormConfig.walsh_two_circle_all_crit_in_majority_disk {m : Nat} (C : NormConfig K m)
    (k : Fin m) (hcrit : fsumC (m + 1) (fun j => Cx.inv (C.zeta k - C.z j)) = 0) :
    absC (C.zeta k - C.b) ≤ C.nK - C.r1 := by
  by_cases hle : absC (C.zeta k - C.b) ≤ C.nK - C.r1
  · exact hle
  · exfalso
    have hgt : C.nK - C.r1 < absC (C.zeta k - C.b) := lt_of_not_le hle
    have hne : C.zeta k ≠ ofReal C.a := by
      intro heq
      have hsep := C.hsep k
      rw [heq] at hsep
      have hsub : ofReal C.a - ofReal C.a = (0 : Cx K) := by
        apply Cx.ext
        · change C.a - C.a = 0; exact sub_self C.a
        · change (0 : K) - 0 = 0; exact sub_self 0
      rw [hsub, absC_zero] at hsep
      exact not_lt_of_ge zero_le_one hsep
    rw [fsumC_succ_zero, C.hz0] at hcrit
    have hclose := C.walsh_two_circle_forces_close_to_a hne hgt hcrit
    have hsym : absC (ofReal C.a - C.zeta k) = absC (C.zeta k - ofReal C.a) := by
      have : ofReal C.a - C.zeta k = -(C.zeta k - ofReal C.a) := by
        apply Cx.ext
        · change C.a - (C.zeta k).re = -((C.zeta k).re - C.a)
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        · change 0 - (C.zeta k).im = -((C.zeta k).im - 0)
          rw [zero_sub, sub_zero]
      rw [this, absC_neg]
    rw [← hsym] at hclose
    exact not_lt_of_ge hclose (C.hsep k)

end GaussLucasWalsh

/-! ## Section 3: Theorem 49 Local Stability & Theorem 54 Case 1a-B Closure -/

section LocalAndCase1aB

variable {K : Type} [OrderedFieldWithSqrt K] {m : Nat} (C : NormConfig K m)

/-- **Theorem 49 Local Stability Lower Bound (`paper.tex` §5.1)**:
    On the neighborhood `r₁ ≥ 0.97`, `ε_b ≥ 0.97`, `s ≥ 0.97` around `P(z) = z^n - 1`,
    Theorem 41 gives `Re(c μ) ≥ 0.413`. -/
theorem NormConfig.thm49_local_re_cmu_ge_413
    (hr1 : ofNat K 97 / ofNat K 100 ≤ C.r1)
    (heps : ofNat K 97 / ofNat K 100 ≤ C.epsB)
    (hs : ofNat K 97 / ofNat K 100 ≤ C.s) :
    ofNat K 413 / ofNat K 1000 ≤ (C.cDiff * C.mu).re := by
  have h41 := C.thm41_re_cmu_lower
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h2 : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have h97_nn : (0 : K) ≤ ofNat K 97 / ofNat K 100 := div_nonneg (ofNat_nonneg 97) h100
  have hrs : (ofNat K 97 / ofNat K 100) * (ofNat K 97 / ofNat K 100) ≤ C.r1 * C.s :=
    mul_le_mul hr1 hs h97_nn (le_trans h97_nn hr1)
  have heps_half : (ofNat K 97 / ofNat K 100) / ofNat K 2 ≤ C.epsB / ofNat K 2 :=
    div_le_div_of_nonneg_right heps h2
  have hinner : ofNat K 4259 / ofNat K 10000 ≤ C.r1 * C.s - 1 + C.epsB / ofNat K 2 := by
    have hbase : ofNat K 4259 / ofNat K 10000 ≤
        (ofNat K 97 / ofNat K 100) * (ofNat K 97 / ofNat K 100) - 1 +
        (ofNat K 97 / ofNat K 100) / ofNat K 2 := by
      have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
      have h1 : (ofNat K 97 / ofNat K 100) * (ofNat K 97 / ofNat K 100) =
          ofNat K 9409 / ofNat K 10000 := by
        rw [div_mul_div _ _ _ _ (ne_of_gt h100) (ne_of_gt h100), ← ofNat_mul, ← ofNat_mul]
      have h2' : (ofNat K 97 / ofNat K 100) / ofNat K 2 = ofNat K 4850 / ofNat K 10000 := by
        rw [div_eq_iff (ne_of_gt h2), div_mul_eq_mul_div, ← ofNat_mul,
            div_eq_div_iff (ne_of_gt h100) (ne_of_gt h10k), ← ofNat_mul, ← ofNat_mul]
      have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
      rw [h1, h2', h1eq]
      have hsum : ofNat K 9409 / ofNat K 10000 - ofNat K 10000 / ofNat K 10000 +
          ofNat K 4850 / ofNat K 10000 = ofNat K 4259 / ofNat K 10000 := by
        rw [sub_eq_add_neg, add_assoc, add_comm (-(ofNat K 10000 / ofNat K 10000)),
            ← add_assoc, ← add_div, ← ofNat_add, ← sub_eq_add_neg, ← sub_div, ← ofNat_sub (by omega)]
      rw [hsum]; exact le_refl _
    have hstep : (ofNat K 97 / ofNat K 100) * (ofNat K 97 / ofNat K 100) - 1 +
        (ofNat K 97 / ofNat K 100) / ofNat K 2 ≤ C.r1 * C.s - 1 + C.epsB / ofNat K 2 :=
      add_le_add (sub_le_sub_right 1 hrs) heps_half
    exact le_trans hbase hstep
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hprod : ofNat K 413 / ofNat K 1000 ≤
      (ofNat K 97 / ofNat K 100) * (ofNat K 4259 / ofNat K 10000) := by
    rw [div_mul_div _ _ _ _ (ne_of_gt h100) (ne_of_gt h10k), ← ofNat_mul, ← ofNat_mul,
        div_le_div_iff_pos h1000 (ofNat_pos (by omega)), ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  have hmon : (ofNat K 97 / ofNat K 100) * (ofNat K 4259 / ofNat K 10000) ≤
      C.r1 * (C.r1 * C.s - 1 + C.epsB / ofNat K 2) :=
    mul_le_mul hr1 hinner (div_nonneg (ofNat_nonneg 4259) h10k) (le_trans h97_nn hr1)
  exact le_trans hprod (le_trans hmon h41)

/-- **Theorem 54 Case 1a-B Lower Bound (`paper.tex` §4)**:
    For `r₁ ≤ 0.0005`, `Z₁ ≥ 0`, and `|W(1)| ≤ 0.15 |Z|`, combining `thm54_case1aB_re_Gamma_le`
    with Theorem 52 (`thm52_real_c2_mu2`) and Theorem 16b (`1 - s ≤ 2 r₁ α / (1 - r₁)`)
    forces `Z₁ ≥ 0.265 R²`. -/
theorem NormConfig.thm54_case1aB_Z1_ge_265
    (hr : C.r1 ≤ ofNat K 5 / ofNat K 10000)
    (hZ1_nn : (0 : K) ≤ C.Z.re)
    (hW1 : absC (C.W 1) ≤ (ofNat K 15 / ofNat K 100) * absC C.Z) :
    (ofNat K 265 / ofNat K 1000) * C.Rsq ≤ C.Z.re := by
  have h10k : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have h1000 : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  have h100 : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have hr_lt1 : C.r1 < 1 := lt_of_le_of_lt hr (by
    rw [div_lt_iff h10k, one_mul']; exact ofNat_lt_ofNat (by omega))
  have hGamma_le : C.Gamma.re ≤ -C.Z.re + (ofNat K 19 / ofNat K 100) * C.Rsq :=
    C.thm54_case1aB_re_Gamma_le hr hW1
  have halpha_le : C.alpha ≤ ofNat K 10005 / ofNat K 10000 := by
    have hre_le : (C.cUnit * C.b).re ≤ C.rho := by
      have h1 := re_le_absC (C.cUnit * C.b)
      rwa [absC_mul, C.absC_cUnit, one_mul'] at h1
    have hrho1 : C.rho ≤ 1 := C.lemma21a_rho_le_one
    have hal : C.alpha = C.r1 + (C.cUnit * C.b).re := by
      have hcb := C.re_cUnit_mul_b
      have h := congrArg (C.r1 + ·) hcb
      rw [sub_eq_add_neg, add_comm C.alpha, ← add_assoc, add_neg_cancel', zero_add'] at h
      exact h.symm
    rw [hal]
    have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
    have hsum : ofNat K 5 / ofNat K 10000 + ofNat K 10000 / ofNat K 10000 =
        ofNat K 10005 / ofNat K 10000 := by rw [← add_div, ← ofNat_add]
    rw [← hsum, ← h1eq]
    exact add_le_add hr (le_trans hre_le hrho1)
  have hs_ge : ofNat K 998 / ofNat K 1000 ≤ C.s := by
    have h16b := C.theorem16b_one_sub_s_le hr_lt1
    have h1mr_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr_lt1
    have h1mr_ge : ofNat K 9995 / ofNat K 10000 ≤ 1 - C.r1 := by
      have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
      have hsub : ofNat K 10000 / ofNat K 10000 - ofNat K 5 / ofNat K 10000 =
          ofNat K 9995 / ofNat K 10000 := by rw [← sub_div, ← ofNat_sub (by omega)]
      rw [← hsub, ← h1eq, sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_left 1 (neg_le_neg hr)
    have hnum_le : (1 + 1) * C.r1 * C.alpha ≤
        (ofNat K 2 / ofNat K 1000) * (ofNat K 9995 / ofNat K 10000) := by
      have h2eq : (1 : K) + 1 = ofNat K 2 := by
        change 1 + 1 = ofNat K 1 + 1; rw [ofNat_one_eq]
      rw [h2eq]
      have hprod1 : ofNat K 2 * C.r1 * C.alpha ≤
          ofNat K 2 * (ofNat K 5 / ofNat K 10000) * (ofNat K 10005 / ofNat K 10000) := by
        have h1 : ofNat K 2 * C.r1 ≤ ofNat K 2 * (ofNat K 5 / ofNat K 10000) :=
          mul_le_mul_of_nonneg_left hr (ofNat_nonneg 2)
        have halpha_nn : (0 : K) ≤ C.alpha := C.theorem29_alpha_nonneg (le_of_lt hr_lt1)
        exact mul_le_mul h1 halpha_le halpha_nn (mul_nonneg (ofNat_nonneg 2) (div_nonneg (ofNat_nonneg 5) h10k))
      have hprod2 : ofNat K 2 * (ofNat K 5 / ofNat K 10000) * (ofNat K 10005 / ofNat K 10000) ≤
          (ofNat K 2 / ofNat K 1000) * (ofNat K 9995 / ofNat K 10000) := by
        have h25 : ofNat K 2 * (ofNat K 5 / ofNat K 10000) = ofNat K 10 / ofNat K 10000 := by
          rw [mul_div_assoc, ← ofNat_mul]
        rw [h25, div_mul_div _ _ _ _ (ne_of_gt h10k) (ne_of_gt h10k),
            div_mul_div _ _ _ _ (ne_of_gt h1000) (ne_of_gt h10k),
            ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul,
            div_le_div_iff_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)), ← ofNat_mul, ← ofNat_mul]
        exact ofNat_le_ofNat (by omega)
      exact le_trans hprod1 hprod2
    have h1ms_le : 1 - C.s ≤ ofNat K 2 / ofNat K 1000 := by
      have hdiv : (1 + 1) * C.r1 * C.alpha / (1 - C.r1) ≤ ofNat K 2 / ofNat K 1000 := by
        rw [div_le_iff h1mr_pos]
        exact le_trans hnum_le (mul_le_mul_of_nonneg_left h1mr_ge (div_nonneg (ofNat_nonneg 2) h1000))
      exact le_trans h16b hdiv
    have h1eq : (1 : K) = ofNat K 1000 / ofNat K 1000 := (div_self (ne_of_gt h1000)).symm
    have hsub : ofNat K 1000 / ofNat K 1000 - ofNat K 2 / ofNat K 1000 = ofNat K 998 / ofNat K 1000 := by
      rw [← sub_div, ← ofNat_sub (by omega)]
    rw [← hsub, ← h1eq]
    have h := add_le_add_right (C.s - ofNat K 2 / ofNat K 1000) h1ms_le
    have hl : 1 - C.s + (C.s - ofNat K 2 / ofNat K 1000) = 1 - ofNat K 2 / ofNat K 1000 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      calc 1 + -C.s + (C.s + -(ofNat K 2 / ofNat K 1000))
          = 1 + (-C.s + C.s) + -(ofNat K 2 / ofNat K 1000) := by ac_rfl
        _ = 1 + -(ofNat K 2 / ofNat K 1000) := by rw [neg_add_cancel, add_zero]
    have hr' : ofNat K 2 / ofNat K 1000 + (C.s - ofNat K 2 / ofNat K 1000) = C.s := by
      rw [sub_eq_add_neg]
      calc ofNat K 2 / ofNat K 1000 + (C.s + -(ofNat K 2 / ofNat K 1000))
          = (ofNat K 2 / ofNat K 1000 + -(ofNat K 2 / ofNat K 1000)) + C.s := by ac_rfl
        _ = C.s := by rw [add_neg_cancel', zero_add']
    rwa [hl, hr'] at h
  have h52 := C.thm52_real_c2_mu2 hr_lt1
  have h52m := mul_le_mul_of_nonneg_left h52 (le_of_lt C.mK_pos)
  rw [← C.re_Gamma_eq] at h52m
  have herr_le := C.thm52_err_tiny hr
  have h4r1_le : ofNat K 4 * (1 + C.r1) ≤ ofNat K 4002 / ofNat K 1000 := by
    have h1pr : 1 + C.r1 ≤ ofNat K 10005 / ofNat K 10000 := by
      have h1eq : (1 : K) = ofNat K 10000 / ofNat K 10000 := (div_self (ne_of_gt h10k)).symm
      have hsum : ofNat K 10000 / ofNat K 10000 + ofNat K 5 / ofNat K 10000 =
          ofNat K 10005 / ofNat K 10000 := by rw [← add_div, ← ofNat_add]
      rw [← hsum, ← h1eq]; exact add_le_add_left 1 hr
    have h1 : ofNat K 4 * (1 + C.r1) ≤ ofNat K 4 * (ofNat K 10005 / ofNat K 10000) :=
      mul_le_mul_of_nonneg_left h1pr (ofNat_nonneg 4)
    have h2 : ofNat K 4 * (ofNat K 10005 / ofNat K 10000) = ofNat K 4002 / ofNat K 1000 := by
      rw [mul_div_assoc, ← ofNat_mul, div_eq_div_iff (ne_of_gt h10k) (ne_of_gt h1000),
          ← ofNat_mul, ← ofNat_mul]
    rw [h2] at h1; exact h1
  have hGamma_ge : (ofNat K 997 / ofNat K 1000) * C.Rsq - (ofNat K 4002 / ofNat K 1000) * C.Z.re ≤
      C.Gamma.re := by
    have h2eq : (1 : K) + 1 = ofNat K 2 := by
      change 1 + 1 = ofNat K 1 + 1; rw [ofNat_one_eq]
    have hpow4 : pow C.r1 4 = (C.r1 * C.r1) * (C.r1 * C.r1) := by
      simp only [pow, one_mul']; ac_rfl
    have hrhs_eq :
        C.mK * (C.r1 * C.r1 * C.s - ofNat K 4 * (1 + C.r1) * (C.cDiff * C.mu).re -
          ((1 + C.r1) * pow C.r1 4) / ((1 + 1) * pow (1 - C.r1) 3)) =
        C.Rsq * C.s - (ofNat K 4 * (1 + C.r1)) * C.Z.re -
        C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) := by
      rw [mul_sub, mul_sub, C.re_Z_eq, h2eq, hpow4]
      unfold Rsq
      congr 1
      · congr 1
        · ac_rfl
        · ac_rfl
      · rw [mul_div_assoc, mul_div_assoc]; congr 1; ac_rfl
    rw [hrhs_eq] at h52m
    have hterm1 : (ofNat K 998 / ofNat K 1000) * C.Rsq ≤ C.Rsq * C.s := by
      rw [mul_comm C.Rsq]; exact mul_le_mul_of_nonneg_right hs_ge C.Rsq_nonneg
    have hterm2 : (ofNat K 4 * (1 + C.r1)) * C.Z.re ≤ (ofNat K 4002 / ofNat K 1000) * C.Z.re :=
      mul_le_mul_of_nonneg_right h4r1_le hZ1_nn
    have hterm3 : C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) ≤
        (ofNat K 1 / ofNat K 1000) * C.Rsq := by
      rw [mul_comm C.Rsq]
      have herr_le' : ((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3) ≤
          ofNat K 1 / ofNat K 1000 := by
        have hstep : ofNat K 1 / ofNat K 1000000 ≤ ofNat K 1 / ofNat K 1000 := by
          rw [div_le_div_iff_pos (ofNat_pos (by omega)) h1000, ← ofNat_mul, ← ofNat_mul]
          exact ofNat_le_ofNat (by omega)
        exact le_trans herr_le hstep
      exact mul_le_mul_of_nonneg_right herr_le' C.Rsq_nonneg
    have hcomb : (ofNat K 998 / ofNat K 1000) * C.Rsq - (ofNat K 4002 / ofNat K 1000) * C.Z.re -
        (ofNat K 1 / ofNat K 1000) * C.Rsq ≤
        C.Rsq * C.s - (ofNat K 4 * (1 + C.r1)) * C.Z.re -
        C.Rsq * (((1 + C.r1) * (C.r1 * C.r1)) / (ofNat K 2 * pow (1 - C.r1) 3)) := by
      have h12 : (ofNat K 998 / ofNat K 1000) * C.Rsq - (ofNat K 4002 / ofNat K 1000) * C.Z.re ≤
          C.Rsq * C.s - (ofNat K 4 * (1 + C.r1)) * C.Z.re := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add hterm1 (neg_le_neg hterm2)
      rw [sub_eq_add_neg (_ - _), sub_eq_add_neg (_ - _)]
      exact add_le_add h12 (neg_le_neg hterm3)
    have hsimp : (ofNat K 998 / ofNat K 1000) * C.Rsq - (ofNat K 4002 / ofNat K 1000) * C.Z.re -
        (ofNat K 1 / ofNat K 1000) * C.Rsq =
        (ofNat K 997 / ofNat K 1000) * C.Rsq - (ofNat K 4002 / ofNat K 1000) * C.Z.re := by
      have h997 : ofNat K 998 / ofNat K 1000 - ofNat K 1 / ofNat K 1000 = ofNat K 997 / ofNat K 1000 := by
        rw [← sub_div, ← ofNat_sub (by omega)]
      rw [← h997, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      ac_rfl
    rw [hsimp] at hcomb
    exact le_trans hcomb h52m
  have hchain := le_trans hGamma_ge hGamma_le
  have hZ_step : (ofNat K 807 / ofNat K 1000) * C.Rsq ≤ (ofNat K 3002 / ofNat K 1000) * C.Z.re := by
    have h19 : ofNat K 19 / ofNat K 100 = ofNat K 190 / ofNat K 1000 := by
      rw [div_eq_div_iff (ne_of_gt h100) (ne_of_gt h1000), ← ofNat_mul, ← ofNat_mul]
    rw [h19] at hchain
    have hadd := add_le_add_right ((ofNat K 4002 / ofNat K 1000) * C.Z.re - (ofNat K 190 / ofNat K 1000) * C.Rsq) hchain
    have hl : (ofNat K 997 / ofNat K 1000) * C.Rsq - (ofNat K 4002 / ofNat K 1000) * C.Z.re +
        ((ofNat K 4002 / ofNat K 1000) * C.Z.re - (ofNat K 190 / ofNat K 1000) * C.Rsq) =
        (ofNat K 807 / ofNat K 1000) * C.Rsq := by
      have h807 : ofNat K 997 / ofNat K 1000 - ofNat K 190 / ofNat K 1000 = ofNat K 807 / ofNat K 1000 := by
        rw [← sub_div, ← ofNat_sub (by omega)]
      rw [← h807, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      calc (ofNat K 997 / ofNat K 1000) * C.Rsq + -((ofNat K 4002 / ofNat K 1000) * C.Z.re) +
           ((ofNat K 4002 / ofNat K 1000) * C.Z.re + -((ofNat K 190 / ofNat K 1000) * C.Rsq))
          = (ofNat K 997 / ofNat K 1000) * C.Rsq + -((ofNat K 190 / ofNat K 1000) * C.Rsq) +
            (-((ofNat K 4002 / ofNat K 1000) * C.Z.re) + (ofNat K 4002 / ofNat K 1000) * C.Z.re) := by ac_rfl
        _ = (ofNat K 997 / ofNat K 1000) * C.Rsq + -((ofNat K 190 / ofNat K 1000) * C.Rsq) := by
            rw [neg_add_cancel, add_zero]
    have hr' : -C.Z.re + (ofNat K 190 / ofNat K 1000) * C.Rsq +
        ((ofNat K 4002 / ofNat K 1000) * C.Z.re - (ofNat K 190 / ofNat K 1000) * C.Rsq) =
        (ofNat K 3002 / ofNat K 1000) * C.Z.re := by
      have h3002 : ofNat K 4002 / ofNat K 1000 - 1 = ofNat K 3002 / ofNat K 1000 := by
        have h1eq : (1 : K) = ofNat K 1000 / ofNat K 1000 := (div_self (ne_of_gt h1000)).symm
        rw [h1eq, ← sub_div, ← ofNat_sub (by omega)]
      rw [← h3002, sub_mul, one_mul', sub_eq_add_neg, sub_eq_add_neg]
      calc -C.Z.re + (ofNat K 190 / ofNat K 1000) * C.Rsq +
           ((ofNat K 4002 / ofNat K 1000) * C.Z.re + -((ofNat K 190 / ofNat K 1000) * C.Rsq))
          = (ofNat K 4002 / ofNat K 1000) * C.Z.re + -C.Z.re +
            ((ofNat K 190 / ofNat K 1000) * C.Rsq + -((ofNat K 190 / ofNat K 1000) * C.Rsq)) := by ac_rfl
        _ = (ofNat K 4002 / ofNat K 1000) * C.Z.re + -C.Z.re := by rw [add_neg_cancel', add_zero]
    rwa [hl, hr'] at hadd
  have hcoef : (ofNat K 3002 / ofNat K 1000) * (ofNat K 265 / ofNat K 1000) ≤ ofNat K 807 / ofNat K 1000 := by
    rw [div_mul_div _ _ _ _ (ne_of_gt h1000) (ne_of_gt h1000), ← ofNat_mul, ← ofNat_mul,
        div_le_div_iff_pos (ofNat_pos (by omega)) h1000, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  have hmul : (ofNat K 3002 / ofNat K 1000) * ((ofNat K 265 / ofNat K 1000) * C.Rsq) ≤
      (ofNat K 3002 / ofNat K 1000) * C.Z.re := by
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right hcoef C.Rsq_nonneg) hZ_step
  exact le_of_mul_le_mul_left hmul (div_pos (ofNat_pos (by omega)) h1000)

/-- **Master End-to-End Polynomial & Algebraic Bridge Bundle**:
    Unifies on any `NormConfig K m`:
    1. Exact polynomial derivative identity `P'(a - c t) = P'(a) F(t)` and `|F(1)| = |P'(b)| / |P'(a)|`.
    2. Concrete squared Lemma 2.1(e) E7 bound directly on `polyEval` and `derivFactorEval`.
    3. Exact algebraic Walsh two-circle majority-disk confinement for critical points.
    4. Theorem 49 local stability (`Re(c μ) ≥ 0.413`) and Theorem 54 Case 1a-B (`Z₁ ≥ 0.265 R²`). -/
theorem NormConfig.borcea_end_to_end_polynomial_bridge :
    (∀ t : K, derivFactorEval C.zeta (ofReal C.a - smul t C.cDiff) =
      derivFactorEval C.zeta (ofReal C.a) * C.F t) ∧
    (absC (C.F 1) =
      absC (derivFactorEval C.zeta C.b) / absC (derivFactorEval C.zeta (ofReal C.a))) ∧
    (∀ k : Fin m, fsumC (m + 1) (fun j => Cx.inv (C.zeta k - C.z j)) = 0 →
      absC (C.zeta k - C.b) ≤ C.nK - C.r1) ∧
    (ofNat K 97 / ofNat K 100 ≤ C.r1 → ofNat K 97 / ofNat K 100 ≤ C.epsB →
      ofNat K 97 / ofNat K 100 ≤ C.s →
      ofNat K 413 / ofNat K 1000 ≤ (C.cDiff * C.mu).re) ∧
    (C.r1 ≤ ofNat K 5 / ofNat K 10000 → (0 : K) ≤ C.Z.re →
      absC (C.W 1) ≤ (ofNat K 15 / ofNat K 100) * absC C.Z →
      (ofNat K 265 / ofNat K 1000) * C.Rsq ≤ C.Z.re) :=
  ⟨C.derivFactorEval_along_segment,
   C.absC_F_one_eq_ratio,
   C.walsh_two_circle_all_crit_in_majority_disk,
   C.thm49_local_re_cmu_ge_413,
   C.thm54_case1aB_Z1_ge_265⟩

end LocalAndCase1aB

end BorceaP1
