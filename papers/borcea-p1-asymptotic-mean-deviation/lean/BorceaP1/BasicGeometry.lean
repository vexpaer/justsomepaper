/-
  BorceaP1/BasicGeometry.lean

  Section 2 & Lemma 2.1 of "An Explicit Asymptotic Resolution of Borcea's p = 1
  Mean Deviation Conjecture":
  - Malamud–Pereira doubly-stochastic L^1 majorization
  - Normalized counterexample configuration `NormConfig K m`
  - Lemma 2.1(a): `|b| ≤ 1`
  - Lemma 2.1(c): `|μ - a| ≤ 2 r₁`
  - Lemma 2.1(d): `s ≥ (r₁ + 1)⁻²`, `s ≤ (r₁ + 2)/r₁²`, Theorem 29 (`α ≥ 0` / `α > 0`),
    Theorem 16b (`1 - s ≤ 2 r₁ α / (1 - r₁)`), and variance nonnegativity `v = s - |μ|² ≥ 0`
  - Lemma 2.1(e): AM–GM product bounds for `∏ |z_j - b|`, `∏ |q_k|²`, and the
    combined algebraic derivative inequality `n² ≤ ((n + (m-1) r₁)/m)^(2m) · s^m`
-/

import BorceaP1.ComplexBasic

namespace BorceaP1

open OrderedField OrderedFieldWithSqrt Cx

section Helpers

variable {K : Type} [OrderedField K]

theorem add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rw [zero_add'] at h
  exact h

theorem add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h := add_lt_add_left a hb
  rw [add_zero] at h
  exact lt_trans ha h

theorem div_eq_iff {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, mul_div_cancel hb]

instance : Trans (· ≤ · : K → K → Prop) (· ≤ · : K → K → Prop) (· ≤ · : K → K → Prop) where
  trans := le_trans

instance : Trans (· ≤ · : K → K → Prop) (· < · : K → K → Prop) (· < · : K → K → Prop) where
  trans := lt_of_le_of_lt

instance : Trans (· < · : K → K → Prop) (· ≤ · : K → K → Prop) (· < · : K → K → Prop) where
  trans := lt_of_lt_of_le

instance : Trans (· < · : K → K → Prop) (· < · : K → K → Prop) (· < · : K → K → Prop) where
  trans := lt_trans

end Helpers

section DoubleSum

variable {K : Type} [OrderedField K]

theorem fsum_swap : ∀ (m n : Nat) (f : Fin m → Fin n → K),
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j))
  | 0, n, _ => by
      simp only [fsum]
      exact (fsum_zero n).symm
  | m + 1, n, f => by
      simp only [fsum]
      rw [fsum_swap m n (fun i j => f i.castSucc j)]
      rw [← fsum_add]

theorem fsum_succ_zero (m : Nat) (f : Fin (m + 1) → K) :
    fsum (m + 1) f = f ⟨0, Nat.zero_lt_succ m⟩ + fsum m (fun j => f j.succ) := by
  induction m with
  | zero =>
      simp only [fsum, zero_add', add_zero]
      rfl
  | succ k ih =>
      have h1 : fsum (k + 2) f = fsum (k + 1) (fun j => f j.castSucc) + f (Fin.last (k + 1)) := rfl
      have h2 : fsum (k + 1) (fun j => f j.succ) =
          fsum k (fun j => f j.castSucc.succ) + f (Fin.last k).succ := rfl
      rw [h1, ih (fun j => f j.castSucc), h2, add_assoc]
      rfl

theorem fsumC_succ_zero (m : Nat) (f : Fin (m + 1) → Cx K) :
    fsumC (m + 1) f = f ⟨0, Nat.zero_lt_succ m⟩ + fsumC m (fun j => f j.succ) := by
  apply Cx.ext
  · change (fsumC (m + 1) f).re = (f ⟨0, Nat.zero_lt_succ m⟩).re + (fsumC m (fun j => f j.succ)).re
    rw [fsumC_re, fsumC_re]
    exact fsum_succ_zero m (fun i => (f i).re)
  · change (fsumC (m + 1) f).im = (f ⟨0, Nat.zero_lt_succ m⟩).im + (fsumC m (fun j => f j.succ)).im
    rw [fsumC_im, fsumC_im]
    exact fsum_succ_zero m (fun i => (f i).im)

end DoubleSum

/-! ## Malamud–Pereira L¹ Majorization (Section 2) -/

section Majorization

variable {K : Type} [OrderedFieldWithSqrt K]

/-- If `D` is a nonnegative `m × n` matrix with row sums `1` and column sums `m / n`,
    then the L¹ mean deviation of `ζ_k = ∑_j D_{kj} z_j` about `b` is at most that of `z_j`. -/
theorem malamud_pereira_L1_majorization {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (D : Fin m → Fin n → K) (z : Fin n → Cx K) (b : Cx K)
    (hD_nonneg : ∀ k j, (0 : K) ≤ D k j)
    (hD_row : ∀ k, fsum n (fun j => D k j) = 1)
    (hD_col : ∀ j, fsum m (fun k => D k j) = ofNat K m / ofNat K n) :
    fsum m (fun k => absC (fsumC n (fun j => smul (D k j) (z j)) - b)) / ofNat K m ≤
    fsum n (fun j => absC (z j - b)) / ofNat K n := by
  have hm_pos : (0 : K) < ofNat K m := ofNat_pos hm
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have hstep1 : ∀ k : Fin m,
      absC (fsumC n (fun j => smul (D k j) (z j)) - b) ≤
      fsum n (fun j => D k j * absC (z j - b)) := by
    intro k
    have hrewrite : fsumC n (fun j => smul (D k j) (z j)) - b =
        fsumC n (fun j => smul (D k j) (z j - b)) := by
      have h1 : fsumC n (fun j => smul (D k j) (z j - b)) =
          fsumC n (fun j => smul (D k j) (z j)) - fsumC n (fun j => smul (D k j) b) := by
        rw [← fsumC_sub]
        apply fsumC_congr; intro j
        apply Cx.ext
        · change D k j * ((z j).re - b.re) = D k j * (z j).re - D k j * b.re
          exact mul_sub ..
        · change D k j * ((z j).im - b.im) = D k j * (z j).im - D k j * b.im
          exact mul_sub ..
      have h2 : fsumC n (fun j => smul (D k j) b) = b := by
        apply Cx.ext
        · rw [fsumC_re]
          change fsum n (fun j => D k j * b.re) = b.re
          rw [fsum_mul_right, hD_row k, one_mul']
        · rw [fsumC_im]
          change fsum n (fun j => D k j * b.im) = b.im
          rw [fsum_mul_right, hD_row k, one_mul']
      rw [h1, h2]
    rw [hrewrite]
    have htri := absC_fsumC_le n (fun j => smul (D k j) (z j - b))
    have heq : fsum n (fun j => absC (smul (D k j) (z j - b))) =
        fsum n (fun j => D k j * absC (z j - b)) :=
      fsum_congr (fun j => absC_smul (hD_nonneg k j) (z j - b))
    rw [heq] at htri
    exact htri
  have hsum : fsum m (fun k => absC (fsumC n (fun j => smul (D k j) (z j)) - b)) ≤
      (ofNat K m / ofNat K n) * fsum n (fun j => absC (z j - b)) := by
    have h1 := fsum_le_fsum hstep1
    rw [fsum_swap] at h1
    have h2 : fsum n (fun j => fsum m (fun k => D k j * absC (z j - b))) =
        (ofNat K m / ofNat K n) * fsum n (fun j => absC (z j - b)) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro j
      rw [fsum_mul_right, hD_col j]
    rw [h2] at h1
    exact h1
  rw [div_le_iff hm_pos]
  have hrhs : (fsum n (fun j => absC (z j - b)) / ofNat K n) * ofNat K m =
      (ofNat K m / ofNat K n) * fsum n (fun j => absC (z j - b)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  rw [hrhs]
  exact hsum

end Majorization

/-! ## Normalized Counterexample Configuration (Section 2) -/

structure NormConfig (K : Type) [OrderedFieldWithSqrt K] (m : Nat) where
  hm : 0 < m
  z : Fin (m + 1) → Cx K
  zeta : Fin m → Cx K
  a : K
  ha : (0 : K) ≤ a
  hz0 : z ⟨0, Nat.zero_lt_succ m⟩ = ofReal a
  b : Cx K
  hsum_z : fsumC (m + 1) z = 0
  hsum_zeta : fsumC m zeta = 0
  hL1_z : fsum (m + 1) (fun j => absC (z j - b)) = ofNat K (m + 1)
  hL1_zeta : fsum m (fun k => absC (zeta k - b)) ≤ ofNat K m
  hsep : ∀ k : Fin m, (1 : K) < absC (ofReal a - zeta k)
  hr1_pos : (0 : K) < absC (ofReal a - b)

namespace NormConfig

variable {K : Type} [OrderedFieldWithSqrt K] {m : Nat} (C : NormConfig K m)

abbrev n (_C : NormConfig K m) : Nat := m + 1
abbrev nK (_C : NormConfig K m) : K := ofNat K (m + 1)
abbrev mK (_C : NormConfig K m) : K := ofNat K m

theorem mK_pos : (0 : K) < C.mK := ofNat_pos C.hm
theorem nK_pos : (0 : K) < C.nK := ofNat_pos (Nat.zero_lt_succ m)
theorem mK_ne_zero : C.mK ≠ 0 := ne_of_gt C.mK_pos
theorem nK_ne_zero : C.nK ≠ 0 := ne_of_gt C.nK_pos

def r1 : K := absC (ofReal C.a - C.b)
def rho : K := absC C.b

theorem r1_pos : (0 : K) < C.r1 := C.hr1_pos
theorem r1_nonneg : (0 : K) ≤ C.r1 := le_of_lt C.r1_pos
theorem r1_ne_zero : C.r1 ≠ 0 := ne_of_gt C.r1_pos
theorem rho_nonneg : (0 : K) ≤ C.rho := absC_nonneg C.b

/-- Unit complex number `c = conj(a - b) / r₁`, satisfying `|c| = 1` and `c * (a - b) = r₁`. -/
def cUnit : Cx K := smul (1 / C.r1) (conj (ofReal C.a - C.b))

theorem absC_cUnit : absC C.cUnit = 1 := by
  unfold cUnit
  rw [absC_smul (div_nonneg zero_le_one C.r1_pos), absC_conj]
  change (1 / C.r1) * C.r1 = 1
  exact div_mul_cancel C.r1_ne_zero

theorem cUnit_mul_a_sub_b : C.cUnit * (ofReal C.a - C.b) = ofReal C.r1 := by
  unfold cUnit
  have h1 : smul (1 / C.r1) (conj (ofReal C.a - C.b)) * (ofReal C.a - C.b) =
      smul (1 / C.r1) (conj (ofReal C.a - C.b) * (ofReal C.a - C.b)) := by
    apply Cx.ext
    · change (1 / C.r1 * (ofReal C.a - C.b).re) * (ofReal C.a - C.b).re -
             (1 / C.r1 * -(ofReal C.a - C.b).im) * (ofReal C.a - C.b).im =
             1 / C.r1 * ((ofReal C.a - C.b).re * (ofReal C.a - C.b).re -
             -(ofReal C.a - C.b).im * (ofReal C.a - C.b).im)
      rw [mul_sub, mul_assoc, mul_assoc]
    · change (1 / C.r1 * (ofReal C.a - C.b).re) * (ofReal C.a - C.b).im +
             (1 / C.r1 * -(ofReal C.a - C.b).im) * (ofReal C.a - C.b).re =
             1 / C.r1 * ((ofReal C.a - C.b).re * (ofReal C.a - C.b).im +
             -(ofReal C.a - C.b).im * (ofReal C.a - C.b).re)
      rw [left_distrib, mul_assoc, mul_assoc]
  rw [h1]
  have h2 : conj (ofReal C.a - C.b) * (ofReal C.a - C.b) = ofReal (normSq (ofReal C.a - C.b)) := by
    apply Cx.ext
    · change (ofReal C.a - C.b).re * (ofReal C.a - C.b).re -
             -(ofReal C.a - C.b).im * (ofReal C.a - C.b).im = normSq (ofReal C.a - C.b)
      unfold normSq
      rw [neg_mul, sub_eq_add_neg, neg_neg]
    · change (ofReal C.a - C.b).re * (ofReal C.a - C.b).im +
             -(ofReal C.a - C.b).im * (ofReal C.a - C.b).re = 0
      rw [neg_mul, mul_comm ((ofReal C.a - C.b).im), add_neg_cancel']
  rw [h2]
  have hns : normSq (ofReal C.a - C.b) = C.r1 * C.r1 := (absC_sq _).symm
  rw [hns]
  apply Cx.ext
  · change (1 / C.r1) * (C.r1 * C.r1) = C.r1
    rw [← mul_assoc, div_mul_cancel C.r1_ne_zero, one_mul']
  · change (1 / C.r1) * 0 = 0
    exact mul_zero _

/-- Reciprocal distances `q_k = 1 / (a - ζ_k)`. -/
def q (k : Fin m) : Cx K := Cx.inv (ofReal C.a - C.zeta k)

theorem a_sub_zeta_ne_zero (k : Fin m) : ofReal C.a - C.zeta k ≠ 0 := by
  intro h
  have h1 := C.hsep k
  rw [h, absC_zero] at h1
  exact not_le_of_lt h1 zero_le_one

theorem absC_q (k : Fin m) : absC (C.q k) = 1 / absC (ofReal C.a - C.zeta k) := by
  unfold q absC
  rw [normSq_inv (C.a_sub_zeta_ne_zero k)]
  rw [sqrt_div zero_le_one (normSq_pos (C.a_sub_zeta_ne_zero k)), sqrt_one]

theorem absC_q_lt_one (k : Fin m) : absC (C.q k) < 1 := by
  rw [C.absC_q k, div_lt_iff (lt_trans zero_lt_one (C.hsep k)), one_mul']
  exact C.hsep k

theorem normSq_q_lt_one (k : Fin m) : normSq (C.q k) < 1 := by
  rw [← absC_sq]
  have h1 := C.absC_q_lt_one k
  have h0 := absC_nonneg (C.q k)
  calc absC (C.q k) * absC (C.q k)
      ≤ absC (C.q k) * 1 := mul_le_mul_of_nonneg_left (le_of_lt h1) h0
    _ = absC (C.q k) := mul_one _
    _ < 1 := h1

/-- Rotated critical point offsets `u_k = c * (ζ_k - a)`, so `|u_k| = |a - ζ_k| > 1`
    and `u_k + r₁ = c * (ζ_k - b)`. -/
def u (k : Fin m) : Cx K := C.cUnit * (C.zeta k - ofReal C.a)

def xk (k : Fin m) : K := (C.u k).re
def yk (k : Fin m) : K := (C.u k).im

theorem absC_u (k : Fin m) : absC (C.u k) = absC (ofReal C.a - C.zeta k) := by
  unfold u
  rw [absC_mul, C.absC_cUnit, one_mul']
  have hneg : C.zeta k - ofReal C.a = -(ofReal C.a - C.zeta k) := by
    apply Cx.ext
    · change (C.zeta k).re - C.a = -(C.a - (C.zeta k).re)
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    · change (C.zeta k).im - 0 = -(0 - (C.zeta k).im)
      rw [sub_zero, zero_sub, neg_neg]
  rw [hneg, absC_neg]

theorem absC_u_gt_one (k : Fin m) : (1 : K) < absC (C.u k) := by
  rw [C.absC_u k]; exact C.hsep k

theorem u_add_r1 (k : Fin m) : C.u k + ofReal C.r1 = C.cUnit * (C.zeta k - C.b) := by
  unfold u
  rw [← C.cUnit_mul_a_sub_b, ← left_distribC]
  congr 1
  apply Cx.ext
  · change ((C.zeta k).re - C.a) + (C.a - C.b.re) = (C.zeta k).re - C.b.re
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-C.a),
        neg_add_cancel, zero_add']
  · change ((C.zeta k).im - 0) + (0 - C.b.im) = (C.zeta k).im - C.b.im
    rw [sub_zero, zero_sub, sub_eq_add_neg]

theorem absC_u_add_r1 (k : Fin m) : absC (C.u k + ofReal C.r1) = absC (C.zeta k - C.b) := by
  rw [C.u_add_r1 k, absC_mul, C.absC_cUnit, one_mul']

/-- Spectral moments `μ`, `s`, `v`, and projection `α = Re(c a)`. -/
def mu : Cx K := smul (1 / C.mK) (fsumC m C.q)
def s : K := fsum m (fun k => normSq (C.q k)) / C.mK
def v : K := C.s - normSq C.mu
def alpha : K := (C.cUnit * ofReal C.a).re

theorem fsum_xk : fsum m C.xk = -(C.mK * C.alpha) := by
  have h1 : fsumC m C.u = smul (-C.mK) (C.cUnit * ofReal C.a) := by
    unfold u
    have h2 : fsumC m (fun k => C.cUnit * (C.zeta k - ofReal C.a)) =
        C.cUnit * fsumC m (fun k => C.zeta k - ofReal C.a) := fsumC_mul_left m _ _
    rw [h2, fsumC_sub, C.hsum_zeta, fsumC_const]
    apply Cx.ext
    · change C.cUnit.re * (0 - C.mK * C.a) - C.cUnit.im * (0 - C.mK * 0) =
             (-C.mK) * (C.cUnit.re * C.a - C.cUnit.im * 0)
      rw [mul_zero, sub_zero, mul_zero, sub_zero, zero_sub, mul_neg, sub_zero, neg_mul]
      ac_rfl
    · change C.cUnit.re * (0 - C.mK * 0) + C.cUnit.im * (0 - C.mK * C.a) =
             (-C.mK) * (C.cUnit.re * 0 + C.cUnit.im * C.a)
      rw [mul_zero, sub_zero, mul_zero, zero_add', zero_sub, mul_neg, zero_add', neg_mul]
      ac_rfl
  have hre : fsum m C.xk = (fsumC m C.u).re := (fsumC_re m C.u).symm
  rw [hre, h1]
  change (-C.mK) * C.alpha = -(C.mK * C.alpha)
  exact neg_mul _ _

/-! ### Lemma 2.1(a): `|b| ≤ 1` -/

theorem lemma21a_rho_le_one : C.rho ≤ 1 := by
  have h1 : fsumC (m + 1) (fun j => C.z j - C.b) = smul (-C.nK) C.b := by
    rw [fsumC_sub, C.hsum_z, fsumC_const]
    apply Cx.ext
    · change 0 - C.nK * C.b.re = (-C.nK) * C.b.re
      rw [zero_sub, neg_mul]
    · change 0 - C.nK * C.b.im = (-C.nK) * C.b.im
      rw [zero_sub, neg_mul]
  have h2 : C.nK * C.rho ≤ C.nK := by
    have htri := absC_fsumC_le (m + 1) (fun j => C.z j - C.b)
    rw [h1, C.hL1_z] at htri
    have habs : absC (smul (-C.nK) C.b) = C.nK * C.rho := by
      have hneg : smul (-C.nK) C.b = -(smul C.nK C.b) := by
        apply Cx.ext
        · change (-C.nK) * C.b.re = -(C.nK * C.b.re); exact neg_mul ..
        · change (-C.nK) * C.b.im = -(C.nK * C.b.im); exact neg_mul ..
      rw [hneg, absC_neg, absC_smul (le_of_lt C.nK_pos)]
      rfl
    rw [habs] at htri
    exact htri
  have hdiv := div_le_div_of_nonneg_right h2 C.nK_pos
  rw [mul_comm, mul_div_cancel C.nK_ne_zero, div_self C.nK_ne_zero] at hdiv
  exact hdiv

/-! ### Lemma 2.1(c): `|μ - a| ≤ 2 r₁` -/

theorem lemma21c_mean_reciprocal_bound : absC (C.mu - ofReal C.a) ≤ (1 + 1) * C.r1 := by
  -- |μ - a| = |conj(μ) - a|
  have hconj : absC (C.mu - ofReal C.a) = absC (conj C.mu - ofReal C.a) := by
    rw [← absC_conj]
    congr 1
    apply Cx.ext
    · change (C.mu.re - C.a) = C.mu.re - C.a; rfl
    · change -(C.mu.im - 0) = (-C.mu.im) - 0; rw [sub_zero, sub_zero]
  rw [hconj]
  -- conj(μ) - a = (1/m) ∑_k (conj(q_k) - (a - ζ_k))
  have hdiff : conj C.mu - ofReal C.a =
      smul (1 / C.mK) (fsumC m (fun k => conj (C.q k) - (ofReal C.a - C.zeta k))) := by
    rw [fsumC_sub, fsumC_conj]
    have hsum_az : fsumC m (fun k => ofReal C.a - C.zeta k) = smul C.mK (ofReal C.a) := by
      rw [fsumC_sub, fsumC_const, C.hsum_zeta]
      apply Cx.ext
      · change C.mK * C.a - 0 = C.mK * C.a; exact sub_zero _
      · change C.mK * 0 - 0 = C.mK * 0; exact sub_zero _
    rw [hsum_az]
    unfold mu
    apply Cx.ext
    · change (1 / C.mK) * (fsumC m C.q).re - C.a =
             (1 / C.mK) * ((fsumC m C.q).re - C.mK * C.a)
      rw [mul_sub, ← mul_assoc, div_mul_cancel C.mK_ne_zero, one_mul']
    · change -((1 / C.mK) * (fsumC m C.q).im) - 0 =
             (1 / C.mK) * (-(fsumC m C.q).im - C.mK * 0)
      rw [sub_zero, mul_zero, sub_zero, mul_neg]
  rw [hdiff, absC_smul (div_nonneg zero_le_one C.mK_pos)]
  -- Each term |conj(q_k) - (a - ζ_k)| ≤ 2 (|a - ζ_k| - 1) ≤ 2 (|ζ_k - b| + r₁ - 1)
  have hterm : ∀ k : Fin m,
      absC (conj (C.q k) - (ofReal C.a - C.zeta k)) ≤
      (1 + 1) * (absC (C.zeta k - C.b) + C.r1 - 1) := by
    intro k
    let w := ofReal C.a - C.zeta k
    have hw_gt1 : (1 : K) < absC w := C.hsep k
    have hw_pos : (0 : K) < absC w := lt_trans zero_lt_one hw_gt1
    have hw_ns_pos : (0 : K) < normSq w := normSq_pos (C.a_sub_zeta_ne_zero k)
    have hfact : conj (C.q k) - w = smul (1 / normSq w - 1) w := by
      unfold q
      apply Cx.ext
      · change w.re / normSq w - w.re = (1 / normSq w - 1) * w.re
        rw [sub_mul, one_mul', div_mul_eq_mul_div, one_mul']
      · change -((-w.im) / normSq w) - w.im = (1 / normSq w - 1) * w.im
        have hneg : -((-w.im) / normSq w) = w.im / normSq w := by
          rw [div_eq_mul_inv, neg_mul, neg_neg, ← div_eq_mul_inv]
        rw [hneg, sub_mul, one_mul', div_mul_eq_mul_div, one_mul']
    rw [hfact]
    have hneg_smul : smul (1 / normSq w - 1) w = -(smul (1 - 1 / normSq w) w) := by
      apply Cx.ext
      · change (1 / normSq w - 1) * w.re = -((1 - 1 / normSq w) * w.re)
        rw [sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      · change (1 / normSq w - 1) * w.im = -((1 - 1 / normSq w) * w.im)
        rw [sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [hneg_smul, absC_neg]
    have hcoeff_nn : (0 : K) ≤ 1 - 1 / normSq w := by
      rw [sub_nonneg, div_le_iff hw_ns_pos, one_mul', ← absC_sq]
      calc (1 : K) = 1 * 1 := (mul_one 1).symm
        _ ≤ absC w * absC w := mul_le_mul_of_nonneg_left (le_of_lt hw_gt1) zero_le_one |>
            fun h => le_trans h (mul_le_mul_of_nonneg_right (le_of_lt hw_gt1) (le_of_lt hw_pos))
    rw [absC_smul hcoeff_nn]
    -- (1 - 1/|w|²) * |w| = |w| - 1/|w| ≤ 2 (|w| - 1)
    have halg : (1 - 1 / normSq w) * absC w ≤ (1 + 1) * (absC w - 1) := by
      rw [← absC_sq]
      have hsimp : (1 - 1 / (absC w * absC w)) * absC w = absC w - 1 / absC w := by
        rw [sub_mul, one_mul']
        congr 1
        rw [div_mul_eq_mul_div, one_mul', div_eq_div_iff (ne_of_gt (mul_pos hw_pos hw_pos)) (ne_of_gt hw_pos)]
        rw [one_mul', mul_comm]
      rw [hsimp]
      have hdiff_nn : (0 : K) ≤ (1 + 1) * (absC w - 1) - (absC w - 1 / absC w) := by
        have hid : (1 + 1) * (absC w - 1) - (absC w - 1 / absC w) =
            ((absC w - 1) * (absC w - 1)) / absC w := by
          rw [eq_comm, div_eq_iff (ne_of_gt hw_pos)]
          have h1 : ((1 + 1) * (absC w - 1) - (absC w - 1 / absC w)) * absC w =
              absC w * absC w + (-absC w + -absC w) + 1 := by
            rw [sub_mul, sub_mul, mul_assoc, right_distrib, one_mul', sub_mul, one_mul',
                div_mul_cancel (ne_of_gt hw_pos)]
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
            calc absC w * absC w + -absC w + (absC w * absC w + -absC w) + (-(absC w * absC w) + 1)
                = (absC w * absC w + -(absC w * absC w)) + (absC w * absC w + (-absC w + -absC w) + 1) := by ac_rfl
              _ = absC w * absC w + (-absC w + -absC w) + 1 := by rw [add_neg_cancel', zero_add']
          rw [h1]
          rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul', mul_one,
              sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          ac_rfl
        rw [hid]
        exact div_nonneg (sq_nonneg _) hw_pos
      exact sub_nonneg.mp hdiff_nn
    -- |w| = |(a - b) - (ζ_k - b)| ≤ r₁ + |ζ_k - b|
    have htri_w : absC w ≤ absC (C.zeta k - C.b) + C.r1 := by
      have heq : w = (ofReal C.a - C.b) - (C.zeta k - C.b) := by
        apply Cx.ext
        · change C.a - (C.zeta k).re = (C.a - C.b.re) - ((C.zeta k).re - C.b.re)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc C.a + -(C.zeta k).re = C.a + -(C.zeta k).re + (C.b.re + -C.b.re) := by
                rw [add_neg_cancel', add_zero]
            _ = C.a + -C.b.re + (-(C.zeta k).re + C.b.re) := by ac_rfl
        · change 0 - (C.zeta k).im = (0 - C.b.im) - ((C.zeta k).im - C.b.im)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc 0 + -(C.zeta k).im = 0 + -(C.zeta k).im + (C.b.im + -C.b.im) := by
                rw [add_neg_cancel', add_zero]
            _ = 0 + -C.b.im + (-(C.zeta k).im + C.b.im) := by ac_rfl
      rw [heq, add_comm]
      exact absC_sub_tri (ofReal C.a - C.b) (C.zeta k - C.b)
    have h2pos : (0 : K) ≤ 1 + 1 := add_nonneg zero_le_one zero_le_one
    have hsub_w : absC w - 1 ≤ absC (C.zeta k - C.b) + C.r1 - 1 := by rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right (-1) htri_w
    exact le_trans halg (mul_le_mul_of_nonneg_left hsub_w h2pos)
  -- Sum over k
  have hsum_le : absC (fsumC m (fun k => conj (C.q k) - (ofReal C.a - C.zeta k))) ≤
      (1 + 1) * (C.mK * C.r1) := by
    have h1 := le_trans (absC_fsumC_le m _) (fsum_le_fsum hterm)
    have h2 : fsum m (fun k => (1 + 1) * (absC (C.zeta k - C.b) + C.r1 - 1)) =
        (1 + 1) * (fsum m (fun k => absC (C.zeta k - C.b)) + C.mK * C.r1 - C.mK) := by
      rw [fsum_mul_left]
      congr 1
      rw [fsum_sub, fsum_add, fsum_const, fsum_const, mul_one]
    rw [h2] at h1
    have h3 : fsum m (fun k => absC (C.zeta k - C.b)) + C.mK * C.r1 - C.mK ≤ C.mK * C.r1 := by
      have := add_le_add_right (C.mK * C.r1 - C.mK) C.hL1_zeta
      have hl : fsum m (fun k => absC (C.zeta k - C.b)) + (C.mK * C.r1 - C.mK) =
          fsum m (fun k => absC (C.zeta k - C.b)) + C.mK * C.r1 - C.mK := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      have hr : C.mK + (C.mK * C.r1 - C.mK) = C.mK * C.r1 := by
        rw [sub_eq_add_neg]; calc C.mK + (C.mK * C.r1 + -C.mK) = (C.mK + -C.mK) + C.mK * C.r1 := by ac_rfl
          _ = C.mK * C.r1 := by rw [add_neg_cancel', zero_add']
      rw [hl, hr] at this
      exact this
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (add_nonneg zero_le_one zero_le_one))
  calc (1 / C.mK) * absC (fsumC m (fun k => conj (C.q k) - (ofReal C.a - C.zeta k)))
      ≤ (1 / C.mK) * ((1 + 1) * (C.mK * C.r1)) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one C.mK_pos)
    _ = (1 + 1) * C.r1 := by
        calc (1 / C.mK) * ((1 + 1) * (C.mK * C.r1))
            = ((1 / C.mK) * C.mK) * ((1 + 1) * C.r1) := by ac_rfl
          _ = (1 + 1) * C.r1 := by rw [div_mul_cancel C.mK_ne_zero, one_mul']

/-! ### Lemma 2.1(d): Second-moment bounds, Theorem 29, Theorem 16b, and `v ≥ 0` -/

/-- Tangent-line convexity of `t ↦ 1/t²` on `(0, ∞)`. -/
private theorem inv_sq_tangent {t T : K} (ht : (0 : K) < t) (hT : (0 : K) < T) :
    1 / (T * T) - (1 + 1) / (T * T * T) * (t - T) ≤ 1 / (t * t) := by
  have ht2 : (0 : K) < t * t := mul_pos ht ht
  have hT2 : (0 : K) < T * T := mul_pos hT hT
  have hT3 : (0 : K) < T * T * T := mul_pos hT2 hT
  have hdiff : 1 / (t * t) - (1 / (T * T) - (1 + 1) / (T * T * T) * (t - T)) =
      ((t - T) * (t - T) * ((1 + 1) * t + T)) / ((t * t) * (T * T * T)) := by
    rw [eq_comm, div_eq_iff (ne_of_gt (mul_pos ht2 hT3))]
    have hL : (1 / (t * t) - (1 / (T * T) - (1 + 1) / (T * T * T) * (t - T))) *
        ((t * t) * (T * T * T)) =
        T * T * T - (t * t) * T + (1 + 1) * (t * t) * (t - T) := by
      rw [sub_mul, sub_mul]
      have h1 : (1 / (t * t)) * ((t * t) * (T * T * T)) = T * T * T := by
        rw [← mul_assoc, div_mul_cancel (ne_of_gt ht2), one_mul']
      have h2 : (1 / (T * T)) * ((t * t) * (T * T * T)) = (t * t) * T := by
        calc (1 / (T * T)) * ((t * t) * (T * T * T))
            = ((1 / (T * T)) * (T * T)) * ((t * t) * T) := by ac_rfl
          _ = (t * t) * T := by rw [div_mul_cancel (ne_of_gt hT2), one_mul']
      have h3 : ((1 + 1) / (T * T * T) * (t - T)) * ((t * t) * (T * T * T)) =
          (1 + 1) * (t * t) * (t - T) := by
        calc ((1 + 1) / (T * T * T) * (t - T)) * ((t * t) * (T * T * T))
            = (((1 + 1) / (T * T * T)) * (T * T * T)) * ((t * t) * (t - T)) := by ac_rfl
          _ = (1 + 1) * (t * t) * (t - T) := by rw [div_mul_cancel (ne_of_gt hT3)]; ac_rfl
      rw [h1, h2, h3, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]
    rw [hL]
    -- Both sides equal 2t³ - 3t²T + T³
    rw [mul_sub (t - T) t T, sub_mul t T t, sub_mul t T T, right_distrib, one_mul', mul_sub ((1 + 1) * (t * t)),
        right_distrib (1 : K) 1 (t * t), one_mul']
    -- Expand and cancel via ac_rfl
    have hR : (t * t - T * t - (t * T - T * T)) * (t + t + T) =
        (t * t * t + t * t * t) + -(t * t * T + t * t * T + t * t * T) + T * T * T := by
      have hsq : t * t - T * t - (t * T - T * T) = t * t + -(t * T + t * T) + T * T := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add, mul_comm T t]
        ac_rfl
      rw [hsq, right_distrib, right_distrib, left_distrib, left_distrib, left_distrib,
          left_distrib, left_distrib, left_distrib, neg_mul, neg_mul,
          right_distrib, right_distrib, neg_add, neg_add, neg_add, neg_add]
      have c1 : t * t * T + -(t * T * t) = 0 := by
        have : t * T * t = t * t * T := by ac_rfl
        rw [this, add_neg_cancel']
      have c2 : T * T * t + -(t * T * T) = 0 := by
        have : t * T * T = T * T * t := by ac_rfl
        rw [this, add_neg_cancel']
      have c3 : -(t * T * t) = -(t * t * T) := by congr 1; ac_rfl
      calc (t * t * t + t * t * t + t * t * T) +
             ((-(t * T * t) + -(t * T * t)) + (-(t * T * t) + -(t * T * t)) + (-(t * T * T) + -(t * T * T))) +
             (T * T * t + T * T * t + T * T * T)
          = (t * t * T + -(t * T * t)) + (T * T * t + -(t * T * T)) + (T * T * t + -(t * T * T)) +
            ((t * t * t + t * t * t) + (-(t * T * t) + -(t * T * t) + -(t * T * t)) + T * T * T) := by ac_rfl
        _ = (t * t * t + t * t * t) + (-(t * t * T) + -(t * t * T) + -(t * t * T)) + T * T * T := by
            rw [c1, c2, zero_add', zero_add', zero_add', c3]
    have hL2 : T * T * T - t * t * T + ((t * t + t * t) * t - (t * t + t * t) * T) =
        (t * t * t + t * t * t) + -(t * t * T + t * t * T + t * t * T) + T * T * T := by
      rw [right_distrib, right_distrib, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_add]
      ac_rfl
    exact Eq.trans hR hL2.symm
  have hnum_nn : (0 : K) ≤ (t - T) * (t - T) * ((1 + 1) * t + T) :=
    mul_nonneg (sq_nonneg _) (le_of_lt (add_pos (mul_pos (add_pos zero_lt_one zero_lt_one) ht) hT))
  exact sub_nonneg.mp (by rw [hdiff]; exact div_nonneg hnum_nn (mul_pos ht2 hT3))

theorem lemma21d_s_ge_inv_r1_plus_one_sq :
    1 / ((C.r1 + 1) * (C.r1 + 1)) ≤ C.s := by
  let t : Fin m → K := fun k => absC (ofReal C.a - C.zeta k)
  let T : K := fsum m t / C.mK
  have ht_pos : ∀ k, (0 : K) < t k := fun k => lt_trans zero_lt_one (C.hsep k)
  have hT_pos : (0 : K) < T := by
    apply div_pos _ C.mK_pos
    have hge : fsum m (fun _ => (1 : K)) ≤ fsum m t := fsum_le_fsum (fun k => le_of_lt (C.hsep k))
    rw [fsum_const, mul_one] at hge
    exact lt_of_lt_of_le C.mK_pos hge
  have hT_le : T ≤ C.r1 + 1 := by
    rw [div_le_iff C.mK_pos]
    have h1 : fsum m t ≤ fsum m (fun k => absC (C.zeta k - C.b) + C.r1) := by
      apply fsum_le_fsum; intro k
      have heq : ofReal C.a - C.zeta k = (ofReal C.a - C.b) - (C.zeta k - C.b) := by
        apply Cx.ext
        · change C.a - (C.zeta k).re = (C.a - C.b.re) - ((C.zeta k).re - C.b.re)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc C.a + -(C.zeta k).re = C.a + -(C.zeta k).re + (C.b.re + -C.b.re) := by
                rw [add_neg_cancel', add_zero]
            _ = C.a + -C.b.re + (-(C.zeta k).re + C.b.re) := by ac_rfl
        · change 0 - (C.zeta k).im = (0 - C.b.im) - ((C.zeta k).im - C.b.im)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc 0 + -(C.zeta k).im = 0 + -(C.zeta k).im + (C.b.im + -C.b.im) := by
                rw [add_neg_cancel', add_zero]
            _ = 0 + -C.b.im + (-(C.zeta k).im + C.b.im) := by ac_rfl
      change absC (ofReal C.a - C.zeta k) ≤ absC (C.zeta k - C.b) + C.r1
      rw [heq, add_comm]
      exact absC_sub_tri (ofReal C.a - C.b) (C.zeta k - C.b)
    rw [fsum_add, fsum_const] at h1
    calc fsum m t ≤ fsum m (fun k => absC (C.zeta k - C.b)) + C.mK * C.r1 := h1
      _ ≤ C.mK + C.mK * C.r1 := add_le_add_right _ C.hL1_zeta
      _ = (C.r1 + 1) * C.mK := by rw [right_distrib, one_mul', add_comm, mul_comm]
  -- Average the tangent-line inequality
  have hsum_tang : fsum m (fun k => 1 / (T * T) - (1 + 1) / (T * T * T) * (t k - T)) ≤
      fsum m (fun k => normSq (C.q k)) := by
    apply fsum_le_fsum; intro k
    have hqns : normSq (C.q k) = 1 / (t k * t k) := by
      unfold q; rw [normSq_inv (C.a_sub_zeta_ne_zero k), absC_sq]
    rw [hqns]
    exact inv_sq_tangent (ht_pos k) hT_pos
  have hlhs : fsum m (fun k => 1 / (T * T) - (1 + 1) / (T * T * T) * (t k - T)) =
      C.mK * (1 / (T * T)) := by
    rw [fsum_sub, fsum_const, fsum_mul_left, fsum_sub, fsum_const]
    have hz : fsum m t - C.mK * T = 0 := by
      unfold T
      rw [mul_comm, div_mul_cancel C.mK_ne_zero, sub_self]
    rw [hz, mul_zero, sub_zero]
  rw [hlhs] at hsum_tang
  have hinvT : 1 / (T * T) ≤ C.s := by
    unfold s
    rw [le_div_iff C.mK_pos, mul_comm]
    exact hsum_tang
  have hmono : 1 / ((C.r1 + 1) * (C.r1 + 1)) ≤ 1 / (T * T) := by
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hT_pos hT_pos)
    exact mul_le_mul_of_nonneg_left hT_le (le_of_lt hT_pos) |>
      fun h => le_trans h (mul_le_mul_of_nonneg_right hT_le (le_of_lt (add_pos C.r1_pos zero_lt_one)))
  exact le_trans hmono hinvT

theorem lemma21d_s_le : C.s ≤ (C.r1 + (1 + 1)) / (C.r1 * C.r1) := by
  have hr2_pos : (0 : K) < C.r1 * C.r1 := mul_pos C.r1_pos C.r1_pos
  have hterm : ∀ k : Fin m,
      normSq (C.q k) ≤ 1 / (C.r1 * C.r1) + ((C.r1 + 1) / (C.r1 * C.r1)) * absC (C.zeta k - C.b) := by
    intro k
    let t := absC (ofReal C.a - C.zeta k)
    let d := absC (C.zeta k - C.b)
    have ht_gt1 : (1 : K) < t := C.hsep k
    have ht_pos : (0 : K) < t := lt_trans zero_lt_one ht_gt1
    have ht2_pos : (0 : K) < t * t := mul_pos ht_pos ht_pos
    have hqns : normSq (C.q k) = 1 / (t * t) := by
      unfold q; rw [normSq_inv (C.a_sub_zeta_ne_zero k), absC_sq]
    rw [hqns]
    by_cases hle : C.r1 ≤ t
    · have h1 : 1 / (t * t) ≤ 1 / (C.r1 * C.r1) := by
        apply div_le_div_of_nonneg_left zero_le_one hr2_pos
        exact le_trans (mul_le_mul_of_nonneg_left hle C.r1_nonneg)
          (mul_le_mul_of_nonneg_right hle (le_of_lt ht_pos))
      have h2 : (0 : K) ≤ ((C.r1 + 1) / (C.r1 * C.r1)) * d :=
        mul_nonneg (div_nonneg (le_of_lt (add_pos C.r1_pos zero_lt_one)) hr2_pos) (absC_nonneg _)
      calc 1 / (t * t) ≤ 1 / (C.r1 * C.r1) := h1
        _ = 1 / (C.r1 * C.r1) + 0 := (add_zero _).symm
        _ ≤ 1 / (C.r1 * C.r1) + ((C.r1 + 1) / (C.r1 * C.r1)) * d := add_le_add_left _ h2
    · have hlt : t < C.r1 := lt_of_not_le hle
      -- Triangle inequality: r₁ ≤ t + d
      have htri : C.r1 ≤ t + d := by
        have heq : ofReal C.a - C.b = (ofReal C.a - C.zeta k) + (C.zeta k - C.b) := by
          apply Cx.ext
          · change C.a - C.b.re = (C.a - (C.zeta k).re) + ((C.zeta k).re - C.b.re)
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
                ← add_assoc (-(C.zeta k).re), neg_add_cancel, zero_add']
          · change 0 - C.b.im = (0 - (C.zeta k).im) + ((C.zeta k).im - C.b.im)
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
                ← add_assoc (-(C.zeta k).im), neg_add_cancel, zero_add', zero_add']
        change absC (ofReal C.a - C.b) ≤ t + d
        rw [heq]
        exact absC_tri _ _
      have hd_ge : C.r1 - t ≤ d := by
        rw [← sub_nonneg]
        have : d - (C.r1 - t) = (t + d) - C.r1 := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
        rw [this, sub_nonneg]; exact htri
      -- (r₁ + t) ≤ (r₁ + 1) t²
      have hrt : C.r1 + t ≤ (C.r1 + 1) * (t * t) := by
        have h1 : (0 : K) ≤ C.r1 * (t * t - 1) + t * (t - 1) := by
          have ht2_gt1 : (1 : K) < t * t := by
            calc (1 : K) = 1 * 1 := (mul_one 1).symm
              _ < t * t := lt_of_lt_of_le (mul_lt_mul_of_pos_right ht_gt1 zero_lt_one)
                  (mul_le_mul_of_nonneg_left (le_of_lt ht_gt1) (le_of_lt ht_pos))
          exact add_nonneg (mul_nonneg C.r1_nonneg (sub_nonneg.mpr (le_of_lt ht2_gt1)))
            (mul_nonneg (le_of_lt ht_pos) (sub_nonneg.mpr (le_of_lt ht_gt1)))
        have hid : (C.r1 + 1) * (t * t) - (C.r1 + t) = C.r1 * (t * t - 1) + t * (t - 1) := by
          rw [right_distrib, one_mul', mul_sub, mul_sub, mul_one, mul_one]
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]; ac_rfl
        exact sub_nonneg.mp (by rw [hid]; exact h1)
      have hdiff : 1 / (t * t) - 1 / (C.r1 * C.r1) =
          ((C.r1 - t) * (C.r1 + t)) / ((t * t) * (C.r1 * C.r1)) := by
        rw [div_sub_div _ _ _ _ (ne_of_gt ht2_pos) (ne_of_gt hr2_pos), one_mul', one_mul']
        congr 1
        rw [sub_mul, left_distrib, left_distrib, mul_comm t C.r1,
            sub_eq_add_neg, sub_eq_add_neg, neg_add]
        calc C.r1 * C.r1 + -(t * t) = C.r1 * C.r1 + (C.r1 * t + -(C.r1 * t)) + -(t * t) := by
              rw [add_neg_cancel', add_zero]
          _ = (C.r1 * C.r1 + C.r1 * t) + (-(C.r1 * t) + -(t * t)) := by ac_rfl
      have hbound : 1 / (t * t) - 1 / (C.r1 * C.r1) ≤ ((C.r1 + 1) / (C.r1 * C.r1)) * d := by
        rw [hdiff, div_mul_eq_mul_div, div_le_iff (mul_pos ht2_pos hr2_pos)]
        have hrhs : (((C.r1 + 1) * d) / (C.r1 * C.r1)) * ((t * t) * (C.r1 * C.r1)) =
            d * ((C.r1 + 1) * (t * t)) := by
          calc (((C.r1 + 1) * d) / (C.r1 * C.r1)) * ((t * t) * (C.r1 * C.r1))
              = ((((C.r1 + 1) * d) / (C.r1 * C.r1)) * (C.r1 * C.r1)) * (t * t) := by ac_rfl
            _ = d * ((C.r1 + 1) * (t * t)) := by rw [div_mul_cancel (ne_of_gt hr2_pos)]; ac_rfl
        rw [hrhs]
        exact le_trans
          (mul_le_mul_of_nonneg_left hrt (sub_nonneg.mpr (le_of_lt hlt)))
          (mul_le_mul_of_nonneg_right hd_ge (mul_nonneg (le_of_lt (add_pos C.r1_pos zero_lt_one)) (le_of_lt ht2_pos)))
      have := add_le_add_left (1 / (C.r1 * C.r1)) hbound
      have hl : 1 / (C.r1 * C.r1) + (1 / (t * t) - 1 / (C.r1 * C.r1)) = 1 / (t * t) := by
        rw [add_comm, sub_add_cancel]
      rw [hl] at this
      exact this
  unfold s
  rw [div_le_iff C.mK_pos]
  have hsum := fsum_le_fsum hterm
  rw [fsum_add, fsum_const, fsum_mul_left] at hsum
  calc fsum m (fun k => normSq (C.q k))
      ≤ C.mK * (1 / (C.r1 * C.r1)) + ((C.r1 + 1) / (C.r1 * C.r1)) * fsum m (fun k => absC (C.zeta k - C.b)) := hsum
    _ ≤ C.mK * (1 / (C.r1 * C.r1)) + ((C.r1 + 1) / (C.r1 * C.r1)) * C.mK :=
        add_le_add_left _ (mul_le_mul_of_nonneg_left C.hL1_zeta (div_nonneg (le_of_lt (add_pos C.r1_pos zero_lt_one)) hr2_pos))
    _ = ((C.r1 + (1 + 1)) / (C.r1 * C.r1)) * C.mK := by
        rw [mul_comm C.mK, ← right_distrib, ← add_div]
        congr 2; ac_rfl

/-- Exact algebraic identity behind Theorem 29:
    `|u_k + r₁|² - (1 + r₁ x_k)² = (|u_k|² - 1)(1 - r₁²) + r₁² y_k²`. -/
theorem theorem29_identity (k : Fin m) :
    normSq (C.u k + ofReal C.r1) - (1 + C.r1 * C.xk k) * (1 + C.r1 * C.xk k) =
    (normSq (C.u k) - 1) * (1 - C.r1 * C.r1) + (C.r1 * C.r1) * (C.yk k * C.yk k) := by
  unfold normSq xk yk
  change ((C.u k).re + C.r1) * ((C.u k).re + C.r1) + ((C.u k).im + 0) * ((C.u k).im + 0) -
         (1 + C.r1 * (C.u k).re) * (1 + C.r1 * (C.u k).re) =
         ((C.u k).re * (C.u k).re + (C.u k).im * (C.u k).im - 1) * (1 - C.r1 * C.r1) +
         (C.r1 * C.r1) * ((C.u k).im * (C.u k).im)
  let x := (C.u k).re
  let y := (C.u k).im
  let r := C.r1
  rw [add_zero]
  have hL : (x + r) * (x + r) + y * y - (1 + r * x) * (1 + r * x) =
      (x * x + y * y - 1) + r * r - (r * r) * (x * x) := by
    rw [left_distrib, right_distrib, right_distrib, left_distrib, right_distrib, right_distrib,
        one_mul', mul_one, one_mul', mul_comm r x]
    have hrx : (x * r) * (x * r) = (r * r) * (x * x) := by ac_rfl
    rw [hrx, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_add]
    calc (x * x + x * r + (x * r + r * r) + y * y) + (-(1 : K) + -(x * r) + (-(x * r) + -((r * r) * (x * x))))
        = (x * r + -(x * r)) + (x * r + -(x * r)) + ((x * x + y * y + -(1 : K)) + r * r + -((r * r) * (x * x))) := by ac_rfl
      _ = (x * x + y * y + -(1 : K)) + r * r + -((r * r) * (x * x)) := by
          rw [add_neg_cancel', zero_add', zero_add']
  have hR : (x * x + y * y - 1) * (1 - r * r) + (r * r) * (y * y) =
      (x * x + y * y - 1) + r * r - (r * r) * (x * x) := by
    rw [mul_sub, mul_one, sub_mul, right_distrib, one_mul',
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
    have h1 : x * x * (r * r) = (r * r) * (x * x) := mul_comm ..
    have h2 : y * y * (r * r) = (r * r) * (y * y) := mul_comm ..
    rw [h1, h2]
    calc (x * x + y * y + -(1 : K)) + (-((r * r) * (x * x)) + -((r * r) * (y * y)) + r * r) + (r * r) * (y * y)
        = ((r * r) * (y * y) + -((r * r) * (y * y))) + ((x * x + y * y + -(1 : K)) + r * r + -((r * r) * (x * x))) := by ac_rfl
      _ = (x * x + y * y + -(1 : K)) + r * r + -((r * r) * (x * x)) := by
          rw [add_neg_cancel', zero_add']
  rw [hL, hR]

/-- Pointwise Theorem 29 lower bound: for `r₁ ≤ 1`, `1 + r₁ x_k ≤ |u_k + r₁|`. -/
theorem theorem29_pointwise (hr1 : C.r1 ≤ 1) (k : Fin m) :
    1 + C.r1 * C.xk k ≤ absC (C.u k + ofReal C.r1) := by
  have h1 : (0 : K) ≤ (normSq (C.u k) - 1) * (1 - C.r1 * C.r1) + (C.r1 * C.r1) * (C.yk k * C.yk k) := by
    have hu1 : (1 : K) < normSq (C.u k) := by
      rw [← absC_sq]
      have hgt := C.absC_u_gt_one k
      calc (1 : K) = 1 * 1 := (mul_one 1).symm
        _ < absC (C.u k) * absC (C.u k) := lt_of_lt_of_le (mul_lt_mul_of_pos_right hgt zero_lt_one)
            (mul_le_mul_of_nonneg_left (le_of_lt hgt) (le_of_lt (lt_trans zero_lt_one hgt)))
    have hr1sq : C.r1 * C.r1 ≤ 1 := by
      calc C.r1 * C.r1 ≤ C.r1 * 1 := mul_le_mul_of_nonneg_left hr1 C.r1_nonneg
        _ = C.r1 := mul_one _
        _ ≤ 1 := hr1
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hu1)) (sub_nonneg.mpr hr1sq))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← C.theorem29_identity k, sub_nonneg] at h1
  by_cases hneg : 1 + C.r1 * C.xk k ≤ 0
  · exact le_trans hneg (absC_nonneg _)
  · have hpos : (0 : K) < 1 + C.r1 * C.xk k := lt_of_not_le hneg
    rw [← absC_sq] at h1
    exact Classical.byContradiction fun hlt => by
      have hlt' : absC (C.u k + ofReal C.r1) < 1 + C.r1 * C.xk k := lt_of_not_le hlt
      have hsq_lt : absC (C.u k + ofReal C.r1) * absC (C.u k + ofReal C.r1) <
          (1 + C.r1 * C.xk k) * (1 + C.r1 * C.xk k) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hlt') (absC_nonneg _))
          (mul_lt_mul_of_pos_right hlt' hpos)
      exact not_le_of_lt hsq_lt h1

/-- Theorem 29: `α ≥ 0` whenever `r₁ ≤ 1`. -/
theorem theorem29_alpha_nonneg (hr1 : C.r1 ≤ 1) : (0 : K) ≤ C.alpha := by
  have hsum : fsum m (fun k => 1 + C.r1 * C.xk k) ≤ fsum m (fun k => absC (C.u k + ofReal C.r1)) :=
    fsum_le_fsum (C.theorem29_pointwise hr1)
  have hrhs : fsum m (fun k => absC (C.u k + ofReal C.r1)) ≤ C.mK := by
    have heq := fsum_congr (C.absC_u_add_r1)
    rw [heq]; exact C.hL1_zeta
  have hlhs : fsum m (fun k => 1 + C.r1 * C.xk k) = C.mK - C.r1 * (C.mK * C.alpha) := by
    rw [fsum_add, fsum_const, mul_one, fsum_mul_left, C.fsum_xk, mul_neg, ← sub_eq_add_neg]
  have h1 : C.mK - C.r1 * (C.mK * C.alpha) ≤ C.mK := le_trans (by rw [← hlhs]; exact hsum) hrhs
  have h2 : (0 : K) ≤ C.r1 * (C.mK * C.alpha) := by
    have := sub_nonneg.mpr h1
    have heq : C.mK - (C.mK - C.r1 * (C.mK * C.alpha)) = C.r1 * (C.mK * C.alpha) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    rw [heq] at this; exact this
  exact Classical.byContradiction fun hlt => by
    have ha_neg : C.alpha < 0 := lt_of_not_le hlt
    have hprod_neg : C.r1 * (C.mK * C.alpha) < 0 := by
      have hma : C.mK * C.alpha < 0 := by
        rw [← mul_zero C.mK]; exact mul_lt_mul_of_pos_left ha_neg C.mK_pos
      rw [← mul_zero C.r1]; exact mul_lt_mul_of_pos_left hma C.r1_pos
    exact not_le_of_lt hprod_neg h2

/-- Theorem 16b: for `r₁ < 1`, `1 - s ≤ 2 r₁ α / (1 - r₁)`. -/
theorem theorem16b_one_sub_s_le (hr1 : C.r1 < 1) :
    1 - C.s ≤ ((1 + 1) * C.r1 * C.alpha) / (1 - C.r1) := by
  have h1r_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  have h1pr_pos : (0 : K) < 1 + C.r1 := add_pos zero_lt_one C.r1_pos
  have hpt : ∀ k : Fin m,
      ((1 - C.r1) / (1 + 1)) * (1 - normSq (C.q k)) ≤
      absC (C.u k + ofReal C.r1) - (1 + C.r1 * C.xk k) := by
    intro k
    let U := absC (C.u k)
    have hU_gt1 : (1 : K) < U := C.absC_u_gt_one k
    have hU_pos : (0 : K) < U := lt_trans zero_lt_one hU_gt1
    have hU2_pos : (0 : K) < U * U := mul_pos hU_pos hU_pos
    let A := absC (C.u k + ofReal C.r1)
    let B := 1 + C.r1 * C.xk k
    have hAB : B ≤ A := C.theorem29_pointwise (le_of_lt hr1) k
    have hA_le : A ≤ U + C.r1 := by
      calc A = absC (C.u k + ofReal C.r1) := rfl
        _ ≤ U + absC (ofReal C.r1) := absC_tri _ _
        _ = U + C.r1 := by rw [absC_ofReal_nonneg C.r1_nonneg]
    have hB_le : B ≤ U + C.r1 := by
      have hx_le : C.xk k ≤ U := re_le_absC (C.u k)
      have h1 : B ≤ 1 + C.r1 * U := add_le_add_left 1 (mul_le_mul_of_nonneg_left hx_le C.r1_nonneg)
      have h2 : 1 + C.r1 * U ≤ U + C.r1 := by
        rw [← sub_nonneg]
        have hid : (U + C.r1) - (1 + C.r1 * U) = (U - 1) * (1 - C.r1) := by
          rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul', one_mul', mul_comm U C.r1]
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
          ac_rfl
        rw [hid]
        exact mul_nonneg (sub_nonneg.mpr (le_of_lt hU_gt1)) (le_of_lt h1r_pos)
      exact le_trans h1 h2
    have hU_r1_le : U + C.r1 ≤ (1 + C.r1) * (U * U) := by
      have h1 : U + C.r1 ≤ (1 + C.r1) * U := by
        rw [right_distrib, one_mul']
        exact add_le_add_left U (by
          calc C.r1 = C.r1 * 1 := (mul_one _).symm
            _ ≤ C.r1 * U := mul_le_mul_of_nonneg_left (le_of_lt hU_gt1) C.r1_nonneg)
      have h2 : U ≤ U * U := by
        calc U = U * 1 := (mul_one U).symm
          _ ≤ U * U := mul_le_mul_of_nonneg_left (le_of_lt hU_gt1) (le_of_lt hU_pos)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt h1pr_pos))
    have hsum_le : A + B ≤ (1 + 1) * ((1 + C.r1) * (U * U)) := by
      calc A + B ≤ (U + C.r1) + (U + C.r1) := add_le_add hA_le hB_le
        _ = (1 + 1) * (U + C.r1) := by rw [right_distrib, one_mul']
        _ ≤ (1 + 1) * ((1 + C.r1) * (U * U)) :=
            mul_le_mul_of_nonneg_left hU_r1_le (add_nonneg zero_le_one zero_le_one)
    -- (A - B)(A + B) = A² - B² ≥ (U² - 1)(1 - r₁²)
    have hdiff_sq : (U * U - 1) * (1 - C.r1 * C.r1) ≤ (A - B) * (A + B) := by
      have hid : (A - B) * (A + B) = A * A - B * B := by
        rw [sub_mul, left_distrib A A B, left_distrib B A B, mul_comm B A,
            sub_eq_add_neg, sub_eq_add_neg, neg_add]
        calc (A * A + A * B) + (-(A * B) + -(B * B))
            = A * A + (A * B + -(A * B)) + -(B * B) := by ac_rfl
          _ = A * A + -(B * B) := by rw [add_neg_cancel', add_zero]
      rw [hid]
      have hA2 : A * A = normSq (C.u k + ofReal C.r1) := absC_sq _
      have hU2 : U * U = normSq (C.u k) := absC_sq _
      rw [hA2, hU2, C.theorem29_identity k]
      calc (normSq (C.u k) - 1) * (1 - C.r1 * C.r1)
          = (normSq (C.u k) - 1) * (1 - C.r1 * C.r1) + 0 := (add_zero _).symm
        _ ≤ (normSq (C.u k) - 1) * (1 - C.r1 * C.r1) + (C.r1 * C.r1) * (C.yk k * C.yk k) :=
            add_le_add_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    -- 1 - |q_k|² = (U² - 1) / U²
    have hq_id : 1 - normSq (C.q k) = (U * U - 1) / (U * U) := by
      have hqns : normSq (C.q k) = 1 / (U * U) := by
        unfold q; rw [normSq_inv (C.a_sub_zeta_ne_zero k), ← absC_sq (ofReal C.a - C.zeta k), ← C.absC_u k]
      rw [hqns, sub_div, div_self (ne_of_gt hU2_pos)]
    rw [hq_id]
    have hdenom_pos : (0 : K) < (1 + 1) * ((1 + C.r1) * (U * U)) :=
      mul_pos (add_pos zero_lt_one zero_lt_one) (mul_pos h1pr_pos hU2_pos)
    have hprod_le : (A - B) * (A + B) ≤ (A - B) * ((1 + 1) * ((1 + C.r1) * (U * U))) :=
      mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hAB)
    have hcomb := le_trans hdiff_sq hprod_le
    -- Divide both sides by 2(1 + r₁) U²
    have hdiv := div_le_div_of_nonneg_right hcomb hdenom_pos
    rw [mul_div_cancel (ne_of_gt hdenom_pos)] at hdiv
    have hlhs_eq : ((1 - C.r1) / (1 + 1)) * ((U * U - 1) / (U * U)) =
        ((U * U - 1) * (1 - C.r1 * C.r1)) / ((1 + 1) * ((1 + C.r1) * (U * U))) := by
      rw [div_mul_div _ _ _ _ (ne_of_gt (add_pos zero_lt_one zero_lt_one)) (ne_of_gt hU2_pos)]
      rw [div_eq_div_iff (ne_of_gt (mul_pos (add_pos zero_lt_one zero_lt_one) hU2_pos)) (ne_of_gt hdenom_pos)]
      have h1r2 : (1 - C.r1) * (1 + C.r1) = 1 - C.r1 * C.r1 := by
        rw [sub_mul, left_distrib (1 : K), left_distrib C.r1, one_mul', mul_one, one_mul',
            sub_eq_add_neg, sub_eq_add_neg, neg_add]
        calc (1 + C.r1) + (-C.r1 + -(C.r1 * C.r1))
            = 1 + (C.r1 + -C.r1) + -(C.r1 * C.r1) := by ac_rfl
          _ = 1 + -(C.r1 * C.r1) := by rw [add_neg_cancel', add_zero]
      calc (1 - C.r1) * (U * U - 1) * ((1 + 1) * ((1 + C.r1) * (U * U)))
          = ((U * U - 1) * ((1 - C.r1) * (1 + C.r1))) * ((1 + 1) * (U * U)) := by ac_rfl
        _ = (U * U - 1) * (1 - C.r1 * C.r1) * ((1 + 1) * (U * U)) := by rw [h1r2]
    rw [hlhs_eq]
    exact hdiv
  -- Sum over k
  have hsum := fsum_le_fsum hpt
  rw [fsum_mul_left, fsum_sub, fsum_const, mul_one] at hsum
  have hrhs_le : fsum m (fun k => absC (C.u k + ofReal C.r1) - (1 + C.r1 * C.xk k)) ≤
      C.r1 * (C.mK * C.alpha) := by
    rw [fsum_sub, fsum_add, fsum_const, mul_one, fsum_mul_left, C.fsum_xk, mul_neg]
    have h1 : fsum m (fun k => absC (C.u k + ofReal C.r1)) ≤ C.mK := by
      rw [fsum_congr C.absC_u_add_r1]; exact C.hL1_zeta
    have h2 : fsum m (fun k => absC (C.u k + ofReal C.r1)) - (C.mK + -(C.r1 * (C.mK * C.alpha))) ≤ C.mK - (C.mK + -(C.r1 * (C.mK * C.alpha))) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right _ h1
    have hr : C.mK - (C.mK + -(C.r1 * (C.mK * C.alpha))) = C.r1 * (C.mK * C.alpha) := by
      rw [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel', zero_add']
    rw [hr] at h2
    exact h2
  have hcomb := le_trans hsum hrhs_le
  -- Divide by mK and rearrange
  have hdivm := div_le_div_of_nonneg_right hcomb C.mK_pos
  have hlhs_m : (((1 - C.r1) / (1 + 1)) * (C.mK - fsum m (fun k => normSq (C.q k)))) / C.mK =
      ((1 - C.r1) / (1 + 1)) * (1 - C.s) := by
    unfold s
    rw [← mul_div_assoc ((1 - C.r1) / (1 + 1)), sub_div (C.mK), div_self C.mK_ne_zero]
  have hrhs_m : (C.r1 * (C.mK * C.alpha)) / C.mK = C.r1 * C.alpha := by
    calc (C.r1 * (C.mK * C.alpha)) / C.mK
        = ((C.r1 * C.alpha) * C.mK) / C.mK := by congr 1; ac_rfl
      _ = C.r1 * C.alpha := mul_div_cancel C.mK_ne_zero
  rw [hlhs_m, hrhs_m] at hdivm
  rw [le_div_iff h1r_pos]
  have hmul2 := mul_le_mul_of_nonneg_left hdivm (le_of_lt (add_pos zero_lt_one zero_lt_one))
  have hl2 : (1 + 1) * (((1 - C.r1) / (1 + 1)) * (1 - C.s)) = (1 - C.s) * (1 - C.r1) := by
    rw [← mul_assoc, mul_comm (1 + 1), div_mul_cancel (ne_of_gt (add_pos zero_lt_one zero_lt_one)), mul_comm]
  rw [hl2, ← mul_assoc] at hmul2
  exact hmul2

/-- Theorem 29 (strict): `α > 0` whenever `r₁ < 1`. -/
theorem theorem29_alpha_pos (hr1 : C.r1 < 1) : (0 : K) < C.alpha := by
  have hs_lt : C.s < 1 := by
    unfold s
    rw [div_lt_iff C.mK_pos, one_mul']
    have hstrict : ∀ k : Fin m, normSq (C.q k) < 1 := C.normSq_q_lt_one
    have hlt_aux : ∀ (j : Nat) (_hj : 0 < j) (f : Fin j → K),
        (∀ i, f i < 1) → fsum j f < ofNat K j := by
      intro j
      induction j with
      | zero => intro hj; omega
      | succ k ih =>
          intro _ f hf
          simp only [fsum, ofNat]
          cases k with
          | zero =>
              simp only [fsum, ofNat, zero_add']
              exact hf ⟨0, Nat.zero_lt_succ 0⟩
          | succ k' =>
              have h1 := ih (Nat.zero_lt_succ k') (fun i => f i.castSucc) (fun i => hf i.castSucc)
              have h2 := hf ⟨k' + 1, Nat.lt_succ_self _⟩
              exact lt_trans (add_lt_add_right _ h1) (add_lt_add_left _ h2)
    exact hlt_aux m C.hm (fun k => normSq (C.q k)) hstrict
  have h1s_pos : (0 : K) < 1 - C.s := sub_pos.mpr hs_lt
  have hbound := lt_of_lt_of_le h1s_pos (C.theorem16b_one_sub_s_le hr1)
  have h1r_pos : (0 : K) < 1 - C.r1 := sub_pos.mpr hr1
  rw [lt_div_iff h1r_pos, zero_mul] at hbound
  exact Classical.byContradiction fun hle => by
    have ha_le : C.alpha ≤ 0 := by
      match le_total C.alpha 0 with
      | Or.inl h => exact h
      | Or.inr h =>
          have hne : C.alpha ≠ 0 := by intro heq; rw [heq, mul_zero] at hbound; exact lt_irrefl 0 hbound
          exact False.elim (hle ((lt_iff_le_not_le 0 C.alpha).mpr ⟨h, fun h' => hne (le_antisymm h' h)⟩))
    have hprod_le : (1 + 1) * C.r1 * C.alpha ≤ 0 := by
      rw [← mul_zero ((1 + 1) * C.r1)]
      exact mul_le_mul_of_nonneg_left ha_le (mul_nonneg (add_nonneg zero_le_one zero_le_one) C.r1_nonneg)
    exact not_le_of_lt hbound hprod_le

/-- Variance nonnegativity: `v = s - |μ|² ≥ 0`. -/
theorem lemma21d_v_nonneg : (0 : K) ≤ C.v := by
  unfold v s mu
  have hcs := mean_dev_sq_le_quad_var C.hm C.q 0
  -- Simpler: directly from |μ|² ≤ ( (1/m) ∑ |q_k| )² ≤ (1/m) ∑ |q_k|² = s
  have habs_mu : absC (smul (1 / C.mK) (fsumC m C.q)) ≤ fsum m (fun k => absC (C.q k)) / C.mK := by
    rw [absC_smul (div_nonneg zero_le_one C.mK_pos), div_mul_eq_mul_div, one_mul']
    exact div_le_div_of_nonneg_right (absC_fsumC_le m C.q) C.mK_pos
  have hsq1 : normSq (smul (1 / C.mK) (fsumC m C.q)) ≤
      (fsum m (fun k => absC (C.q k)) / C.mK) * (fsum m (fun k => absC (C.q k)) / C.mK) := by
    rw [← absC_sq]
    have hnn := absC_nonneg (smul (1 / C.mK) (fsumC m C.q))
    have hnn2 := div_nonneg (fsum_nonneg (fun k => absC_nonneg (C.q k))) C.mK_pos
    exact le_trans (mul_le_mul_of_nonneg_left habs_mu hnn) (mul_le_mul_of_nonneg_right habs_mu hnn2)
  have hsq2 : (fsum m (fun k => absC (C.q k)) / C.mK) * (fsum m (fun k => absC (C.q k)) / C.mK) ≤
      fsum m (fun k => normSq (C.q k)) / C.mK := by
    have hq0 : ∀ k, absC (C.q k - 0) = absC (C.q k) := fun k => by
      congr 1; apply Cx.ext
      · change (C.q k).re - 0 = (C.q k).re; exact sub_zero _
      · change (C.q k).im - 0 = (C.q k).im; exact sub_zero _
    have hqns0 : ∀ k, normSq (C.q k - 0) = normSq (C.q k) := fun k => by
      rw [← absC_sq, ← absC_sq, hq0 k]
    rw [fsum_congr hq0, fsum_congr hqns0] at hcs
    exact hcs
  exact sub_nonneg.mpr (le_trans hsq1 hsq2)

/-! ### Lemma 2.1(e): AM–GM Product Bounds -/

theorem lemma21e_sum_b_sub_z :
    fsum m (fun j => absC (C.z j.succ - C.b)) = C.nK - C.r1 := by
  have h := C.hL1_z
  rw [fsum_succ_zero] at h
  rw [C.hz0] at h
  have hr : absC (ofReal C.a - C.b) = C.r1 := rfl
  rw [hr] at h
  have hsub := congrArg (fun x => x - C.r1) h
  rw [add_comm, add_sub_cancel] at hsub
  exact hsub

theorem lemma21e_prod_b_sub_z_le :
    fprod m (fun j => absC (C.z j.succ - C.b)) ≤ pow ((C.nK - C.r1) / C.mK) m := by
  have ham := am_gm_fprod C.hm (fun j => absC (C.z j.succ - C.b)) (fun j => absC_nonneg _)
  rw [C.lemma21e_sum_b_sub_z] at ham
  exact ham

theorem lemma21e_prod_q_sq_le :
    pow (fprod m (fun k => absC (C.q k))) 2 ≤ pow C.s m := by
  have hsq : pow (fprod m (fun k => absC (C.q k))) 2 = fprod m (fun k => normSq (C.q k)) := by
    simp only [pow, one_mul']
    rw [← fprod_mul]
    exact fprod_congr (fun k => absC_sq (C.q k))
  rw [hsq]
  unfold s mK; exact am_gm_fprod C.hm (fun k => normSq (C.q k)) (fun k => normSq_nonneg _)

/-- Combined algebraic core of Lemma 2.1(e) / (E7):
    from the polynomial derivative identity `∏_{j=2}^n |a - z_j| = n ∏_{k=1}^m |a - ζ_k|`,
    we obtain `n² ≤ ((n + (m - 1) r₁) / m)^{2m} · s^m`. -/
theorem lemma21e_algebraic_E7
    (hderiv : fprod m (fun j => absC (ofReal C.a - C.z j.succ)) =
              C.nK * fprod m (fun k => absC (ofReal C.a - C.zeta k))) :
    C.nK * C.nK ≤ pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) (2 * m) * pow C.s m := by
  -- ∏ |q_k| * ∏ |a - ζ_k| = 1
  have hinv : fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (ofReal C.a - C.zeta k)) = 1 := by
    rw [← fprod_mul]
    have h1 : fprod m (fun k => absC (C.q k) * absC (ofReal C.a - C.zeta k)) =
        fprod m (fun _ => (1 : K)) := by
      apply fprod_congr; intro k
      rw [C.absC_q k, div_mul_cancel (ne_of_gt (lt_trans zero_lt_one (C.hsep k)))]
    rw [h1]
    have hprod1 : ∀ j : Nat, fprod j (fun _ => (1 : K)) = 1 := by
      intro j; induction j with
      | zero => rfl
      | succ k ih => simp only [fprod]; rw [ih, mul_one]
    exact hprod1 m
  -- n = (∏ |a - z_j|) * (∏ |q_k|)
  have hn_eq : C.nK = fprod m (fun j => absC (ofReal C.a - C.z j.succ)) *
      fprod m (fun k => absC (C.q k)) := by
    rw [hderiv]
    calc C.nK = C.nK * 1 := (mul_one _).symm
      _ = C.nK * (fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (ofReal C.a - C.zeta k))) := by
          rw [hinv]
      _ = C.nK * fprod m (fun k => absC (ofReal C.a - C.zeta k)) * fprod m (fun k => absC (C.q k)) := by
          ac_rfl
  -- AM-GM on ∏ |a - z_j|
  have hsum_az : fsum m (fun j => absC (ofReal C.a - C.z j.succ)) ≤ C.nK + ofNat K (m - 1) * C.r1 := by
    have htri : fsum m (fun j => absC (ofReal C.a - C.z j.succ)) ≤
        fsum m (fun j => absC (C.z j.succ - C.b) + C.r1) := by
      apply fsum_le_fsum; intro j
      have heq : ofReal C.a - C.z j.succ = (ofReal C.a - C.b) - (C.z j.succ - C.b) := by
        apply Cx.ext
        · change C.a - (C.z j.succ).re = (C.a - C.b.re) - ((C.z j.succ).re - C.b.re)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc C.a + -(C.z j.succ).re = C.a + -(C.z j.succ).re + (C.b.re + -C.b.re) := by
                rw [add_neg_cancel', add_zero]
            _ = C.a + -C.b.re + (-(C.z j.succ).re + C.b.re) := by ac_rfl
        · change 0 - (C.z j.succ).im = (0 - C.b.im) - ((C.z j.succ).im - C.b.im)
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
          calc 0 + -(C.z j.succ).im = 0 + -(C.z j.succ).im + (C.b.im + -C.b.im) := by
                rw [add_neg_cancel', add_zero]
            _ = 0 + -C.b.im + (-(C.z j.succ).im + C.b.im) := by ac_rfl
      rw [heq, add_comm]
      exact absC_sub_tri _ _
    rw [fsum_add, C.lemma21e_sum_b_sub_z, fsum_const] at htri
    have hm1 : C.mK = ofNat K (m - 1) + 1 := by
      unfold mK
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel C.hm).symm
      conv => lhs; rw [hm_eq]
      rw [ofNat_add, ofNat_one]
    have hsimp : C.nK - C.r1 + C.mK * C.r1 = C.nK + ofNat K (m - 1) * C.r1 := by
      rw [hm1, right_distrib, one_mul', sub_eq_add_neg]
      calc C.nK + -C.r1 + (ofNat K (m - 1) * C.r1 + C.r1)
          = C.nK + ofNat K (m - 1) * C.r1 + (C.r1 + -C.r1) := by ac_rfl
        _ = C.nK + ofNat K (m - 1) * C.r1 := by rw [add_neg_cancel', add_zero]
    rw [hsimp] at htri
    exact htri
  have hprod_az : fprod m (fun j => absC (ofReal C.a - C.z j.succ)) ≤
      pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) m := by
    have ham := am_gm_fprod C.hm (fun j => absC (ofReal C.a - C.z j.succ)) (fun _ => absC_nonneg _)
    have hnn : (0 : K) ≤ fsum m (fun j => absC (ofReal C.a - C.z j.succ)) / C.mK :=
      div_nonneg (fsum_nonneg (fun _ => absC_nonneg _)) C.mK_pos
    exact le_trans ham (pow_le_pow hnn (div_le_div_of_nonneg_right hsum_az C.mK_pos) m)
  -- Square both sides
  have hpow2m : ∀ (x : K) (k : Nat), pow x (2 * k) = pow x k * pow x k := by
    intro x k
    have hpow_add : ∀ a b : Nat, pow x (a + b) = pow x a * pow x b := by
      intro a b; induction b with
      | zero => simp [pow, mul_one]
      | succ j ih =>
          rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]
    have h2k : 2 * k = k + k := by omega
    rw [h2k, hpow_add]
  have hnn_az : (0 : K) ≤ fprod m (fun j => absC (ofReal C.a - C.z j.succ)) :=
    fprod_nonneg (fun _ => absC_nonneg _)
  have hnn_rhs : (0 : K) ≤ pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) m :=
    pow_nonneg (div_nonneg (add_nonneg (le_of_lt C.nK_pos) (mul_nonneg (ofNat_nonneg _) C.r1_nonneg)) C.mK_pos) m
  have hsq_az : fprod m (fun j => absC (ofReal C.a - C.z j.succ)) *
      fprod m (fun j => absC (ofReal C.a - C.z j.succ)) ≤
      pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) (2 * m) := by
    rw [hpow2m]
    exact le_trans (mul_le_mul_of_nonneg_left hprod_az hnn_az)
      (mul_le_mul_of_nonneg_right hprod_az hnn_rhs)
  have hsq_q : fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k)) ≤ pow C.s m := by
    have := C.lemma21e_prod_q_sq_le
    simp only [pow, one_mul'] at this
    exact this
  have hnn_q2 : (0 : K) ≤ fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k)) :=
    sq_nonneg _
  have hnn_p2m : (0 : K) ≤ pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) (2 * m) := by
    rw [hpow2m]; exact sq_nonneg _
  calc C.nK * C.nK
      = (fprod m (fun j => absC (ofReal C.a - C.z j.succ)) * fprod m (fun k => absC (C.q k))) *
        (fprod m (fun j => absC (ofReal C.a - C.z j.succ)) * fprod m (fun k => absC (C.q k))) := by
        rw [← hn_eq]
    _ = (fprod m (fun j => absC (ofReal C.a - C.z j.succ)) * fprod m (fun j => absC (ofReal C.a - C.z j.succ))) *
        (fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k))) := by ac_rfl
    _ ≤ pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) (2 * m) *
        (fprod m (fun k => absC (C.q k)) * fprod m (fun k => absC (C.q k))) :=
        mul_le_mul_of_nonneg_right hsq_az hnn_q2
    _ ≤ pow ((C.nK + ofNat K (m - 1) * C.r1) / C.mK) (2 * m) * pow C.s m :=
        mul_le_mul_of_nonneg_left hsq_q hnn_p2m

end NormConfig

end BorceaP1
