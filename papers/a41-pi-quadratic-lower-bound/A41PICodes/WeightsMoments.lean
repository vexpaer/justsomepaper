import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import A41PICodes.Basic

/-!
# Clebsch–Gordan Weights, Exact Closed-Form Moments, and `R = 3` Lower Bound (A41)

For `M ≥ 1` (`m = M - 1`), this module defines the exact Clebsch–Gordan weights
`wWeight M t` of `f_m(g) = (∑_{k=0}^m (2k+1) χ_k(g))²`, proves the exact closed-form
polynomial formulas for the four moments `S₀(M), S₁(M), S₂(M), S₃(M)`, proves the exact
monomial bounds on `S₀..S₃` and `α_t(M) = wWeight M t / (2t + 1)`, and derives the
clean `R = 3` lower bound on `∑_{l=0}^{2M-2} wWeight M l * racahP l t n`.
-/

namespace A41PICodes

open Finset
noncomputable section

/-- Closed-form Clebsch–Gordan weight `w_t(m)` with `M = m + 1`:
`w_t = (2M - t - 1)(2M - t)(t² + (4M + 1)t + 2M + 1) / 6`. -/
def wWeight (M t : ℕ) : ℝ :=
  ((2 * (M : ℝ) - (t : ℝ) - 1) * (2 * (M : ℝ) - (t : ℝ)) *
    ((t : ℝ) ^ 2 + (4 * (M : ℝ) + 1) * (t : ℝ) + 2 * (M : ℝ) + 1)) / 6

/-- Dual weight `α_t(M) = w_t(M - 1) / (2t + 1)`. -/
def alphaWeight (M t : ℕ) : ℝ :=
  wWeight M t / (2 * (t : ℝ) + 1)

/-- Closed-form moments `S₀(M), S₁(M), S₂(M), S₃(M)`. -/
def S0 (M : ℕ) : ℝ := (16 * (M : ℝ) ^ 5 - (M : ℝ)) / 15
def S1 (M : ℕ) : ℝ :=
  2 * (M : ℝ) * ((M : ℝ) ^ 2 - 1) * (4 * (M : ℝ) ^ 2 - 1) * (12 * (M : ℝ) ^ 2 + 1) / 105
def S2 (M : ℕ) : ℝ :=
  4 * (M : ℝ) * ((M : ℝ) ^ 2 - 1) * (4 * (M : ℝ) ^ 2 - 9) * (4 * (M : ℝ) ^ 2 - 1) * (20 * (M : ℝ) ^ 2 + 1) / 945
def S3 (M : ℕ) : ℝ :=
  4 * (M : ℝ) * ((M : ℝ) ^ 2 - 4) * ((M : ℝ) ^ 2 - 1) * (4 * (M : ℝ) ^ 2 - 9) * (4 * (M : ℝ) ^ 2 - 1) * (28 * (M : ℝ) ^ 2 + 1) / 693

/-- Nonnegativity of `wWeight M l` for `l ≤ 2M - 2` (`M ≥ 1`). -/
lemma wWeight_nonneg (M l : ℕ) (hl : l ≤ 2 * M - 2) (hM : 1 ≤ M) : 0 ≤ wWeight M l := by
  unfold wWeight
  have hl1 : (l : ℝ) + 1 ≤ 2 * (M : ℝ) - 1 := by
    have : l + 2 ≤ 2 * M := by omega
    have : (l : ℝ) + 2 ≤ 2 * (M : ℝ) := by exact_mod_cast this
    linarith
  have h1 : 0 ≤ 2 * (M : ℝ) - (l : ℝ) - 1 := by linarith
  have h2 : 0 ≤ 2 * (M : ℝ) - (l : ℝ) := by linarith
  have h3 : 0 ≤ (l : ℝ) ^ 2 + (4 * (M : ℝ) + 1) * (l : ℝ) + 2 * (M : ℝ) + 1 := by positivity
  positivity

/-- Standard power-sum helpers over `Finset.range K`. -/
lemma sum_range_pow1 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow2 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 2) = (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow3 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 3) = ((K : ℝ) * ((K : ℝ) - 1) / 2) ^ 2 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow4 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 4) =
      (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) * (3 * (K : ℝ) ^ 2 - 3 * (K : ℝ) - 1) / 30 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow5 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 5) =
      (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 * (2 * (K : ℝ) ^ 2 - 2 * (K : ℝ) - 1) / 12 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow6 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 6) =
      (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) *
        (3 * (K : ℝ) ^ 4 - 6 * (K : ℝ) ^ 3 + 3 * (K : ℝ) + 1) / 42 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow7 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 7) =
      (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 *
        (3 * (K : ℝ) ^ 4 - 6 * (K : ℝ) ^ 3 - (K : ℝ) ^ 2 + 4 * (K : ℝ) + 2) / 24 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow8 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 8) =
      (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) *
        (5 * (K : ℝ) ^ 6 - 15 * (K : ℝ) ^ 5 + 5 * (K : ℝ) ^ 4 + 15 * (K : ℝ) ^ 3 - (K : ℝ) ^ 2 - 9 * (K : ℝ) - 3) / 90 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow9 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 9) =
      (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 *
        (2 * (K : ℝ) ^ 6 - 6 * (K : ℝ) ^ 5 + (K : ℝ) ^ 4 + 8 * (K : ℝ) ^ 3 + (K : ℝ) ^ 2 - 6 * (K : ℝ) - 3) / 20 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_pow10 (K : ℕ) :
    (∑ l ∈ Finset.range K, (l : ℝ) ^ 10) =
      (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) *
        (3 * (K : ℝ) ^ 8 - 12 * (K : ℝ) ^ 7 + 8 * (K : ℝ) ^ 6 + 18 * (K : ℝ) ^ 5 - 10 * (K : ℝ) ^ 4 -
          24 * (K : ℝ) ^ 3 + 2 * (K : ℝ) ^ 2 + 15 * (K : ℝ) + 5) / 66 := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact closed-form formula for `S₀(M)`. -/
theorem sum_wWeight_eq_S0 (M : ℕ) (hM : 1 ≤ M) :
    ∑ l ∈ Finset.range (2 * M - 1), wWeight M l = S0 M := by
  have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : ∀ l : ℕ, wWeight M l =
      (1/6 : ℝ) * (l : ℝ) ^ 4 +
      (1/3 : ℝ) * (l : ℝ) ^ 3 +
      (1/3 - 2*(M : ℝ)^2 : ℝ) * (l : ℝ) ^ 2 +
      (8*(M : ℝ)^3/3 - 2*(M : ℝ)^2 - 2*(M : ℝ)/3 + 1/6 : ℝ) * (l : ℝ) +
      (4*(M : ℝ)^3/3 - (M : ℝ)/3 : ℝ) := by
    intro l; unfold wWeight; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [sum_range_pow4, sum_range_pow3, sum_range_pow2, sum_range_pow1, hcast]
  unfold S0; ring

/-- Exact closed-form formula for `S₁(M)`. -/
theorem sum_wWeight_mul1_eq_S1 (M : ℕ) (hM : 1 ≤ M) :
    ∑ l ∈ Finset.range (2 * M - 1), wWeight M l * ((l : ℝ) * ((l : ℝ) + 1)) = S1 M := by
  have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : ∀ l : ℕ, wWeight M l * ((l : ℝ) * ((l : ℝ) + 1)) =
      (1/6 : ℝ) * (l : ℝ) ^ 6 +
      (1/2 : ℝ) * (l : ℝ) ^ 5 +
      (2/3 - 2*(M : ℝ)^2 : ℝ) * (l : ℝ) ^ 4 +
      (8*(M : ℝ)^3/3 - 4*(M : ℝ)^2 - 2*(M : ℝ)/3 + 1/2 : ℝ) * (l : ℝ) ^ 3 +
      (4*(M : ℝ)^3 - 2*(M : ℝ)^2 - (M : ℝ) + 1/6 : ℝ) * (l : ℝ) ^ 2 +
      (4*(M : ℝ)^3/3 - (M : ℝ)/3 : ℝ) * (l : ℝ) := by
    intro l; unfold wWeight; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_range_pow6, sum_range_pow5, sum_range_pow4, sum_range_pow3, sum_range_pow2, sum_range_pow1, hcast]
  unfold S1; ring

/-- Exact closed-form formula for `S₂(M)`. -/
theorem sum_wWeight_mul2_eq_S2 (M : ℕ) (hM : 1 ≤ M) :
    ∑ l ∈ Finset.range (2 * M - 1),
      wWeight M l * (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)) = S2 M := by
  have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : ∀ l : ℕ, wWeight M l * (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)) =
      (1/6 : ℝ) * (l : ℝ) ^ 8 +
      (2/3 : ℝ) * (l : ℝ) ^ 7 +
      (5/6 - 2*(M : ℝ)^2 : ℝ) * (l : ℝ) ^ 6 +
      (8*(M : ℝ)^3/3 - 6*(M : ℝ)^2 - 2*(M : ℝ)/3 + 1/6 : ℝ) * (l : ℝ) ^ 5 +
      (20*(M : ℝ)^3/3 - 2*(M : ℝ)^2 - 5*(M : ℝ)/3 - 2/3 : ℝ) * (l : ℝ) ^ 4 +
      (6*(M : ℝ)^2 - 5/6 : ℝ) * (l : ℝ) ^ 3 +
      (-20*(M : ℝ)^3/3 + 4*(M : ℝ)^2 + 5*(M : ℝ)/3 - 1/3 : ℝ) * (l : ℝ) ^ 2 +
      (-8*(M : ℝ)^3/3 + 2*(M : ℝ)/3 : ℝ) * (l : ℝ) := by
    intro l; unfold wWeight; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_range_pow8, sum_range_pow7, sum_range_pow6, sum_range_pow5, sum_range_pow4,
      sum_range_pow3, sum_range_pow2, sum_range_pow1, hcast]
  unfold S2; ring

/-- Exact closed-form formula for `S₃(M)`. -/
theorem sum_wWeight_mul3_eq_S3 (M : ℕ) (hM : 1 ≤ M) :
    ∑ l ∈ Finset.range (2 * M - 1),
      wWeight M l * (((l : ℝ) - 2) * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((l : ℝ) + 3)) = S3 M := by
  have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : ∀ l : ℕ,
      wWeight M l * (((l : ℝ) - 2) * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((l : ℝ) + 3)) =
      (1/6 : ℝ) * (l : ℝ) ^ 10 +
      (5/6 : ℝ) * (l : ℝ) ^ 9 +
      (1/2 - 2*(M : ℝ)^2 : ℝ) * (l : ℝ) ^ 8 +
      (8*(M : ℝ)^3/3 - 8*(M : ℝ)^2 - 2*(M : ℝ)/3 - 3 : ℝ) * (l : ℝ) ^ 7 +
      (28*(M : ℝ)^3/3 + 4*(M : ℝ)^2 - 7*(M : ℝ)/3 - 11/2 : ℝ) * (l : ℝ) ^ 6 +
      (-28*(M : ℝ)^3/3 + 40*(M : ℝ)^2 + 7*(M : ℝ)/3 - 5/2 : ℝ) * (l : ℝ) ^ 5 +
      (-140*(M : ℝ)^3/3 + 22*(M : ℝ)^2 + 35*(M : ℝ)/3 + 17/6 : ℝ) * (l : ℝ) ^ 4 +
      (-28*(M : ℝ)^3/3 - 32*(M : ℝ)^2 + 7*(M : ℝ)/3 + 14/3 : ℝ) * (l : ℝ) ^ 3 +
      (112*(M : ℝ)^3/3 - 24*(M : ℝ)^2 - 28*(M : ℝ)/3 + 2 : ℝ) * (l : ℝ) ^ 2 +
      (16*(M : ℝ)^3 - 4*(M : ℝ) : ℝ) * (l : ℝ) := by
    intro l; unfold wWeight; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_range_pow10, sum_range_pow9, sum_range_pow8, sum_range_pow7, sum_range_pow6,
      sum_range_pow5, sum_range_pow4, sum_range_pow3, sum_range_pow2, sum_range_pow1, hcast]
  unfold S3; ring

/-! ### Exact Monomial Bounds on `S₀..S₃` and `alphaWeight` -/

lemma S1_le_leading (M : ℕ) (hM : 1 ≤ M) : S1 M ≤ (32 / 35 : ℝ) * (M : ℝ) ^ 7 := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold S1
  have hdiff : (32 / 35 : ℝ) * (M : ℝ) ^ 7 -
      2 * (M : ℝ) * ((M : ℝ) ^ 2 - 1) * (4 * (M : ℝ) ^ 2 - 1) * (12 * (M : ℝ) ^ 2 + 1) / 105 =
      2 * (M : ℝ) * (56 * (M : ℝ) ^ 4 - 7 * (M : ℝ) ^ 2 - 1) / 105 := by ring
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hpos : 0 ≤ 56 * (M : ℝ) ^ 4 - 7 * (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith

lemma S2_ge_bound (M : ℕ) (hM : 2 ≤ M) :
    (256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7 ≤ S2 M := by
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  unfold S2
  have hdiff : S2 M - ((256 / 189 : ℝ) * (M : ℝ) ^ 9 - (1472 / 315 : ℝ) * (M : ℝ) ^ 7) =
      (M : ℝ) * (3696 * (M : ℝ) ^ 4 - 524 * (M : ℝ) ^ 2 - 36) / 945 := by unfold S2; ring
  have hM2 : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hpos : 0 ≤ 3696 * (M : ℝ) ^ 4 - 524 * (M : ℝ) ^ 2 - 36 := by nlinarith
  have hMnn : (0 : ℝ) ≤ M := by linarith
  have hprod : 0 ≤ (M : ℝ) * (3696 * (M : ℝ) ^ 4 - 524 * (M : ℝ) ^ 2 - 36) / 945 := by positivity
  linarith

lemma S3_le_leading (M : ℕ) (hM : 2 ≤ M) : S3 M ≤ (256 / 99 : ℝ) * (M : ℝ) ^ 11 := by
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  unfold S3
  have hdiff : (256 / 99 : ℝ) * (M : ℝ) ^ 11 - S3 M =
      (M : ℝ) * (1216 / 63 * (M : ℝ) ^ 8 - 304 / 7 * (M : ℝ) ^ 6 + 284 / 9 * (M : ℝ) ^ 4 -
        292 / 63 * (M : ℝ) ^ 2 - 16 / 77) := by unfold S3; ring
  have hM2 : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hpos : 0 ≤ 1216 / 63 * (M : ℝ) ^ 8 - 304 / 7 * (M : ℝ) ^ 6 + 284 / 9 * (M : ℝ) ^ 4 -
      292 / 63 * (M : ℝ) ^ 2 - 16 / 77 := by
    have h1 : 0 ≤ (M : ℝ) ^ 6 * (1216 / 63 * (M : ℝ) ^ 2 - 304 / 7) := by
      apply mul_nonneg (by positivity); linarith
    have h2 : 0 ≤ (M : ℝ) ^ 2 * (284 / 9 * (M : ℝ) ^ 2 - 292 / 63) - 16 / 77 := by nlinarith
    linarith
  have hMnn : (0 : ℝ) ≤ M := by linarith
  have hprod : 0 ≤ (M : ℝ) * (1216 / 63 * (M : ℝ) ^ 8 - 304 / 7 * (M : ℝ) ^ 6 + 284 / 9 * (M : ℝ) ^ 4 -
      292 / 63 * (M : ℝ) ^ 2 - 16 / 77) := mul_nonneg hMnn hpos
  linarith

/-- Exact upper bound on `alphaWeight M t` for `t ≥ 1` in terms of `y = (2t + 1) / (4M)`. -/
lemma alphaWeight_le_asymp (M t : ℕ) (hM : 1 ≤ M) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * M - 2) :
    let y : ℝ := (2 * (t : ℝ) + 1) / (4 * (M : ℝ))
    alphaWeight M t ≤ (2 / 3 : ℝ) * (M : ℝ) ^ 3 * (1 - y) ^ 2 * (y + 2) + (M : ℝ) ^ 2 / 6 := by
  intro y
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hu_ge : (3 : ℝ) ≤ 2 * (t : ℝ) + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    linarith
  have hu_pos : (0 : ℝ) < 2 * (t : ℝ) + 1 := by linarith
  have hy_le : y ≤ 1 := by
    dsimp only [y]
    rw [div_le_one (by positivity)]
    have : 2 * t + 1 ≤ 4 * M := by omega
    exact_mod_cast this
  have hident : alphaWeight M t =
      (2 / 3 : ℝ) * (M : ℝ) ^ 3 * (1 - y) ^ 2 * (y + 2) +
      (M : ℝ) ^ 2 / (2 * (2 * (t : ℝ) + 1)) + (M : ℝ) * (y - 4) / 12 -
      1 / (32 * (2 * (t : ℝ) + 1)) := by
    unfold alphaWeight wWeight
    dsimp only [y]
    field_simp
    ring
  rw [hident]
  have h1 : (M : ℝ) ^ 2 / (2 * (2 * (t : ℝ) + 1)) ≤ (M : ℝ) ^ 2 / 6 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (M : ℝ) * (y - 4) / 12 ≤ 0 := by nlinarith
  have h3 : 0 ≤ 1 / (32 * (2 * (t : ℝ) + 1)) := by positivity
  linarith

/-- The explicit `R = 3` lower bound on `∑_{l=0}^{2M-2} wWeight M l * racahP l t n`. -/
def lb3Sum (M t n : ℕ) : ℝ :=
  let N : ℝ := (n : ℝ) + 1
  S0 M
  - ((t : ℝ) * ((t : ℝ) + 1) / (N ^ 2 - 1)) * S1 M
  + ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) / (4 * (N ^ 2 - 1) * (N ^ 2 - 4))) * S2 M
  - ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
      (36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9))) * S3 M

/-- Connecting `racahP_ge_lb3` and the closed-form moments `S₀..S₃` to `lb3Sum`. -/
theorem sum_wWeight_racahP_ge_lb3Sum (M t n : ℕ) (hM : 2 ≤ M)
    (ht : t ≤ 2 * M - 2) (hn_gt : 2 * M - 2 < n) (hn_sq : M ^ 4 + 16 ≤ (n + 1) ^ 2) :
    lb3Sum M t n ≤ ∑ l ∈ Finset.range (2 * M - 1), wWeight M l * racahP l t n := by
  have hstep : ∑ l ∈ Finset.range (2 * M - 1),
      wWeight M l * (racahTerm l t n 0 - racahTerm l t n 1 + racahTerm l t n 2 - racahTerm l t n 3) ≤
      ∑ l ∈ Finset.range (2 * M - 1), wWeight M l * racahP l t n := by
    apply Finset.sum_le_sum
    intro l hl
    rw [Finset.mem_range] at hl
    exact mul_le_mul_of_nonneg_left
      (racahP_ge_lb3 M l t n hM (by omega) ht hn_gt hn_sq)
      (wWeight_nonneg M l (by omega) (by omega))
  refine le_trans ?_ hstep
  have hN_ge : (4 : ℝ) ≤ (n : ℝ) + 1 := by
    have : 4 ≤ n + 1 := by omega
    exact_mod_cast this
  have h1 : (n : ℝ) * ((n : ℝ) + 2) = ((n : ℝ) + 1) ^ 2 - 1 := by ring
  have h2 : ((n : ℝ) - 1) * ((n : ℝ) + 3) = ((n : ℝ) + 1) ^ 2 - 4 := by ring
  have h3 : ((n : ℝ) - 2) * ((n : ℝ) + 4) = ((n : ℝ) + 1) ^ 2 - 9 := by ring
  have hterm_eq : ∀ l : ℕ,
      wWeight M l * (racahTerm l t n 0 - racahTerm l t n 1 + racahTerm l t n 2 - racahTerm l t n 3) =
      wWeight M l
      - ((t : ℝ) * ((t : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 - 1)) * (wWeight M l * ((l : ℝ) * ((l : ℝ) + 1)))
      + ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
          (4 * (((n : ℝ) + 1) ^ 2 - 1) * (((n : ℝ) + 1) ^ 2 - 4))) *
          (wWeight M l * (((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2)))
      - ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
          (36 * (((n : ℝ) + 1) ^ 2 - 1) * (((n : ℝ) + 1) ^ 2 - 4) * (((n : ℝ) + 1) ^ 2 - 9))) *
          (wWeight M l * (((l : ℝ) - 2) * ((l : ℝ) - 1) * (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 2) * ((l : ℝ) + 3))) := by
    intro l
    simp only [racahTerm, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hd1 : ((n : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
    have hd2 : ((n : ℝ) + 1) ^ 2 - 4 ≠ 0 := by nlinarith
    have hd3 : ((n : ℝ) + 1) ^ 2 - 9 ≠ 0 := by nlinarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hn3 : (n : ℝ) + 2 ≠ 0 := by linarith
    have hn4 : (n : ℝ) + 3 ≠ 0 := by linarith
    have hn5 : (n : ℝ) + 4 ≠ 0 := by linarith
    field_simp
    ring
  simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_wWeight_eq_S0 M (by omega), sum_wWeight_mul1_eq_S1 M (by omega),
      sum_wWeight_mul2_eq_S2 M (by omega), sum_wWeight_mul3_eq_S3 M (by omega)]
  exact le_rfl

end
end A41PICodes
