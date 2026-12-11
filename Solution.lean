/-
Copyright 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

@[expose] public section

/-!
# OEIS A371798 — General q-Parametric Generating Function and Resolution of Spezia's Conjecture

This file resolves Stefano Spezia's December 27, 2024 open conjecture on
[OEIS A371798](https://oeis.org/A371798) (Seiichi Manyama, April 6, 2024):
for the sequence defined by `a(0) = 1` and
`a(n) = ∑_{k=0}^{⌊n/2⌋} (-1)^k * binomial(2*n - 2*k - 1, n - 2*k)` (`n ≥ 1`),
its ordinary generating function `A(x) ∈ ℚ[[x]]` satisfies
`A(x) = 1 + x*(4 - 10*x + 8*x^2) / (2 - 11*x + 14*x^2 - 8*x^3 + (2 - 3*x)*sqrt(1 - 4*x))`,
connecting Manyama's alternating binomial sum to the interval-closed-set generating
function of Elizalde et al. (arXiv:2412.16368, p. 13).

We prove a more general 1-parameter theorem over `PowerSeries ℚ`: for any `q : ℚ`,
defining `a_q(0) = 1` and `a_q(n) = ∑_{k=0}^{⌊n/2⌋} q^k * binomial(2*n - 2*k - 1, n - 2*k)`
and `S(x) = 1 - 2*x*C(x)` (the unique formal square root of `1 - 4*x` with `S(0) = 1`,
where `C(x)` is the Catalan generating function):
1. `sqrtSeries_sq`: `S(x)^2 = 1 - 4*x` and `S(0) = 1`.
2. `aSeries_linear_eq`: `(C q * (1 - 4*x) + (2 - C q + 2*C q*x)*S(x)) * A_q(x) = 1 + S(x)`.
3. `conjecture_spezia_a371798`: specializing `q = -1` gives Spezia's exact equation
   `(A(x) - 1) * ((2 - 11*x + 14*x^2 - 8*x^3) + (2 - 3*x)*S(x)) = x*(4 - 10*x + 8*x^2)`.
4. `a371798_rationalized_eq`: the rationalized linear form
   `2*(1 - 4*x)*(2 - 2*x + x^2)*A(x) = (2 - 9*x + 4*x^2) + (2 - 3*x)*S(x)`.
-/

namespace OEIS371798

open scoped BigOperators
open Finset PowerSeries

private lemma coeff_two_mul (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  rw [two_mul, map_add, two_mul]

private lemma coeff_four_mul (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (4 * f) = 4 * PowerSeries.coeff n f := by
  have h : (4 : PowerSeries ℚ) * f = 2 * (2 * f) := by ring
  rw [h, coeff_two_mul, coeff_two_mul]
  ring

private lemma two_ne_zero_ps : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h0 := congr_arg PowerSeries.constantCoeff h
  have h2 : PowerSeries.constantCoeff (2 : PowerSeries ℚ) = 2 := by
    rw [show (2 : PowerSeries ℚ) = 1 + 1 by norm_num, map_add, map_one]
    norm_num
  rw [h2, map_zero] at h0
  norm_num at h0

/-! ### Section 1: Catalan Series and the Formal Square Root `S(x) = √(1 - 4x)` -/

/-- The Catalan generating function `C(x) = ∑_{n ≥ 0} C_n x^n ∈ ℚ[[x]]`. -/
noncomputable def catSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

/-- The formal square root `S(x) = 1 - 2x C(x) = √(1 - 4x) ∈ ℚ[[x]]`. -/
noncomputable def sqrtSeries : PowerSeries ℚ :=
  1 - 2 * X * catSeries

/-- Functional equation of the Catalan generating function: `C(x) = 1 + x C(x)^2`. -/
theorem catSeries_eq : catSeries = 1 + X * catSeries ^ 2 := by
  ext n
  cases n with
  | zero =>
      simp [catSeries]
  | succ n =>
      conv_lhs => rw [catSeries, PowerSeries.coeff_mk]
      rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
        PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i catSeries * PowerSeries.coeff j catSeries) n]
      simp only [catSeries, PowerSeries.coeff_mk]
      rw [catalan_succ']
      push_cast
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (catalan i : ℚ) * (catalan j : ℚ)) n

/-- `S(x) = 1 - 2x C(x)` satisfies `S(x)^2 = 1 - 4x` in `ℚ[[x]]`. -/
theorem sqrtSeries_sq : sqrtSeries ^ 2 = 1 - 4 * X := by
  have hC : X * catSeries ^ 2 = catSeries - 1 := by
    have h := catSeries_eq
    linear_combination -h
  unfold sqrtSeries
  calc
    (1 - 2 * X * catSeries) ^ 2
        = 1 - 4 * X * catSeries + 4 * X * (X * catSeries ^ 2) := by ring
    _ = 1 - 4 * X * catSeries + 4 * X * (catSeries - 1) := by rw [hC]
    _ = 1 - 4 * X := by ring

@[simp] lemma constantCoeff_sqrtSeries : PowerSeries.constantCoeff sqrtSeries = 1 := by
  simp [sqrtSeries]

private lemma sqrtSeries_ne_zero : sqrtSeries ≠ 0 := by
  intro h
  have h0 := congr_arg PowerSeries.constantCoeff h
  simp at h0

/-! ### Section 2: Shifted Central Binomial Series `B_k(x) = ∑_{m ≥ 0} C(2m + k, m) x^m` -/

/-- The formal power series `B_k(x) = ∑_{m ≥ 0} binomial(2m + k, m) x^m ∈ ℚ[[x]]`. -/
noncomputable def binomSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ((2 * m + k).choose m : ℚ)

/-- Formal derivative helper: `d/dx (∑ c_n x^n) = ∑ (n + 1) c_{n+1} x^n`. -/
private noncomputable def fderivPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

private lemma fderivPS_mul (f g : PowerSeries ℚ) :
    fderivPS (f * g) = fderivPS f * g + f * fderivPS g := by
  ext n
  simp only [fderivPS, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) (n + 1),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff j g) n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * (((j + 1 : ℕ) : ℚ) * PowerSeries.coeff (j + 1) g)) n]
  have h1 :
      ∑ i ∈ range (n + 1),
        ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n - i) g =
      ∑ i ∈ range (n + 2),
        (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
  have h2 :
      ∑ i ∈ range (n + 1),
        PowerSeries.coeff i f * (((n - i + 1 : ℕ) : ℚ) * PowerSeries.coeff (n - i + 1) g) =
      ∑ i ∈ range (n + 2),
        ((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < n + 1 := Finset.mem_range.mp hi
    have heq : n + 1 - i = n - i + 1 := by omega
    rw [heq]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hadd : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le hle
  linear_combination (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) * hadd.symm

private lemma eq_const_of_fderivPS_eq_zero {f : PowerSeries ℚ} (hf : fderivPS f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
      have h0 : PowerSeries.coeff n (fderivPS f) = 0 := by rw [hf]; simp
      simp only [fderivPS, PowerSeries.coeff_mk] at h0
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hc : PowerSeries.coeff (n + 1) f = 0 := (mul_eq_zero.mp h0).resolve_left hne
      simp [hc]

private lemma fderivPS_one_sub_four_X : fderivPS (1 - 4 * X) = -4 := by
  ext n
  rw [fderivPS, PowerSeries.coeff_mk, map_sub, coeff_four_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_X, map_neg, show (4 : PowerSeries ℚ) = 4 * 1 by ring, coeff_four_mul,
    PowerSeries.coeff_one]
  cases n with
  | zero => norm_num
  | succ n => simp

private lemma central_binom_succ (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = (4 * n + 2) * (2 * n).choose n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hs1 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  have hs2 : 2 * n - n = n := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hf : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
    have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hmul :
      (n + 1) * (2 * (n + 1)).choose (n + 1) * (n.factorial * n.factorial * (n + 1)) =
      (4 * n + 2) * (2 * n).choose n * (n.factorial * n.factorial * (n + 1)) := by
    calc
      (n + 1) * (2 * (n + 1)).choose (n + 1) * (n.factorial * n.factorial * (n + 1))
          = (2 * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial) * ((n + 1) * n.factorial) := by ring
      _ = (2 * (n + 1)).choose (n + 1) * (n + 1).factorial * (n + 1).factorial := by
            rw [Nat.factorial_succ]
      _ = (2 * (n + 1)).factorial := h1
      _ = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := hf
      _ = (2 * n + 2) * (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by rw [h2]
      _ = (4 * n + 2) * (2 * n).choose n * (n.factorial * n.factorial * (n + 1)) := by ring
  have hpos : 0 < n.factorial * n.factorial * (n + 1) := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma diff_eq_binomSeries_zero :
    (1 - 4 * X) * fderivPS (binomSeries 0) = 2 * binomSeries 0 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_four_mul, coeff_two_mul]
  cases n with
  | zero =>
      simp [fderivPS, binomSeries]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [fderivPS, binomSeries, PowerSeries.coeff_mk, add_zero]
      have hcb : (((n + 1 + 1) * (2 * (n + 1 + 1)).choose (n + 1 + 1) : ℕ) : ℚ) =
          (((4 * (n + 1) + 2) * (2 * (n + 1)).choose (n + 1) : ℕ) : ℚ) := by
        exact_mod_cast central_binom_succ (n + 1)
      push_cast at hcb ⊢
      linarith

/-- Central binomial generating function identity: `S(x) * B_0(x) = 1`. -/
theorem sqrtSeries_mul_binomSeries_zero : sqrtSeries * binomSeries 0 = 1 := by
  have hS_deriv : sqrtSeries * fderivPS sqrtSeries = -2 := by
    have hsq := congr_arg fderivPS sqrtSeries_sq
    rw [pow_two, fderivPS_mul, fderivPS_one_sub_four_X] at hsq
    have h2 : (2 : PowerSeries ℚ) * (sqrtSeries * fderivPS sqrtSeries) = 2 * (-2) := by
      linear_combination hsq
    exact mul_left_cancel₀ two_ne_zero_ps h2
  have hzero : fderivPS (sqrtSeries * binomSeries 0) = 0 := by
    have hmul : sqrtSeries * fderivPS (sqrtSeries * binomSeries 0) = 0 := by
      rw [fderivPS_mul]
      calc
        sqrtSeries * (fderivPS sqrtSeries * binomSeries 0 + sqrtSeries * fderivPS (binomSeries 0))
            = (sqrtSeries * fderivPS sqrtSeries) * binomSeries 0 +
                sqrtSeries ^ 2 * fderivPS (binomSeries 0) := by ring
        _ = (-2) * binomSeries 0 + (1 - 4 * X) * fderivPS (binomSeries 0) := by
              rw [hS_deriv, sqrtSeries_sq]
        _ = (-2) * binomSeries 0 + 2 * binomSeries 0 := by rw [diff_eq_binomSeries_zero]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left sqrtSeries_ne_zero
  have hconst := eq_const_of_fderivPS_eq_zero hzero
  have hc0 : PowerSeries.constantCoeff (sqrtSeries * binomSeries 0) = 1 := by
    simp [binomSeries]
  rw [hc0, map_one] at hconst
  exact hconst

private lemma two_mul_choose_odd (n : ℕ) :
    2 * (2 * n + 1).choose n = (2 * (n + 1)).choose (n + 1) := by
  have h := Nat.choose_succ_succ (2 * n + 1) n
  have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega)]
    have : 2 * n + 1 - n = n + 1 := by omega
    rw [this]
  have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [heq, h, hsym]
  omega

private lemma binomSeries_one_eq : binomSeries 1 = binomSeries 0 * catSeries := by
  have h2x : (2 * X) * binomSeries 1 = binomSeries 0 - 1 := by
    ext n
    rw [mul_assoc, coeff_two_mul, map_sub, PowerSeries.coeff_one]
    cases n with
    | zero =>
        simp [binomSeries]
    | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, if_neg (Nat.succ_ne_zero n), sub_zero]
        simp only [binomSeries, PowerSeries.coeff_mk, add_zero]
        exact_mod_cast two_mul_choose_odd n
  have h2x_rhs : (2 * X) * (binomSeries 0 * catSeries) = binomSeries 0 - 1 := by
    have hSB := sqrtSeries_mul_binomSeries_zero
    unfold sqrtSeries at hSB
    linear_combination -hSB
  have heq : (2 * X) * binomSeries 1 = (2 * X) * (binomSeries 0 * catSeries) := by
    rw [h2x, h2x_rhs]
  have hne : (2 * X : PowerSeries ℚ) ≠ 0 := mul_ne_zero two_ne_zero_ps PowerSeries.X_ne_zero
  exact mul_left_cancel₀ hne heq

private lemma X_mul_binomSeries_add_two (k : ℕ) :
    X * binomSeries (k + 2) = binomSeries (k + 1) - binomSeries k := by
  ext n
  rw [map_sub]
  cases n with
  | zero =>
      simp [binomSeries]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp only [binomSeries, PowerSeries.coeff_mk]
      have hpas : (2 * (n + 1) + (k + 1)).choose (n + 1) =
          (2 * (n + 1) + k).choose n + (2 * (n + 1) + k).choose (n + 1) := by
        have heq : 2 * (n + 1) + (k + 1) = (2 * (n + 1) + k) + 1 := by omega
        rw [heq, Nat.choose_succ_succ]
      have heq2 : 2 * n + (k + 2) = 2 * (n + 1) + k := by omega
      rw [heq2]
      have hpasQ : ((2 * (n + 1) + (k + 1)).choose (n + 1) : ℚ) =
          ((2 * (n + 1) + k).choose n : ℚ) + ((2 * (n + 1) + k).choose (n + 1) : ℚ) := by
        exact_mod_cast hpas
      linarith

/-- **Shifted Central Binomial Identity**:
For every `k : ℕ`, `B_k(x) = B_0(x) * C(x)^k` in `ℚ[[x]]`. -/
theorem binomSeries_eq : ∀ (k : ℕ), binomSeries k = binomSeries 0 * catSeries ^ k
  | 0 => by simp
  | 1 => by simpa using binomSeries_one_eq
  | k + 2 => by
      have hXne : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
      apply mul_left_cancel₀ hXne
      rw [X_mul_binomSeries_add_two k, binomSeries_eq (k + 1), binomSeries_eq k]
      have hC : X * catSeries ^ 2 = catSeries - 1 := by
        have h := catSeries_eq
        linear_combination -h
      calc
        binomSeries 0 * catSeries ^ (k + 1) - binomSeries 0 * catSeries ^ k
            = binomSeries 0 * catSeries ^ k * (catSeries - 1) := by ring
        _ = binomSeries 0 * catSeries ^ k * (X * catSeries ^ 2) := by rw [← hC]
        _ = X * (binomSeries 0 * catSeries ^ (k + 2)) := by ring

/-! ### Section 3: General `q`-Parametric Sequence and Generating Function -/

/-- General `q`-parametric alternating central-binomial sum:
`aSeq q 0 = 1`, and for `n ≥ 1`,
`aSeq q n = ∑_{k=0}^{⌊n/2⌋} q^k * binomial(2*n - 2*k - 1, n - 2*k)`.
For `q = -1`, this is OEIS A371798. -/
def aSeq (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      ∑ k ∈ range ((n + 1) / 2 + 1),
        q ^ k * ((2 * (n + 1) - 2 * k - 1).choose (n + 1 - 2 * k) : ℚ)

/-- Ordinary generating function `A_q(x) = ∑_{n ≥ 0} aSeq q n * x^n ∈ ℚ[[x]]`. -/
noncomputable def aSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (aSeq q)

/-- Tail series collecting the `k ≥ 1` summands of `aSeries q`. -/
private noncomputable def tailSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ range (n / 2),
      q ^ (k + 1) * PowerSeries.coeff (n - 2 * (k + 1)) (binomSeries (2 * k + 1))

/-- Finite partial sum of the tail series up to `N` terms. -/
private noncomputable def tailPartial (q : ℚ) (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range N, PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1)

private lemma coeff_X_pow_mul_eq : ∀ (m n : ℕ) (f : PowerSeries ℚ),
    PowerSeries.coeff n (X ^ m * f) = if m ≤ n then PowerSeries.coeff (n - m) f else 0
  | 0, n, f => by simp
  | m + 1, 0, f => by
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp
  | m + 1, n + 1, f => by
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul_eq m n f]
      simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

private lemma coeff_tailPartial_eq_tailSeries (q : ℚ) {n N : ℕ} (hN : n / 2 ≤ N) :
    PowerSeries.coeff n (tailPartial q N) = PowerSeries.coeff n (tailSeries q) := by
  unfold tailPartial tailSeries
  rw [map_sum, PowerSeries.coeff_mk]
  have hterm : ∀ k,
      PowerSeries.coeff n (PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1)) =
      if 2 * (k + 1) ≤ n then
        q ^ (k + 1) * PowerSeries.coeff (n - 2 * (k + 1)) (binomSeries (2 * k + 1))
      else 0 := by
    intro k
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.range_mono hN)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < n / 2 := Finset.mem_range.mp hk
    rw [if_pos (by omega)]
  · intro k _ hnot
    have hkge : n / 2 ≤ k := by
      rw [Finset.mem_range] at hnot
      omega
    rw [if_neg (by omega)]

private lemma tailPartial_mul_telescoping (q : ℚ) (N : ℕ) :
    tailPartial q (N + 1) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) =
      PowerSeries.C q * X ^ 2 * binomSeries 1 -
        PowerSeries.C (q ^ (N + 2)) * X ^ (2 * (N + 2)) * binomSeries (2 * (N + 1) + 1) := by
  unfold tailPartial
  rw [Finset.sum_mul]
  have hstep : ∀ k : ℕ,
      (PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1)) *
        (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) =
      PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1) -
      PowerSeries.C (q ^ ((k + 1) + 1)) * X ^ (2 * ((k + 1) + 1)) * binomSeries (2 * (k + 1) + 1) := by
    intro k
    have hB : binomSeries (2 * k + 1) * catSeries ^ 2 = binomSeries (2 * (k + 1) + 1) := by
      rw [binomSeries_eq (2 * k + 1), binomSeries_eq (2 * (k + 1) + 1)]
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this]
      ring
    have hX : (X : PowerSeries ℚ) ^ (2 * (k + 1)) * X ^ 2 = X ^ (2 * ((k + 1) + 1)) := by
      rw [← pow_add]
      congr 1
    have hq : PowerSeries.C (q ^ (k + 1)) * PowerSeries.C q = PowerSeries.C (q ^ ((k + 1) + 1)) := by
      rw [← map_mul]
      congr 1
      ring
    calc
      (PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1)) *
          (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)
          = PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1) -
              (PowerSeries.C (q ^ (k + 1)) * PowerSeries.C q) *
                (X ^ (2 * (k + 1)) * X ^ 2) * (binomSeries (2 * k + 1) * catSeries ^ 2) := by ring
      _ = PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1) -
            PowerSeries.C (q ^ ((k + 1) + 1)) * X ^ (2 * ((k + 1) + 1)) *
              binomSeries (2 * (k + 1) + 1) := by rw [hq, hX, hB]
  simp_rw [hstep]
  let f : ℕ → PowerSeries ℚ := fun k =>
    PowerSeries.C (q ^ (k + 1)) * X ^ (2 * (k + 1)) * binomSeries (2 * k + 1)
  have htel : ∑ k ∈ range (N + 1), (f k - f (k + 1)) = f 0 - f (N + 1) := by
    induction N with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  simpa [f] using htel

private lemma tailSeries_mul_eq (q : ℚ) :
    tailSeries q * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) =
      PowerSeries.C q * X ^ 2 * binomSeries 1 := by
  ext n
  have hagree :
      PowerSeries.coeff n (tailSeries q * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) =
      PowerSeries.coeff n (tailPartial q (n + 1) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (tailSeries q) *
          PowerSeries.coeff j (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) n,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (tailPartial q (n + 1)) *
          PowerSeries.coeff j (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdiv : i / 2 ≤ n + 1 := by omega
    rw [coeff_tailPartial_eq_tailSeries q hdiv]
  rw [hagree, tailPartial_mul_telescoping q n, map_sub]
  have hzero :
      PowerSeries.coeff n
        (PowerSeries.C (q ^ (n + 2)) * X ^ (2 * (n + 2)) * binomSeries (2 * (n + 1) + 1)) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq, if_neg (by omega), mul_zero]
  rw [hzero, sub_zero]

private lemma two_mul_aSeries_eq (q : ℚ) :
    2 * aSeries q = 1 + binomSeries 0 + 2 * tailSeries q := by
  ext n
  rw [coeff_two_mul, map_add, map_add, coeff_two_mul, aSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  cases n with
  | zero =>
      simp [aSeq, binomSeries, tailSeries]
      norm_num
  | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), zero_add]
      dsimp only [aSeq]
      unfold tailSeries
      rw [PowerSeries.coeff_mk, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero]
      have h0 : 2 * ((2 * (n + 1) - 1).choose (n + 1) : ℚ) =
          PowerSeries.coeff (n + 1) (binomSeries 0) := by
        simp only [binomSeries, PowerSeries.coeff_mk, add_zero]
        have heq : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [heq]
        have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
          rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega)]
          have : 2 * n + 1 - n = n + 1 := by omega
          rw [this]
        rw [hsym]
        exact_mod_cast two_mul_choose_odd n
      have htail :
          ∑ k ∈ range ((n + 1) / 2),
            q ^ (k + 1) * ((2 * (n + 1) - 2 * (k + 1) - 1).choose (n + 1 - 2 * (k + 1)) : ℚ) =
          ∑ k ∈ range ((n + 1) / 2),
            q ^ (k + 1) * PowerSeries.coeff (n + 1 - 2 * (k + 1)) (binomSeries (2 * k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < (n + 1) / 2 := Finset.mem_range.mp hk
        simp only [binomSeries, PowerSeries.coeff_mk]
        have harg : 2 * (n + 1) - 2 * (k + 1) - 1 = 2 * (n + 1 - 2 * (k + 1)) + (2 * k + 1) := by omega
        rw [harg]
      rw [htail, mul_add, h0]
      ring

/-- **Main Theorem 1 (General `q`-Parametric Linear Equation)**:
For every `q : ℚ`, the generating function `A_q(x)` of `aSeq q` satisfies
`(q(1 - 4x) + (2 - q + 2qx) S(x)) * A_q(x) = 1 + S(x)` in `ℚ[[x]]`,
where `S(x) = 1 - 2x C(x) = √(1 - 4x)`. -/
theorem aSeries_linear_eq (q : ℚ) :
    (PowerSeries.C q * (1 - 4 * X) +
      (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) * sqrtSeries) * aSeries q =
      1 + sqrtSeries := by
  have h1 := two_mul_aSeries_eq q
  have h2 := tailSeries_mul_eq q
  have hSB := sqrtSeries_mul_binomSeries_zero
  have hB1 : sqrtSeries * binomSeries 1 = catSeries := by
    rw [binomSeries_one_eq, ← mul_assoc, hSB, one_mul]
  have hC : X * catSeries ^ 2 = catSeries - 1 := by
    have h := catSeries_eq
    linear_combination -h
  have h2xC : 2 * X * catSeries = 1 - sqrtSeries := by
    unfold sqrtSeries; ring
  have hM :
      2 * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) =
        (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) + PowerSeries.C q * sqrtSeries := by
    calc
      2 * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)
          = 2 - PowerSeries.C q * (2 * X * (X * catSeries ^ 2)) := by ring
      _ = 2 - PowerSeries.C q * (2 * X * (catSeries - 1)) := by rw [hC]
      _ = 2 - PowerSeries.C q * (2 * X * catSeries - 2 * X) := by ring
      _ = 2 - PowerSeries.C q * (1 - sqrtSeries - 2 * X) := by rw [h2xC]
      _ = (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) + PowerSeries.C q * sqrtSeries := by ring
  have hkey :
      2 * sqrtSeries * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) * (2 * aSeries q) =
        2 * (1 + sqrtSeries) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
          4 * PowerSeries.C q * X ^ 2 * catSeries := by
    calc
      2 * sqrtSeries * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) * (2 * aSeries q)
          = 2 * sqrtSeries * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) *
              (1 + binomSeries 0 + 2 * tailSeries q) := by rw [h1]
      _ = 2 * (sqrtSeries + sqrtSeries * binomSeries 0) *
              (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
            4 * sqrtSeries * (tailSeries q * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) := by
            ring
      _ = 2 * (sqrtSeries + 1) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
            4 * sqrtSeries * (PowerSeries.C q * X ^ 2 * binomSeries 1) := by rw [hSB, h2]
      _ = 2 * (1 + sqrtSeries) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
            4 * PowerSeries.C q * X ^ 2 * (sqrtSeries * binomSeries 1) := by ring
      _ = 2 * (1 + sqrtSeries) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
            4 * PowerSeries.C q * X ^ 2 * catSeries := by rw [hB1]
  have hLHS :
      2 * sqrtSeries * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) * (2 * aSeries q) =
        2 * ((PowerSeries.C q * (1 - 4 * X) +
          (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) * sqrtSeries) * aSeries q) := by
    calc
      2 * sqrtSeries * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) * (2 * aSeries q)
          = 2 * sqrtSeries * (2 * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) * aSeries q := by ring
      _ = 2 * sqrtSeries * ((2 - PowerSeries.C q + 2 * PowerSeries.C q * X) +
            PowerSeries.C q * sqrtSeries) * aSeries q := by rw [hM]
      _ = 2 * ((PowerSeries.C q * sqrtSeries ^ 2 +
            (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) * sqrtSeries) * aSeries q) := by ring
      _ = 2 * ((PowerSeries.C q * (1 - 4 * X) +
            (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) * sqrtSeries) * aSeries q) := by
            rw [sqrtSeries_sq]
  have hRHS :
      2 * (1 + sqrtSeries) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
        4 * PowerSeries.C q * X ^ 2 * catSeries =
      2 * (1 + sqrtSeries) := by
    calc
      2 * (1 + sqrtSeries) * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2) +
          4 * PowerSeries.C q * X ^ 2 * catSeries
          = (1 + sqrtSeries) * (2 * (1 - PowerSeries.C q * X ^ 2 * catSeries ^ 2)) +
              2 * PowerSeries.C q * X * (2 * X * catSeries) := by ring
      _ = (1 + sqrtSeries) * ((2 - PowerSeries.C q + 2 * PowerSeries.C q * X) +
              PowerSeries.C q * sqrtSeries) +
            2 * PowerSeries.C q * X * (1 - sqrtSeries) := by rw [hM, h2xC]
      _ = 2 + 2 * sqrtSeries - PowerSeries.C q + PowerSeries.C q * sqrtSeries ^ 2 +
            4 * PowerSeries.C q * X := by ring
      _ = 2 + 2 * sqrtSeries - PowerSeries.C q + PowerSeries.C q * (1 - 4 * X) +
            4 * PowerSeries.C q * X := by rw [sqrtSeries_sq]
      _ = 2 * (1 + sqrtSeries) := by ring
  rw [hLHS, hRHS] at hkey
  exact mul_left_cancel₀ two_ne_zero_ps hkey

/-! ### Section 4: Resolution of Spezia's Conjecture on OEIS A371798 (`q = -1`) -/

/-- The OEIS A371798 sequence (`q = -1`). -/
def A371798 (n : ℕ) : ℚ := aSeq (-1) n

/-- Ordinary generating function of OEIS A371798. -/
noncomputable def A371798Series : PowerSeries ℚ := aSeries (-1)

/-- Simplified linear equation for OEIS A371798:
`((4x - 1) + (3 - 2x) S(x)) * A(x) = 1 + S(x)`. -/
theorem a371798_linear_eq :
    ((4 * X - 1) + (3 - 2 * X) * sqrtSeries) * A371798Series = 1 + sqrtSeries := by
  have h := aSeries_linear_eq (-1)
  simp only [map_neg, map_one] at h
  unfold A371798Series
  linear_combination h

/-- **Main Theorem 2 (Resolution of Spezia's Conjecture on OEIS A371798)**:
In `ℚ[[x]]`,
`(A(x) - 1) * ((2 - 11x + 14x^2 - 8x^3) + (2 - 3x) S(x)) = x * (4 - 10x + 8x^2)`,
matching Stefano Spezia's December 27, 2024 conjectured generating function
`1 + x*(4 - 10*x + 8*x^2) / (2 - 11*x + 14*x^2 - 8*x^3 + (2 - 3*x)*sqrt(1 - 4*x))`
from Elizalde et al. (arXiv:2412.16368, p. 13). -/
theorem conjecture_spezia_a371798 :
    (A371798Series - 1) *
      ((2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3) + (2 - 3 * X) * sqrtSeries) =
      X * (4 - 10 * X + 8 * X ^ 2) := by
  let P : PowerSeries ℚ := (4 * X - 1) + (3 - 2 * X) * sqrtSeries
  have hP : P * A371798Series = 1 + sqrtSeries := a371798_linear_eq
  have hPne : P ≠ 0 := by
    intro h
    have hc := congr_arg PowerSeries.constantCoeff h
    have h3 : PowerSeries.constantCoeff (3 : PowerSeries ℚ) = 3 := by
      rw [show (3 : PowerSeries ℚ) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
      norm_num
    simp [P, h3] at hc
    norm_num at hc
  apply mul_left_cancel₀ hPne
  have hPA : P * (A371798Series - 1) = (2 - 4 * X) + (2 * X - 2) * sqrtSeries := by
    calc
      P * (A371798Series - 1) = P * A371798Series - P := by ring
      _ = (1 + sqrtSeries) - ((4 * X - 1) + (3 - 2 * X) * sqrtSeries) := by rw [hP]
      _ = (2 - 4 * X) + (2 * X - 2) * sqrtSeries := by ring
  rw [← mul_assoc, hPA]
  have hS2 : sqrtSeries ^ 2 = 1 - 4 * X := sqrtSeries_sq
  calc
    ((2 - 4 * X) + (2 * X - 2) * sqrtSeries) *
        ((2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3) + (2 - 3 * X) * sqrtSeries)
        = (2 - 4 * X) * (2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3) +
            (2 * X - 2) * (2 - 3 * X) * sqrtSeries ^ 2 +
            ((2 - 4 * X) * (2 - 3 * X) +
              (2 * X - 2) * (2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3)) * sqrtSeries := by ring
    _ = (2 - 4 * X) * (2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3) +
            (2 * X - 2) * (2 - 3 * X) * (1 - 4 * X) +
            ((2 - 4 * X) * (2 - 3 * X) +
              (2 * X - 2) * (2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3)) * sqrtSeries := by rw [hS2]
    _ = P * (X * (4 - 10 * X + 8 * X ^ 2)) := by
          dsimp only [P]
          ring

/-- Rationalized linear equation for OEIS A371798 (eliminating `√(1 - 4x)` from the denominator):
`2*(1 - 4x)*(2 - 2x + x^2) * A(x) = (2 - 9x + 4x^2) + (2 - 3x) * S(x)`. -/
theorem a371798_rationalized_eq :
    2 * (1 - 4 * X) * (2 - 2 * X + X ^ 2) * A371798Series =
      (2 - 9 * X + 4 * X ^ 2) + (2 - 3 * X) * sqrtSeries := by
  have h := a371798_linear_eq
  have hS2 : sqrtSeries ^ 2 = 1 - 4 * X := sqrtSeries_sq
  have hmul := congr_arg (fun t => ((3 - 2 * X) * sqrtSeries - (4 * X - 1)) * t) h
  have hL :
      ((3 - 2 * X) * sqrtSeries - (4 * X - 1)) *
        (((4 * X - 1) + (3 - 2 * X) * sqrtSeries) * A371798Series) =
      4 * (1 - 4 * X) * (2 - 2 * X + X ^ 2) * A371798Series := by
    calc
      ((3 - 2 * X) * sqrtSeries - (4 * X - 1)) *
          (((4 * X - 1) + (3 - 2 * X) * sqrtSeries) * A371798Series)
          = ((3 - 2 * X) ^ 2 * sqrtSeries ^ 2 - (4 * X - 1) ^ 2) * A371798Series := by ring
      _ = ((3 - 2 * X) ^ 2 * (1 - 4 * X) - (4 * X - 1) ^ 2) * A371798Series := by rw [hS2]
      _ = 4 * (1 - 4 * X) * (2 - 2 * X + X ^ 2) * A371798Series := by ring
  have hR :
      ((3 - 2 * X) * sqrtSeries - (4 * X - 1)) * (1 + sqrtSeries) =
      2 * ((2 - 9 * X + 4 * X ^ 2) + (2 - 3 * X) * sqrtSeries) := by
    calc
      ((3 - 2 * X) * sqrtSeries - (4 * X - 1)) * (1 + sqrtSeries)
          = (3 - 2 * X) * sqrtSeries ^ 2 - (4 * X - 1) +
              ((3 - 2 * X) - (4 * X - 1)) * sqrtSeries := by ring
      _ = (3 - 2 * X) * (1 - 4 * X) - (4 * X - 1) +
              ((3 - 2 * X) - (4 * X - 1)) * sqrtSeries := by rw [hS2]
      _ = 2 * ((2 - 9 * X + 4 * X ^ 2) + (2 - 3 * X) * sqrtSeries) := by ring
  rw [hL, hR] at hmul
  have h2 : (2 : PowerSeries ℚ) * (2 * (1 - 4 * X) * (2 - 2 * X + X ^ 2) * A371798Series) =
      2 * ((2 - 9 * X + 4 * X ^ 2) + (2 - 3 * X) * sqrtSeries) := by
    linear_combination hmul
  exact mul_left_cancel₀ two_ne_zero_ps h2

/-- Exact evaluation of the initial 10 terms of OEIS A371798 (`n = 0..9`):
`1, 1, 2, 7, 26, 96, 356, 1331, 5014, 19006`. -/
theorem a371798_initial :
    A371798 0 = 1 ∧ A371798 1 = 1 ∧ A371798 2 = 2 ∧ A371798 3 = 7 ∧ A371798 4 = 26 ∧
    A371798 5 = 96 ∧ A371798 6 = 356 ∧ A371798 7 = 1331 ∧ A371798 8 = 5014 ∧
    A371798 9 = 19006 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold A371798 aSeq
    norm_num [Finset.sum_range_succ, Nat.choose]

end OEIS371798
