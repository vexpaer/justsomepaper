/-
Copyright 2026 Ximing Wang. All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at


    https://www.apache.org/licenses/LICENSE-2.0


Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic


/-!
# OEIS A395454 & A395452: Resolution of Per W. Alexandersson's Differential Recurrence Conjecture


This file formalizes and proves the open conjecture of Per W. Alexandersson (Jun 27, 2026)
in [OEIS A395454](https://oeis.org/A395454) (Peter Luschny, Apr 23, 2026), together with
a one-parameter generalization covering [OEIS A395452](https://oeis.org/A395452) and
[OEIS A201637](https://oeis.org/A201637), the four-term coefficient recurrence, nonnegativity,
closed-form boundary values, and the row-sum identity to [OEIS A053871](https://oeis.org/A053871).


## Main Results
1. `A_rev_succ`: 1-step differential recurrence for reversed second-order Eulerian polynomials.
2. `P_param_recurrence`: Master parametric 2-step differential recurrence for arbitrary `λ : ℤ`.
3. `alexandersson_conjecture_A395454`: Exact resolution of Per W. Alexandersson's conjecture
   (in 1-based row indexing `P_Alex n = P_A395454 (n - 1)` for `n ≥ 3`).
4. `recurrence_A395452`: Companion 2-step differential recurrence for OEIS A395452 (`λ = 1`).
5. `T_A395454_recurrence`: Positive-coefficient 4-term recurrence for `T_A395454 n k`.
6. `T_A395454_nonneg`, `T_A395454_col0`, `T_A395454_diag`, `T_A395454_col1`,
   `T_A395454_subdiag`, and `rowSum_A395454_eq_A053871`.
-/


namespace OEIS395454


open Finset Polynomial


/-! ### Section 1: Second-Order Eulerian Numbers `A201637` and Reversed Polynomials -/


/-- Second-order Eulerian numbers `E2(n, k)` ([OEIS A201637](https://oeis.org/A201637),
Graham–Knuth–Patashnik indexing). -/
def E2 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
    ((k + 2 : ℕ) : ℤ) * E2 n (k + 1) + (2 * ((n + 1 : ℕ) : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) * E2 n k


@[simp] lemma E2_zero_zero : E2 0 0 = 1 := rfl
@[simp] lemma E2_zero_succ (k : ℕ) : E2 0 (k + 1) = 0 := rfl
@[simp] lemma E2_succ_zero (n : ℕ) : E2 (n + 1) 0 = 1 := rfl


lemma E2_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) : E2 n k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [E2]
      cases n with
      | zero =>
        cases k with
        | zero => norm_num [E2]
        | succ k' => simp [E2]
      | succ m =>
        have h1 : E2 (m + 1) (k + 1) = 0 := ih (by omega) (by omega)
        have h2 : E2 (m + 1) k = 0 := ih (by omega) (by omega)
        rw [h1, h2]
        ring


lemma E2_eq_zero_of_gt {n k : ℕ} (hk : n < k) : E2 n k = 0 := by
  cases n with
  | zero =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact E2_zero_succ k'
  | succ m =>
    exact E2_eq_zero_of_ge (Nat.succ_pos m) (by omega)


/-- Reversed second-order Eulerian polynomial `A_rev j = ∑_{m=0}^j E2(j, m) X^{j - m}`. -/
noncomputable def A_rev (j : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (j + 1), Polynomial.C (E2 j m) * Polynomial.X ^ (j - m)


@[simp]
lemma A_rev_zero : A_rev 0 = 1 := by
  simp [A_rev]


lemma coeff_A_rev (j k : ℕ) :
    (A_rev j).coeff k = if k ≤ j then E2 j (j - k) else 0 := by
  unfold A_rev
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hle
  · rw [Finset.sum_eq_single (j - k)]
    · have : j - (j - k) = k := by omega
      simp [this]
    · intro m hm hne
      rw [Finset.mem_range] at hm
      have : k ≠ j - m := by omega
      simp [this]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have : k ≠ j - m := by omega
    simp [this]


/-- Helper for coefficients of `(X - X^2) * derivative p`. -/
lemma coeff_eulerian_deriv (p : Polynomial ℤ) (k : ℕ) :
    ((Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative p).coeff k =
      (k : ℤ) * p.coeff k - (if 1 ≤ k then ((k - 1 : ℕ) : ℤ) * p.coeff (k - 1) else 0) := by
  rw [sub_mul, Polynomial.coeff_sub]
  have h1 : (Polynomial.X * Polynomial.derivative p).coeff k = (k : ℤ) * p.coeff k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
  have h2 : (Polynomial.X ^ 2 * Polynomial.derivative p).coeff k =
      if 1 ≤ k then ((k - 1 : ℕ) : ℤ) * p.coeff (k - 1) else 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with h2le h1le
    · rw [Polynomial.coeff_derivative]
      have hsub : k - 2 + 1 = k - 1 := by omega
      have hc : ((k - 2 : ℕ) : ℤ) + 1 = ((k - 1 : ℕ) : ℤ) := by omega
      rw [hsub, ← hc]
      ring
    · omega
    · have hk1 : k = 1 := by omega
      subst hk1
      simp
    · rfl
  rw [h1, h2]


/-- **1-step differential recurrence** for the reversed second-order Eulerian polynomials `A_rev`. -/
theorem A_rev_succ (j : ℕ) :
    A_rev (j + 1) =
      (Polynomial.C (j : ℤ) + Polynomial.C ((j + 1 : ℕ) : ℤ) * Polynomial.X) * A_rev j
        + (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (A_rev j) := by
  ext k
  rw [Polynomial.coeff_add, coeff_eulerian_deriv, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
  have hX : (Polynomial.X * A_rev j).coeff k = if 1 ≤ k then (A_rev j).coeff (k - 1) else 0 := by
    cases k with
    | zero => simp
    | succ k => simp
  rw [hX, coeff_A_rev, coeff_A_rev, coeff_A_rev]
  cases k with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show ¬ (1 ≤ 0) by omega,
      mul_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    rw [E2_eq_zero_of_ge (Nat.succ_pos j) (le_refl _)]
    cases j with
    | zero => simp [E2]
    | succ m =>
      rw [E2_eq_zero_of_ge (Nat.succ_pos m) (le_refl _)]
      ring
  | succ k =>
    simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hk : k ≤ j
    · by_cases hkj : k + 1 ≤ j
      · simp only [show k + 1 ≤ j + 1 by omega, hkj, hk, ↓reduceIte]
        have hm : j + 1 - (k + 1) = (j - (k + 1)) + 1 := by omega
        have hm2 : j - k = (j - (k + 1)) + 1 := by omega
        rw [hm, E2]
        have hcast1 : (((j - (k + 1)) + 2 : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) + 1 := by omega
        have hcast2 : (2 * ((j + 1 : ℕ) : ℤ) - 1 - (((j - (k + 1)) + 1 : ℕ) : ℤ)) = (j : ℤ) + (k : ℤ) + 1 := by omega
        rw [hcast1, hcast2, ← hm2]
        push_cast
        ring
      · have hkeq : k = j := by omega
        subst hkeq
        simp only [show k + 1 ≤ k + 1 by omega, show ¬ k + 1 ≤ k by omega, le_refl,
          ↓reduceIte, Nat.sub_self, E2_succ_zero]
        cases k with
        | zero => simp [E2]
        | succ m =>
          rw [E2_succ_zero]
          push_cast; ring
    · simp only [show ¬ k + 1 ≤ j + 1 by omega, show ¬ k + 1 ≤ j by omega, hk, ↓reduceIte]
      ring


/-! ### Section 2: Parametric Triangle `T_param` and Master 2-Step Differential Recurrence -/


/-- Parametric triangle `T_param λ n k = ∑_{j=0}^n λ^{n-j} C(n, j) E2(j, n - k)` for `k ≤ n`
(and `0` for `k > n`).
* `λ = -1` gives [OEIS A395454](https://oeis.org/A395454).
* `λ = +1` gives [OEIS A395452](https://oeis.org/A395452).
* `λ = 0` gives reversed [OEIS A201637](https://oeis.org/A201637). -/
def T_param (lam : ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n then
    ∑ j ∈ Finset.range (n + 1), lam ^ (n - j) * (Nat.choose n j : ℤ) * E2 j (n - k)
  else 0


/-- Row generating polynomial `P_param λ n = ∑_{k=0}^n T_param λ n k * X^k`. -/
noncomputable def P_param (lam : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (T_param lam n k) * Polynomial.X ^ k


lemma coeff_P_param (lam : ℤ) (n k : ℕ) :
    (P_param lam n).coeff k = T_param lam n k := by
  unfold P_param
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hle : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  · rw [T_param, if_neg hle]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have : k ≠ m := by omega
    simp [this]


/-- Binomial-shift representation of `P_param lam n` in terms of `A_rev`. -/
theorem P_param_eq_binom_sum (lam : ℤ) (n : ℕ) :
    P_param lam n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (Nat.choose n j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (n - j) * A_rev j := by
  ext k
  rw [coeff_P_param, Polynomial.finsetSum_coeff]
  have hrhs : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.C (Nat.choose n j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (n - j) * A_rev j).coeff k =
        if n - j ≤ k ∧ k ≤ n then lam ^ (n - j) * (Nat.choose n j : ℤ) * E2 j (n - k) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc (Polynomial.C (Nat.choose n j : ℤ)),
      ← map_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', coeff_A_rev]
    split_ifs with h1 h2 h3
    · have hsub : j - (k - (n - j)) = n - k := by omega
      rw [hsub]; ring
    · omega
    · omega
    · simp
    · omega
    · simp
  rw [Finset.sum_congr rfl hrhs]
  unfold T_param
  split_ifs with hkn
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    split_ifs with hcond
    · rfl
    · have hgt : j < n - k := by omega
      rw [E2_eq_zero_of_gt hgt, mul_zero]
  · symm
    apply Finset.sum_eq_zero
    intro j _
    simp [hkn]


/-- **Master Parametric Differential Recurrence** (for all `λ : ℤ` and `m : ℕ`). -/
theorem P_param_recurrence (lam : ℤ) (m : ℕ) :
    P_param lam (m + 2) =
      (Polynomial.C ((m + 1 : ℕ) : ℤ) + Polynomial.C ((m + 2 : ℤ) + lam) * Polynomial.X) *
          P_param lam (m + 1)
        + (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (P_param lam (m + 1))
        - Polynomial.C (2 * lam * ((m + 1 : ℕ) : ℤ)) * Polynomial.X * P_param lam m := by
  rw [P_param_eq_binom_sum lam (m + 1), Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ Finset.range (m + 2),
      (Polynomial.C ((m + 1 : ℕ) : ℤ) + Polynomial.C ((m + 2 : ℤ) + lam) * Polynomial.X) *
          (Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev j) +
        (Polynomial.X - Polynomial.X ^ 2) *
          Polynomial.derivative (Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev j) =
      Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev (j + 1) +
        Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - j) * A_rev j +
        Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ)) *
          (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpow_succ : (Polynomial.C lam * Polynomial.X) ^ (m + 2 - j) =
        Polynomial.C lam * Polynomial.X * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) := by
      rw [show m + 2 - j = (m + 1 - j) + 1 by omega, pow_succ]
      ring
    have hderiv_pow : (Polynomial.X - Polynomial.X ^ 2) *
        Polynomial.derivative ((Polynomial.C lam * Polynomial.X) ^ (m + 1 - j)) =
        Polynomial.C ((m + 1 - j : ℕ) : ℤ) * (1 - Polynomial.X) *
          (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) := by
      generalize m + 1 - j = e
      cases e with
      | zero => simp
      | succ d =>
        rw [mul_pow, ← Polynomial.C_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        have : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ d = Polynomial.X ^ (d + 1) := by
          rw [pow_succ]; ring
        calc (Polynomial.X - Polynomial.X ^ 2) * (Polynomial.C (lam ^ (d + 1)) * (Polynomial.C ((d + 1 : ℕ) : ℤ) * Polynomial.X ^ d))
            = Polynomial.C ((d + 1 : ℕ) : ℤ) * (1 - Polynomial.X) * Polynomial.C (lam ^ (d + 1)) * (Polynomial.X * Polynomial.X ^ d) := by
              ring
          _ = Polynomial.C ((d + 1 : ℕ) : ℤ) * (1 - Polynomial.X) * (Polynomial.C (lam ^ (d + 1)) * Polynomial.X ^ (d + 1)) := by
              rw [this]; ring
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [A_rev_succ j, hpow_succ]
    have h1 : (Polynomial.X - Polynomial.X ^ 2) *
        (Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            Polynomial.derivative ((Polynomial.C lam * Polynomial.X) ^ (m + 1 - j)) * A_rev j +
          Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * Polynomial.derivative (A_rev j)) =
        Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            ((Polynomial.X - Polynomial.X ^ 2) *
              Polynomial.derivative ((Polynomial.C lam * Polynomial.X) ^ (m + 1 - j))) * A_rev j +
          Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) *
            ((Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (A_rev j)) := by ring
    rw [h1, hderiv_pow]
    have hcoeff_eq :
        Polynomial.C ((m + 1 : ℕ) : ℤ) + Polynomial.C ((m + 2 : ℤ) + lam) * Polynomial.X +
          Polynomial.C ((m + 1 - j : ℕ) : ℤ) * (1 - Polynomial.X) =
        (Polynomial.C (j : ℤ) + Polynomial.C ((j + 1 : ℕ) : ℤ) * Polynomial.X) +
          Polynomial.C lam * Polynomial.X +
          Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ)) := by
      have hnat : ((m + 1 - j : ℕ) : ℤ) = (m : ℤ) + 1 - (j : ℤ) := by omega
      rw [hnat]
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
      ring
    set c := Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j)
    have hmap : Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ)) =
        Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ)) * Polynomial.C (Nat.choose (m + 1) j : ℤ) := by
      rw [map_mul]
    rw [hmap]
    calc (Polynomial.C ((m + 1 : ℕ) : ℤ) + Polynomial.C ((m + 2 : ℤ) + lam) * Polynomial.X) * (c * A_rev j) +
          (Polynomial.C (Nat.choose (m + 1) j : ℤ) *
              (Polynomial.C ((m + 1 - j : ℕ) : ℤ) * (1 - Polynomial.X) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j)) * A_rev j +
            c * ((Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (A_rev j)))
        = (Polynomial.C ((m + 1 : ℕ) : ℤ) + Polynomial.C ((m + 2 : ℤ) + lam) * Polynomial.X +
            Polynomial.C ((m + 1 - j : ℕ) : ℤ) * (1 - Polynomial.X)) * c * A_rev j +
          c * ((Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (A_rev j)) := by ring
      _ = ((Polynomial.C (j : ℤ) + Polynomial.C ((j + 1 : ℕ) : ℤ) * Polynomial.X) +
            Polynomial.C lam * Polynomial.X + Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ))) * c * A_rev j +
          c * ((Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (A_rev j)) := by rw [hcoeff_eq]
      _ = c * ((Polynomial.C (j : ℤ) + Polynomial.C ((j + 1 : ℕ) : ℤ) * Polynomial.X) * A_rev j +
            (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (A_rev j)) +
          Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            (Polynomial.C lam * Polynomial.X * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j)) * A_rev j +
          Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ)) * Polynomial.C (Nat.choose (m + 1) j : ℤ) *
            (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev j := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpascal :
      (∑ j ∈ Finset.range (m + 2),
          Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev (j + 1)) +
        (∑ j ∈ Finset.range (m + 2),
          Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - j) * A_rev j) =
      P_param lam (m + 2) := by
    rw [P_param_eq_binom_sum lam (m + 2)]
    have hS1 :
        ∑ j ∈ Finset.range (m + 2),
            Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev (j + 1) =
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.choose (m + 1) k : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - k) * A_rev (k + 1)) +
          A_rev (m + 2) := by
      rw [Finset.sum_range_succ]
      simp
    have hS2 :
        ∑ j ∈ Finset.range (m + 2),
            Polynomial.C (Nat.choose (m + 1) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - j) * A_rev j =
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.choose (m + 1) (k + 1) : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - (k + 1)) * A_rev (k + 1)) +
          (Polynomial.C lam * Polynomial.X) ^ (m + 2) * A_rev 0 := by
      rw [Finset.sum_range_succ']
      simp
    have hRHS :
        ∑ j ∈ Finset.range (m + 3),
            Polynomial.C (Nat.choose (m + 2) j : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - j) * A_rev j =
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.choose (m + 2) (k + 1) : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - (k + 1)) * A_rev (k + 1)) +
          A_rev (m + 2) + (Polynomial.C lam * Polynomial.X) ^ (m + 2) * A_rev 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp
    have hmid :
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.choose (m + 1) k : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 1 - k) * A_rev (k + 1)) +
          (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (Nat.choose (m + 1) (k + 1) : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - (k + 1)) * A_rev (k + 1)) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (Nat.choose (m + 2) (k + 1) : ℤ) * (Polynomial.C lam * Polynomial.X) ^ (m + 2 - (k + 1)) * A_rev (k + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hch : (Nat.choose (m + 2) (k + 1) : ℤ) =
          (Nat.choose (m + 1) k : ℤ) + (Nat.choose (m + 1) (k + 1) : ℤ) := by
        rw [Nat.choose_succ_succ]
        push_cast; ring
      have hsub : m + 2 - (k + 1) = m + 1 - k := by omega
      rw [hch, hsub, map_add]
      ring
    rw [hS1, hS2, hRHS, ← hmid]
    abel
  have habsorb :
      ∑ j ∈ Finset.range (m + 2),
        Polynomial.C (2 * ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ)) *
          (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) * A_rev j =
      Polynomial.C (2 * lam * ((m + 1 : ℕ) : ℤ)) * Polynomial.X * P_param lam m := by
    rw [Finset.sum_range_succ, Nat.sub_self]
    simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, add_zero]
    rw [P_param_eq_binom_sum lam m, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hch : (m + 1 - j) * Nat.choose (m + 1) j = (m + 1) * Nat.choose m j := by
      have h1 : Nat.choose (m + 1) (m + 1 - j) * (m + 1 - j) = (m + 1) * Nat.choose m (m - j) := by
        have h2 := Nat.add_one_mul_choose_eq m (m - j)
        have hs1 : m - j + 1 = m + 1 - j := by omega
        rw [hs1] at h2
        linarith
      rw [Nat.choose_symm (by omega : j ≤ m + 1)] at h1
      rw [Nat.choose_symm (by omega : j ≤ m)] at h1
      linarith
    have hchZ : ((m + 1 - j : ℕ) : ℤ) * (Nat.choose (m + 1) j : ℤ) =
        ((m + 1 : ℕ) : ℤ) * (Nat.choose m j : ℤ) := by
      exact_mod_cast hch
    have hpow : (Polynomial.C lam * Polynomial.X) ^ (m + 1 - j) =
        Polynomial.C lam * Polynomial.X * (Polynomial.C lam * Polynomial.X) ^ (m - j) := by
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]
      ring
    rw [mul_assoc (2 : ℤ), hchZ, hpow]
    simp only [map_mul]
    ring
  rw [hpascal, habsorb]
  ring


/-! ### Section 3: Resolution of Per W. Alexandersson's Conjecture in OEIS A395454 & Companion A395452 -/


/-- Entries of [OEIS A395454](https://oeis.org/A395454) (`λ = -1`). -/
def T_A395454 (n k : ℕ) : ℤ := T_param (-1) n k


/-- Row generating polynomials of [OEIS A395454](https://oeis.org/A395454) (0-based row index `n`). -/
noncomputable def P_A395454 (n : ℕ) : Polynomial ℤ := P_param (-1) n


/-- 1-based row generating polynomials of OEIS A395454 matching Alexandersson's indexing
(`P_Alex 1 = 1`, `P_Alex 2 = 0`, `P_Alex 3 = 2t`, `P_Alex 4 = 6t + 2t^2`, ...). -/
noncomputable def P_Alex (n : ℕ) : Polynomial ℤ := P_A395454 (n - 1)


/-- **0-based form of Alexandersson's Conjecture in OEIS A395454**: for all `n ≥ 2`,
`P_n(t) = (n - 1)(1 + t) P_{n-1}(t) + (t - t^2) P'_{n-1}(t) + 2(n - 1)t P_{n-2}(t)`. -/
theorem recurrence_A395454 {n : ℕ} (hn : 2 ≤ n) :
    P_A395454 n =
      (Polynomial.C ((n - 1 : ℕ) : ℤ) + Polynomial.C ((n - 1 : ℕ) : ℤ) * Polynomial.X) *
          P_A395454 (n - 1)
        + (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (P_A395454 (n - 1))
        + Polynomial.C (2 * ((n - 1 : ℕ) : ℤ)) * Polynomial.X * P_A395454 (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold P_A395454
  rw [P_param_recurrence (-1) m]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  have h1 : ((m + 2 : ℤ) + -1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (2 * (-1 : ℤ) * ((m + 1 : ℕ) : ℤ)) = -(2 * ((m + 1 : ℕ) : ℤ)) := by ring
  rw [h1, h2, map_neg]
  ring


/-- **Exact statement of Per W. Alexandersson's Conjecture (Jun 27, 2026) in OEIS A395454**
(1-based row indexing `P_Alex n = P_A395454 (n - 1)` for all `n ≥ 3`):
`P(n) = (n - 2t + nt - 2) P(n-1) + (t - t^2) P'(n-1) + t(2n - 4) P(n-2)`. -/
theorem alexandersson_conjecture_A395454 {n : ℕ} (hn : 3 ≤ n) :
    P_Alex n =
      (Polynomial.C (n : ℤ) - Polynomial.C 2 * Polynomial.X + Polynomial.C (n : ℤ) * Polynomial.X - Polynomial.C 2) *
          P_Alex (n - 1)
        + (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (P_Alex (n - 1))
        + Polynomial.X * Polynomial.C (2 * (n : ℤ) - 4) * P_Alex (n - 2) := by
  unfold P_Alex
  have h := recurrence_A395454 (n := n - 1) (by omega)
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  have hsub3 : n - 2 - 1 = n - 3 := by omega
  rw [h, hsub1, hsub2, hsub3]
  have hc1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hc1]
  simp only [map_sub, map_mul, map_ofNat]
  ring


/-- Companion row generating polynomials of [OEIS A395452](https://oeis.org/A395452) (`λ = 1`). -/
noncomputable def P_A395452 (n : ℕ) : Polynomial ℤ := P_param 1 n


/-- **Companion 2-step differential recurrence for OEIS A395452** (`λ = 1`, all `n ≥ 2`). -/
theorem recurrence_A395452 {n : ℕ} (hn : 2 ≤ n) :
    P_A395452 n =
      (Polynomial.C ((n - 1 : ℕ) : ℤ) + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) *
          P_A395452 (n - 1)
        + (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (P_A395452 (n - 1))
        - Polynomial.C (2 * ((n - 1 : ℕ) : ℤ)) * Polynomial.X * P_A395452 (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold P_A395452
  rw [P_param_recurrence 1 m]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  have h1 : ((m + 2 : ℤ) + 1) = ((m + 2 + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (2 * (1 : ℤ) * ((m + 1 : ℕ) : ℤ)) = 2 * ((m + 1 : ℕ) : ℤ) := by ring
  rw [h1, h2]


/-! ### Section 4: 4-Term Coefficient Recurrence, Nonnegativity, Boundary Values & Row Sums (`A053871`) -/


/-- Exact 4-term recurrence for `T_A395454 n k` (holds for ALL `n ≥ 2` and ALL `k ≥ 1`). -/
theorem T_A395454_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) :
    T_A395454 n k =
      ((n - 1 + k : ℕ) : ℤ) * T_A395454 (n - 1) k
        + ((n : ℤ) - (k : ℤ)) * T_A395454 (n - 1) (k - 1)
        + 2 * ((n - 1 : ℕ) : ℤ) * T_A395454 (n - 2) (k - 1) := by
  have hpoly := congrArg (fun p => p.coeff k) (recurrence_A395454 hn)
  rw [Polynomial.coeff_add, Polynomial.coeff_add, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
    coeff_eulerian_deriv, mul_assoc, Polynomial.coeff_C_mul] at hpoly
  have hX1 : (Polynomial.X * P_A395454 (n - 1)).coeff k = (P_A395454 (n - 1)).coeff (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp
  have hX2 : (Polynomial.X * P_A395454 (n - 2)).coeff k = (P_A395454 (n - 2)).coeff (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp
  rw [hX1, hX2, if_pos hk1] at hpoly
  simp only [P_A395454, coeff_P_param] at hpoly
  change T_A395454 n k = _ at hpoly
  rw [hpoly]
  have hc1 : ((n - 1 + k : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) + (k : ℤ) := by push_cast; ring
  have hc2 : ((n - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
  change _ = _
  unfold T_A395454
  rw [hc1]
  linarith [show ((n - 1 : ℕ) : ℤ) * T_param (-1) (n - 1) (k - 1) -
      ((k - 1 : ℕ) : ℤ) * T_param (-1) (n - 1) (k - 1) =
      ((n : ℤ) - (k : ℤ)) * T_param (-1) (n - 1) (k - 1) by rw [← sub_mul, hc2]]


lemma T_A395454_zero_zero : T_A395454 0 0 = 1 := by
  simp [T_A395454, T_param]


lemma T_A395454_one (k : ℕ) : T_A395454 1 k = 0 := by
  unfold T_A395454 T_param
  split_ifs with hk
  · interval_cases k <;> simp [Finset.sum_range_succ, E2]
  · rfl


/-- Boundary vanishing: `T_A395454 n 0 = 0` for all `n ≥ 1`. -/
theorem T_A395454_col0 {n : ℕ} (hn : 1 ≤ n) : T_A395454 n 0 = 0 := by
  unfold T_A395454 T_param
  rw [if_pos (Nat.zero_le n), Nat.sub_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  have h0 : E2 j n = 0 := by
    by_cases hjn : j = n
    · subst hjn; exact E2_eq_zero_of_ge hn (le_refl j)
    · exact E2_eq_zero_of_gt (by omega)
  rw [h0, mul_zero]


/-- Diagonal vanishing: `T_A395454 n n = 0` for all `n ≥ 1`. -/
theorem T_A395454_diag {n : ℕ} (hn : 1 ≤ n) : T_A395454 n n = 0 := by
  unfold T_A395454 T_param
  rw [if_pos (le_refl n), Nat.sub_self]
  have hE : ∀ j ∈ Finset.range (n + 1), E2 j 0 = 1 := by
    intro j _
    cases j <;> simp [E2]
  have hsum : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) * E2 j 0 =
      ∑ j ∈ Finset.range (n + 1), (1 : ℤ) ^ j * (-1 : ℤ) ^ (n - j) * (Nat.choose n j : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hE j hj]
    simp
  rw [hsum, ← add_pow (1 : ℤ) (-1 : ℤ) n]
  simp [show n ≠ 0 by omega]


/-- **Nonnegativity Theorem**: Every entry `T_A395454 n k` is nonnegative (despite its alternating
binomial sum definition). -/
theorem T_A395454_nonneg (n k : ℕ) : 0 ≤ T_A395454 n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 =>
      cases k with
      | zero => rw [T_A395454_zero_zero]; norm_num
      | succ k => simp [T_A395454, T_param]
    | 1 => rw [T_A395454_one]
    | n + 2 =>
      by_cases hk0 : k = 0
      · subst hk0; rw [T_A395454_col0 (by omega)]
      · by_cases hkn : k ≤ n + 2
        · rw [T_A395454_recurrence (by omega) (by omega)]
          have h1 : 0 ≤ T_A395454 (n + 1) k := ih (n + 1) (by omega) k
          have h2 : 0 ≤ T_A395454 (n + 1) (k - 1) := ih (n + 1) (by omega) (k - 1)
          have h3 : 0 ≤ T_A395454 n (k - 1) := ih n (by omega) (k - 1)
          have hc1 : (0 : ℤ) ≤ ((n + 2 - 1 + k : ℕ) : ℤ) := Nat.cast_nonneg _
          have hc2 : (0 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) - (k : ℤ) := by omega
          have hc3 : (0 : ℤ) ≤ 2 * ((n + 2 - 1 : ℕ) : ℤ) := by positivity
          have hs1 : n + 2 - 1 = n + 1 := by omega
          have hs2 : n + 2 - 2 = n := by omega
          rw [hs1, hs2]
          nlinarith
        · simp [T_A395454, T_param, hkn]


/-- First column closed form: `T_A395454 n 1 = n!` for all `n ≥ 2`. -/
theorem T_A395454_col1 {n : ℕ} (hn : 2 ≤ n) : T_A395454 n 1 = (Nat.factorial n : ℤ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp [T_A395454, T_param, Finset.sum_range_succ, E2, Nat.factorial]
      | succ m' =>
        rw [T_A395454_recurrence (by omega) (le_refl 1)]
        simp only [Nat.add_sub_cancel, Nat.sub_self, show m' + 3 - 2 = m' + 1 by omega]
        rw [T_A395454_col0 (by omega), T_A395454_col0 (by omega), ih (by omega)]
        conv_rhs => rw [Nat.factorial_succ]
        push_cast
        ring


/-- Subdiagonal closed form: `T_A395454 n (n - 1) = 2` for all `n ≥ 2`. -/
theorem T_A395454_subdiag {n : ℕ} (hn : 2 ≤ n) : T_A395454 n (n - 1) = 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp [T_A395454, T_param, Finset.sum_range_succ, E2]
      | succ m' =>
        rw [T_A395454_recurrence (by omega) (by omega)]
        have hs1 : m' + 3 - 1 = m' + 2 := by omega
        have hs2 : m' + 3 - 2 = m' + 1 := by omega
        have hs3 : m' + 2 - 1 = m' + 1 := by omega
        rw [hs1, hs2, hs3, T_A395454_diag (by omega)]
        have hgt : T_A395454 (m' + 1) (m' + 1) = 0 := T_A395454_diag (by omega)
        rw [hgt, ← hs3, ih (by omega)]
        push_cast
        ring


/-- [OEIS A053871](https://oeis.org/A053871): subfactorials of odd double factorials
(deranged matchings of `2n` elements). -/
def A053871 : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => 2 * ((n + 1 : ℕ) : ℤ) * (A053871 (n + 1) + A053871 n)


/-- Row sums of OEIS A395454 equal OEIS A053871 (`P_A395454 n` evaluated at `t = 1`). -/
theorem rowSum_A395454_eq_A053871 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T_A395454 n k = A053871 n := by
  have heval : ∀ m, Polynomial.eval 1 (P_A395454 m) = ∑ k ∈ Finset.range (m + 1), T_A395454 m k := by
    intro m
    unfold P_A395454 P_param
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    simp [T_A395454]
  rw [← heval n]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [heval, T_A395454_zero_zero, A053871]
    | 1 => simp [heval, T_A395454_one, A053871]
    | m + 2 =>
      have hrec := congrArg (Polynomial.eval 1) (recurrence_A395454 (n := m + 2) (by omega))
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, one_pow,
        sub_self, zero_mul, add_zero, mul_one] at hrec
      rw [hrec, ih (m + 1) (by omega), ih m (by omega), A053871]
      ring


end OEIS395454


#print axioms OEIS395454.A_rev_succ
#print axioms OEIS395454.P_param_recurrence
#print axioms OEIS395454.alexandersson_conjecture_A395454
#print axioms OEIS395454.recurrence_A395452
#print axioms OEIS395454.T_A395454_recurrence
#print axioms OEIS395454.T_A395454_nonneg
#print axioms OEIS395454.T_A395454_col1
#print axioms OEIS395454.T_A395454_subdiag
#print axioms OEIS395454.rowSum_A395454_eq_A053871