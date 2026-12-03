/-
Copyright 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

@[expose] public section

/-!
# OEIS A383410 — Closed-Form Solution and Resolution of Kurkov's Conjecture

This file resolves Mikhail Kurkov's April 26, 2025 open conjecture on
[OEIS A383410](https://oeis.org/A383410): for the square array defined by
`A(0, k) = 1` and
`A(n, k) = ∑_{i=0}^{n-1} ∑_{j=0}^{k+1} C(n-1, i) * C(k+1, j) * A(i, j)` (`n ≥ 1`),
the zero-th column equals [OEIS A005649](https://oeis.org/A005649), whose
exponential generating function is `(2 - exp x)⁻¹ ^ 2`.

We prove a more general parametric theorem for any `r : ℕ` with initial row
`A_gen r 0 k = r ^ k`:
1. `A_gen_eq_closed_form`: for all `r, n, k : ℕ`,
   `A_gen r n k = ∑ m ∈ Finset.range (n + 1), (m + r).choose r * m! * S(n, m) * (m + r)^k`,
   where `S(n, m)` is the Stirling number of the second kind.
2. `egfCol0_mul_two_sub_exp_pow`: the exponential generating function
   `E_r(x) = ∑_{n ≥ 0} (A_gen r n 0 / n!) x^n ∈ ℚ[[x]]` satisfies
   `E_r(x) * (2 - PowerSeries.exp ℚ)^(r + 1) = 1`.
3. `conjecture_kurkov_a383410_egf` & `conjecture_kurkov_a383410_col0`:
   specializing `r = 1` resolves Kurkov's conjecture on OEIS A383410.
-/

namespace OEIS383410

open scoped BigOperators
open Finset PowerSeries

/-! ### Section 1: Stirling Numbers of the Second Kind -/

/-- Stirling numbers of the second kind `S(n, m)` (OEIS A008277). -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => (m + 1) * stirling2 n (m + 1) + stirling2 n m

@[simp] lemma stirling2_zero_zero : stirling2 0 0 = 1 := rfl
@[simp] lemma stirling2_zero_succ (m : ℕ) : stirling2 0 (m + 1) = 0 := rfl
@[simp] lemma stirling2_succ_zero (n : ℕ) : stirling2 (n + 1) 0 = 0 := rfl

lemma stirling2_succ_succ (n m : ℕ) :
    stirling2 (n + 1) (m + 1) = (m + 1) * stirling2 n (m + 1) + stirling2 n m := rfl

lemma stirling2_eq_zero_of_lt : ∀ {n m : ℕ}, n < m → stirling2 n m = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, h => by
      have h1 : n < m + 1 := by omega
      have h2 : n < m := by omega
      simp [stirling2_succ_succ, stirling2_eq_zero_of_lt h1, stirling2_eq_zero_of_lt h2]

/-- Binomial identity for Stirling numbers of the second kind:
`∑_{i=0}^{n} C(n, i) * S(i, m) = S(n + 1, m + 1)`. -/
lemma sum_choose_mul_stirling2 : ∀ (n m : ℕ),
    ∑ i ∈ range (n + 1), n.choose i * stirling2 i m = stirling2 (n + 1) (m + 1)
  | 0, m => by
      simp [stirling2_succ_succ]
  | n + 1, m => by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul]
      have hsplit :
          ∑ i ∈ range (n + 1), (n + 1).choose (i + 1) * stirling2 (i + 1) m =
          ∑ i ∈ range (n + 1), n.choose i * stirling2 (i + 1) m +
          ∑ i ∈ range (n + 1), n.choose (i + 1) * stirling2 (i + 1) m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ, add_mul]
      rw [hsplit]
      have htail :
          ∑ i ∈ range (n + 1), n.choose (i + 1) * stirling2 (i + 1) m + stirling2 0 m =
          ∑ i ∈ range (n + 1), n.choose i * stirling2 i m := by
        have h1 : ∑ i ∈ range (n + 1), n.choose i * stirling2 i m =
            ∑ i ∈ range n, n.choose (i + 1) * stirling2 (i + 1) m + stirling2 0 m := by
          rw [Finset.sum_range_succ']
          simp
        rw [h1, Finset.sum_range_succ]
        simp
      have hrearr :
          (∑ i ∈ range (n + 1), n.choose i * stirling2 (i + 1) m +
            ∑ i ∈ range (n + 1), n.choose (i + 1) * stirling2 (i + 1) m) + stirling2 0 m =
          ∑ i ∈ range (n + 1), n.choose i * stirling2 (i + 1) m +
            ∑ i ∈ range (n + 1), n.choose i * stirling2 i m := by
        rw [add_assoc, htail]
      rw [hrearr, sum_choose_mul_stirling2 n m]
      cases m with
      | zero =>
          have hz : ∑ i ∈ range (n + 1), n.choose i * stirling2 (i + 1) 0 = 0 := by
            simp
          rw [hz, zero_add, stirling2_succ_succ (n + 1) 0]
          simp
      | succ k =>
          have hstep :
              ∑ i ∈ range (n + 1), n.choose i * stirling2 (i + 1) (k + 1) =
              (k + 1) * stirling2 (n + 1) (k + 2) + stirling2 (n + 1) (k + 1) := by
            have h2 :
                ∑ i ∈ range (n + 1), n.choose i * stirling2 (i + 1) (k + 1) =
                (k + 1) * (∑ i ∈ range (n + 1), n.choose i * stirling2 i (k + 1)) +
                ∑ i ∈ range (n + 1), n.choose i * stirling2 i k := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [stirling2_succ_succ]
              ring
            rw [h2, sum_choose_mul_stirling2 n (k + 1), sum_choose_mul_stirling2 n k]
          rw [hstep, stirling2_succ_succ (n + 1) (k + 1)]
          ring

/-- Companion binomial identity:
`∑_{i=0}^{n-1} C(n, i) * S(i, m) = (m + 1) * S(n, m + 1)`. -/
lemma sum_choose_mul_stirling2_pred : ∀ (n m : ℕ),
    ∑ i ∈ range n, n.choose i * stirling2 i m = (m + 1) * stirling2 n (m + 1)
  | 0, m => by simp
  | n + 1, m => by
      have hfull := sum_choose_mul_stirling2 n m
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul]
      have hsplit :
          ∑ i ∈ range n, (n + 1).choose (i + 1) * stirling2 (i + 1) m =
          ∑ i ∈ range n, n.choose i * stirling2 (i + 1) m +
          ∑ i ∈ range n, n.choose (i + 1) * stirling2 (i + 1) m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ, add_mul]
      rw [hsplit]
      have htail :
          ∑ i ∈ range n, n.choose (i + 1) * stirling2 (i + 1) m + stirling2 0 m =
          ∑ i ∈ range (n + 1), n.choose i * stirling2 i m := by
        rw [Finset.sum_range_succ']
        simp
      have hrearr :
          (∑ i ∈ range n, n.choose i * stirling2 (i + 1) m +
            ∑ i ∈ range n, n.choose (i + 1) * stirling2 (i + 1) m) + stirling2 0 m =
          ∑ i ∈ range n, n.choose i * stirling2 (i + 1) m +
            ∑ i ∈ range (n + 1), n.choose i * stirling2 i m := by
        rw [add_assoc, htail]
      rw [hrearr, hfull]
      cases m with
      | zero =>
          have hz : ∑ i ∈ range n, n.choose i * stirling2 (i + 1) 0 = 0 := by simp
          rw [hz, zero_add]
          simp
      | succ k =>
          have hstep :
              ∑ i ∈ range n, n.choose i * stirling2 (i + 1) (k + 1) =
              (k + 1) * ((k + 2) * stirling2 n (k + 2)) + (k + 1) * stirling2 n (k + 1) := by
            have h2 :
                ∑ i ∈ range n, n.choose i * stirling2 (i + 1) (k + 1) =
                (k + 1) * (∑ i ∈ range n, n.choose i * stirling2 i (k + 1)) +
                ∑ i ∈ range n, n.choose i * stirling2 i k := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [stirling2_succ_succ]
              ring
            rw [h2, sum_choose_mul_stirling2_pred n (k + 1), sum_choose_mul_stirling2_pred n k]
          rw [hstep, stirling2_succ_succ n (k + 1)]
          ring

/-! ### Section 2: Parametric Array `A_gen r` and Its Exact Closed Form -/

/-- Parametric generalization of OEIS A383410 with initial row `A_gen r 0 k = r ^ k`.
For `r = 1`, `A_gen 1 n k` is the array of OEIS A383410. -/
def A_gen (r : ℕ) : ℕ → ℕ → ℕ
  | 0, k => r ^ k
  | n + 1, k =>
      ∑ i ∈ (range (n + 1)).attach, ∑ j ∈ range (k + 2),
        n.choose i.1 * (k + 1).choose j * A_gen r i.1 j
termination_by n _ => n
decreasing_by
  exact Finset.mem_range.mp i.2

@[simp] lemma A_gen_zero (r k : ℕ) : A_gen r 0 k = r ^ k := by
  rw [A_gen]

lemma A_gen_succ (r n k : ℕ) :
    A_gen r (n + 1) k =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 2),
        n.choose i * (k + 1).choose j * A_gen r i j := by
  rw [A_gen]
  exact Finset.sum_attach (range (n + 1))
    (fun i => ∑ j ∈ range (k + 2), n.choose i * (k + 1).choose j * A_gen r i j)

/-- The OEIS A383410 square array `A(n, k)` (`r = 1`). -/
def A383410 (n k : ℕ) : ℕ := A_gen 1 n k

private lemma choose_mul_fact_succ (m r : ℕ) :
    (m + r).choose r * m.factorial * (m + r + 1) = (m + 1 + r).choose r * (m + 1).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r (m + 1))
  have hsub1 : m + r - r = m := Nat.add_sub_cancel m r
  have hsub2 : m + 1 + r - r = m + 1 := Nat.add_sub_cancel (m + 1) r
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfact : (m + 1 + r).factorial = (m + r + 1) * (m + r).factorial := by
    have : m + 1 + r = (m + r) + 1 := by omega
    rw [this, Nat.factorial_succ]
  have hmul : (m + r).choose r * m.factorial * (m + r + 1) * r.factorial =
      (m + 1 + r).choose r * (m + 1).factorial * r.factorial := by
    calc
      (m + r).choose r * m.factorial * (m + r + 1) * r.factorial
          = (m + r + 1) * ((m + r).choose r * r.factorial * m.factorial) := by ring
      _ = (m + r + 1) * (m + r).factorial := by rw [h1]
      _ = (m + 1 + r).factorial := hfact.symm
      _ = (m + 1 + r).choose r * r.factorial * (m + 1).factorial := h2.symm
      _ = (m + 1 + r).choose r * (m + 1).factorial * r.factorial := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r) hmul

/-- **Main Theorem 1 (Exact Closed Form)**:
For all `r, n, k : ℕ`,
`A_gen r n k = ∑_{m=0}^{n} C(m + r, r) * m! * S(n, m) * (m + r)^k`. -/
theorem A_gen_eq_closed_form (r : ℕ) (n : ℕ) : ∀ (k : ℕ),
    A_gen r n k =
      ∑ m ∈ range (n + 1), (m + r).choose r * m.factorial * stirling2 n m * (m + r) ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
        simp
    | succ n =>
        rw [A_gen_succ]
        have h_ih : ∀ i ∈ range (n + 1), ∀ j ∈ range (k + 2),
            A_gen r i j =
              ∑ m ∈ range (n + 1),
                (m + r).choose r * m.factorial * stirling2 i m * (m + r) ^ j := by
          intro i hi j _
          have hilt : i < n + 1 := Finset.mem_range.mp hi
          rw [ih i hilt j]
          have hle : i + 1 ≤ n + 1 := Nat.succ_le_of_lt hilt
          refine Finset.sum_subset (Finset.range_mono hle) ?_
          intro m _ hnot
          have hlt : i < m := by
            rw [Finset.mem_range] at hnot
            omega
          simp [stirling2_eq_zero_of_lt hlt]
        calc
          ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 2),
              n.choose i * (k + 1).choose j * A_gen r i j
              = ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 2),
                  ∑ m ∈ range (n + 1),
                    n.choose i * (k + 1).choose j *
                      ((m + r).choose r * m.factorial * stirling2 i m * (m + r) ^ j) := by
                refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
                rw [h_ih i hi j hj, Finset.mul_sum]
          _ = ∑ m ∈ range (n + 1),
                (m + r).choose r * m.factorial *
                  (∑ i ∈ range (n + 1), n.choose i * stirling2 i m) *
                  (∑ j ∈ range (k + 2), (k + 1).choose j * (m + r) ^ j) := by
                conv_lhs =>
                  arg 2; ext i
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ => ?_
                conv_rhs => arg 1; rw [Finset.mul_sum]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
          _ = ∑ m ∈ range (n + 1),
                (m + r).choose r * m.factorial *
                  stirling2 (n + 1) (m + 1) * (m + r + 1) ^ (k + 1) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [sum_choose_mul_stirling2 n m]
                have hbin : ∑ j ∈ range (k + 2), (k + 1).choose j * (m + r) ^ j =
                    (m + r + 1) ^ (k + 1) := by
                  have h := add_pow (m + r) 1 (k + 1)
                  simpa [mul_comm] using h.symm
                rw [hbin]
          _ = ∑ m ∈ range (n + 1),
                (m + 1 + r).choose r * (m + 1).factorial *
                  stirling2 (n + 1) (m + 1) * (m + 1 + r) ^ k := by
                refine Finset.sum_congr rfl fun m _ => ?_
                have hpow : (m + r + 1) ^ (k + 1) = (m + r + 1) * (m + 1 + r) ^ k := by
                  rw [pow_succ', add_right_comm m r 1]
                rw [hpow]
                have hcf := choose_mul_fact_succ m r
                calc
                  (m + r).choose r * m.factorial * stirling2 (n + 1) (m + 1) *
                      ((m + r + 1) * (m + 1 + r) ^ k)
                      = ((m + r).choose r * m.factorial * (m + r + 1)) *
                          stirling2 (n + 1) (m + 1) * (m + 1 + r) ^ k := by ring
                  _ = (m + 1 + r).choose r * (m + 1).factorial *
                          stirling2 (n + 1) (m + 1) * (m + 1 + r) ^ k := by rw [hcf]
          _ = ∑ m ∈ range (n + 2),
                (m + r).choose r * m.factorial * stirling2 (n + 1) m * (m + r) ^ k := by
                symm
                rw [Finset.sum_range_succ']
                simp

/-- Corollary for OEIS A383410 (`r = 1`):
`A383410(n, k) = ∑_{m=0}^{n} (m + 1)! * S(n, m) * (m + 1)^k`. -/
theorem A383410_closed_form (n k : ℕ) :
    A383410 n k = ∑ m ∈ range (n + 1), (m + 1).factorial * stirling2 n m * (m + 1) ^ k := by
  unfold A383410
  rw [A_gen_eq_closed_form 1 n k]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (m + 1).choose 1 * m.factorial = (m + 1).factorial := by
    rw [Nat.choose_one_right, Nat.factorial_succ]
  rw [h]

/-! ### Section 3: Exponential Generating Function Identity in `PowerSeries ℚ` -/

/-- The formal series `u(x) = exp(x) - 1 ∈ ℚ[[x]]`. -/
noncomputable def uSeries : PowerSeries ℚ := PowerSeries.exp ℚ - 1

private lemma coeff_uSeries (n : ℕ) :
    PowerSeries.coeff n uSeries = if n = 0 then 0 else ((n.factorial : ℚ))⁻¹ := by
  unfold uSeries
  rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ k => simp

/-- Coefficient formula for `(exp(x) - 1)^m`:
`[x^n] (exp(x) - 1)^m = m! * S(n, m) / n!`. -/
theorem coeff_uSeries_pow : ∀ (m n : ℕ),
    PowerSeries.coeff n (uSeries ^ m) =
      (m.factorial * stirling2 n m : ℚ) / (n.factorial : ℚ)
  | 0, n => by
      rw [pow_zero, PowerSeries.coeff_one]
      cases n with
      | zero => simp
      | succ k => simp
  | m + 1, n => by
      rw [pow_succ, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (uSeries ^ m) * PowerSeries.coeff j uSeries) n]
      rw [Finset.sum_range_succ]
      have h0 : PowerSeries.coeff (n - n) uSeries = 0 := by simp [coeff_uSeries]
      rw [h0, mul_zero, add_zero]
      have hterm : ∀ i ∈ range n,
          PowerSeries.coeff i (uSeries ^ m) * PowerSeries.coeff (n - i) uSeries =
          (m.factorial : ℚ) / (n.factorial : ℚ) * (n.choose i * stirling2 i m : ℚ) := by
        intro i hi
        have hlt : i < n := Finset.mem_range.mp hi
        have hne : n - i ≠ 0 := by omega
        rw [coeff_uSeries_pow m i, coeff_uSeries (n - i), if_neg hne]
        have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
            (n.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hlt)
        have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hsf : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
        have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hif, hsf, hnf]
        rw [← hch]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : (∑ i ∈ range n, (n.choose i * stirling2 i m : ℚ)) =
          ((m + 1) * stirling2 n (m + 1) : ℚ) := by
        exact_mod_cast sum_choose_mul_stirling2_pred n m
      rw [hsum, Nat.factorial_succ]
      push_cast
      ring

/-- Exponential generating function of the zero-th column `A_gen r n 0`:
`E_r(x) = ∑_{n ≥ 0} (A_gen r n 0 / n!) x^n ∈ ℚ[[x]]`. -/
noncomputable def egfCol0 (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (A_gen r n 0 : ℚ) / (n.factorial : ℚ)

private lemma coeff_egfCol0_eq_sum_uSeries_pow (r n : ℕ) :
    PowerSeries.coeff n (egfCol0 r) =
      ∑ m ∈ range (n + 1), ((m + r).choose r : ℚ) * PowerSeries.coeff n (uSeries ^ m) := by
  unfold egfCol0
  rw [PowerSeries.coeff_mk, A_gen_eq_closed_form r n 0]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_uSeries_pow m n]
  ring

private lemma coeff_egfCol0_mul_uSeries (r n : ℕ) :
    PowerSeries.coeff n (egfCol0 r * uSeries) =
      ∑ m ∈ range n, ((m + r).choose r : ℚ) * PowerSeries.coeff n (uSeries ^ (m + 1)) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (egfCol0 r) * PowerSeries.coeff j uSeries) n,
    Finset.sum_range_succ]
  have h0 : PowerSeries.coeff (n - n) uSeries = 0 := by simp [coeff_uSeries]
  rw [h0, mul_zero, add_zero]
  have hinner : ∀ i ∈ range n,
      PowerSeries.coeff i (egfCol0 r) * PowerSeries.coeff (n - i) uSeries =
      ∑ m ∈ range n,
        ((m + r).choose r : ℚ) *
          (PowerSeries.coeff i (uSeries ^ m) * PowerSeries.coeff (n - i) uSeries) := by
    intro i hi
    rw [coeff_egfCol0_eq_sum_uSeries_pow r i, Finset.sum_mul]
    have hle : i + 1 ≤ n := Finset.mem_range.mp hi
    rw [Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun m _ => by ring
    · intro m _ hnot
      have hlt : i < m := by
        rw [Finset.mem_range] at hnot
        omega
      rw [coeff_uSeries_pow m i, stirling2_eq_zero_of_lt hlt]
      simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (uSeries ^ m) * PowerSeries.coeff j uSeries) n,
    Finset.sum_range_succ]
  simp [coeff_uSeries]

private lemma egfCol0_zero_mul : egfCol0 0 * (2 - PowerSeries.exp ℚ) = 1 := by
  have h2 : (2 : PowerSeries ℚ) - PowerSeries.exp ℚ = 1 - uSeries := by
    unfold uSeries; ring
  rw [h2, mul_sub, mul_one]
  ext n
  rw [map_sub, coeff_egfCol0_eq_sum_uSeries_pow 0 n, coeff_egfCol0_mul_uSeries 0 n,
    Finset.sum_range_succ']
  simp

private lemma egfCol0_succ_mul (r : ℕ) :
    egfCol0 (r + 1) * (2 - PowerSeries.exp ℚ) = egfCol0 r := by
  have h2 : (2 : PowerSeries ℚ) - PowerSeries.exp ℚ = 1 - uSeries := by
    unfold uSeries; ring
  rw [h2, mul_sub, mul_one]
  ext n
  rw [map_sub, coeff_egfCol0_eq_sum_uSeries_pow (r + 1) n,
    coeff_egfCol0_mul_uSeries (r + 1) n, coeff_egfCol0_eq_sum_uSeries_pow r n]
  rw [Finset.sum_range_succ' (fun m => ((m + (r + 1)).choose (r + 1) : ℚ) *
      PowerSeries.coeff n (uSeries ^ m)) n]
  rw [Finset.sum_range_succ' (fun m => ((m + r).choose r : ℚ) *
      PowerSeries.coeff n (uSeries ^ m)) n]
  have hsub :
      (∑ m ∈ range n, (((m + 1) + (r + 1)).choose (r + 1) : ℚ) *
        PowerSeries.coeff n (uSeries ^ (m + 1)) +
        ((0 + (r + 1)).choose (r + 1) : ℚ) * PowerSeries.coeff n (uSeries ^ 0)) -
      ∑ m ∈ range n, ((m + (r + 1)).choose (r + 1) : ℚ) *
        PowerSeries.coeff n (uSeries ^ (m + 1)) =
      ∑ m ∈ range n, (((m + 1) + r).choose r : ℚ) *
        PowerSeries.coeff n (uSeries ^ (m + 1)) +
        ((0 + r).choose r : ℚ) * PowerSeries.coeff n (uSeries ^ 0) := by
    have hconst : ((0 + (r + 1)).choose (r + 1) : ℚ) = ((0 + r).choose r : ℚ) := by simp
    rw [hconst, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpas : ((m + 1) + (r + 1)).choose (r + 1) =
        (m + (r + 1)).choose (r + 1) + ((m + 1) + r).choose r := by
      have heq1 : (m + 1) + (r + 1) = (m + r + 1) + 1 := by omega
      have heq2 : m + (r + 1) = m + r + 1 := by omega
      have heq3 : (m + 1) + r = m + r + 1 := by omega
      rw [heq1, heq2, heq3, Nat.choose_succ_succ, add_comm]
    have hpasQ : (((m + 1) + (r + 1)).choose (r + 1) : ℚ) =
        ((m + (r + 1)).choose (r + 1) : ℚ) + (((m + 1) + r).choose r : ℚ) := by
      exact_mod_cast hpas
    rw [hpasQ]
    ring
  exact hsub

/-- **Main Theorem 2 (General EGF Identity)**:
For every `r : ℕ`, the exponential generating function of `n ↦ A_gen r n 0` satisfies
`egfCol0 r * (2 - exp x)^(r + 1) = 1` in `ℚ[[x]]`. -/
theorem egfCol0_mul_two_sub_exp_pow : ∀ (r : ℕ),
    egfCol0 r * (2 - PowerSeries.exp ℚ) ^ (r + 1) = 1
  | 0 => by
      simpa using egfCol0_zero_mul
  | r + 1 => by
      calc
        egfCol0 (r + 1) * (2 - PowerSeries.exp ℚ) ^ (r + 2)
            = (egfCol0 (r + 1) * (2 - PowerSeries.exp ℚ)) * (2 - PowerSeries.exp ℚ) ^ (r + 1) := by
              rw [pow_succ', mul_assoc]
        _ = egfCol0 r * (2 - PowerSeries.exp ℚ) ^ (r + 1) := by
              rw [egfCol0_succ_mul r]
        _ = 1 := egfCol0_mul_two_sub_exp_pow r

/-! ### Section 4: Resolution of Kurkov's Conjecture on OEIS A383410 -/

/-- **Main Theorem 3 (Resolution of Kurkov's Conjecture on OEIS A383410)**:
The exponential generating function of the zero-th column `n ↦ A383410 n 0`
satisfies `(∑_{n ≥ 0} (A383410 n 0 / n!) x^n) * (2 - exp x)^2 = 1` in `ℚ[[x]]`,
matching the defining e.g.f. `(2 - exp x)^(-2)` of OEIS A005649. -/
theorem conjecture_kurkov_a383410_egf :
    (PowerSeries.mk fun n => (A383410 n 0 : ℚ) / (n.factorial : ℚ)) *
      (2 - PowerSeries.exp ℚ) ^ 2 = 1 := by
  exact egfCol0_mul_two_sub_exp_pow 1

/-- Explicit Stirling-number formula for the zero-th column of OEIS A383410,
matching OEIS A005649 (`a(n) = ∑_{m=0}^{n} (m + 1)! * S(n, m)`). -/
theorem conjecture_kurkov_a383410_col0 (n : ℕ) :
    A383410 n 0 = ∑ m ∈ range (n + 1), (m + 1).factorial * stirling2 n m := by
  simpa using A383410_closed_form n 0

/-- Exact evaluation of the initial terms of `A383410 n 0` (`n = 0..5`),
matching OEIS A005649 (`1, 2, 8, 44, 308, 2612`). -/
theorem a383410_col0_initial :
    A383410 0 0 = 1 ∧ A383410 1 0 = 2 ∧ A383410 2 0 = 8 ∧
    A383410 3 0 = 44 ∧ A383410 4 0 = 308 ∧ A383410 5 0 = 2612 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [conjecture_kurkov_a383410_col0]
    decide

end OEIS383410
