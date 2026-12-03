module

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


public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section



/-!
# OEIS A376586: Resolution of All Five Open Conjectures of Mikhail Kurkov


This file formalizes and proves all five open conjectures stated in
[OEIS A376586](https://oeis.org/A376586) (Mikhail Kurkov, Sep 29, 2024).


## Main Results
1. `G_recurrence` & `kernelSeries_mul_GSeries`: Master unrolled linear recurrence and bivariate
   generating function identity in `ℤ[z]⟦X⟧`:
   `G(x, z) = (1 - ∑_{r ≥ 1} stepSign r * z^(stepExp r) * x^r)⁻¹`.
2. `T_col0_eq_fib` (Conjecture 2): `T n 0 = Nat.fib (n + 1)` (OEIS A000045).
3. `T_col1_eq_zero` (Conjecture 3): `T n 1 = 0` for all `n`.
4. `antidiag_sum_eq_partition_card` (Conjecture 1):
   `∑ k ∈ Finset.range (n + 1), T (n - k) k = Fintype.card (Nat.Partition n)` (OEIS A000041).
5. `columnSeries_rational` (Conjecture 4): For every `k : ℕ`, there exists `Q : Polynomial ℤ`
   with `Q.natDegree ≤ k + 2 * (k / 2)` such that
   `(1 - X - X^2)^(k / 2 + 1) * columnSeries k = Q`.
6. `A084610_recurrence` (Conjecture 5): For every `k : ℕ` and every `n ≥ k`, with `m = k / 2 + 1`,
   `∑ j ∈ Finset.range (2 * m + 1), A084610 m j * T (n + j) k = 0`.
-/


namespace OEIS376586


open Finset PowerSeries
open scoped PowerSeries.WithPiTopology


/-! ### Section 1: Exact OEIS A376586 Definitions -/


/-- Piecewise parity-dependent exponent function: `f (2m + 1) = m`, `f (2m) = 2m`. -/
def f (m : ℕ) : ℕ :=
  if m % 2 = 1 then (m - 1) / 2 else m


@[simp]
lemma f_zero : f 0 = 0 := rfl


@[simp]
lemma f_one : f 1 = 0 := rfl


@[simp]
lemma f_two_mul (n : ℕ) : f (2 * n) = 2 * n := by
  unfold f
  have h : (2 * n) % 2 = 0 := by omega
  simp [h]


@[simp]
lemma f_two_mul_add_one (n : ℕ) : f (2 * n + 1) = n := by
  unfold f
  have h : (2 * n + 1) % 2 = 1 := by omega
  simp [h]


lemma one_le_f_of_two_le {m : ℕ} (hm : 2 ≤ m) : 1 ≤ f m := by
  unfold f
  split_ifs <;> omega


/-- Auxiliary polynomials `P(n, k) ∈ ℤ[z]` from OEIS A376586. -/
noncomputable def P (n k : ℕ) : Polynomial ℤ :=
  match k with
  | 0 => 1
  | k + 1 =>
    if _ : k + 1 ≤ n then
      (-1 : Polynomial ℤ) ^ (n - (k + 1)) * Polynomial.X ^ f (n - k) * P n k + P k k
    else
      0
termination_by (n, k)


@[simp]
lemma P_zero (n : ℕ) : P n 0 = 1 := by
  rw [P]


lemma P_succ_of_le {n k : ℕ} (hk : k + 1 ≤ n) :
    P n (k + 1) = (-1 : Polynomial ℤ) ^ (n - (k + 1)) * Polynomial.X ^ f (n - k) * P n k + P k k := by
  rw [P]
  simp [hk]


lemma P_succ_of_gt {n k : ℕ} (hk : ¬ k + 1 ≤ n) : P n (k + 1) = 0 := by
  rw [P]
  simp [hk]


/-- Row polynomials of OEIS A376586: `G 0 = 1`, `G (n + 1) = P n n`. -/
noncomputable def G : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => P n n


/-- The `(n, k)`-th entry of OEIS A376586. -/
noncomputable def T (n k : ℕ) : ℤ := (G n).coeff k


@[simp]
lemma G_zero : G 0 = 1 := rfl


@[simp]
lemma T_zero_zero : T 0 0 = 1 := by
  simp [T, G]


@[simp]
lemma T_zero_succ (k : ℕ) : T 0 (k + 1) = 0 := by
  simp [T, G, Polynomial.coeff_one]


/-! ### Section 2: Step Signs, Cumulative Exponents, and Pentagonal Identification -/


/-- Cumulative sign `σ_r`: `+1, +1, -1, -1, +1, +1, ...` for `r = 1, 2, 3, 4, 5, 6, ...`. -/
def stepSign : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | r + 2 => (-1 : ℤ) ^ r * stepSign (r + 1)


/-- Cumulative exponent `e_r = ∑_{m=1}^{r-1} f(m)` for `r ≥ 1`. -/
def stepExp : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | r + 2 => stepExp (r + 1) + f (r + 1)


@[simp] lemma stepSign_one : stepSign 1 = 1 := rfl
@[simp] lemma stepSign_two : stepSign 2 = 1 := by simp [stepSign]
@[simp] lemma stepSign_three : stepSign 3 = -1 := by norm_num [stepSign]


@[simp] lemma stepExp_one : stepExp 1 = 0 := rfl
@[simp] lemma stepExp_two : stepExp 2 = 0 := by simp [stepExp]
@[simp] lemma stepExp_three : stepExp 3 = 2 := by simp [stepExp, f]


lemma stepSign_two_mul_add_one (m : ℕ) : stepSign (2 * m + 1) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp [stepSign]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, stepSign, stepSign, ih]
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have heven : (-1 : ℤ) ^ (2 * m) = 1 := by
      rw [pow_mul]; norm_num
    rw [hodd, heven]
    ring


lemma stepSign_two_mul_add_two (m : ℕ) : stepSign (2 * m + 2) = (-1 : ℤ) ^ m := by
  have h1 : 2 * m + 2 = (2 * m) + 2 := by omega
  rw [h1, stepSign, stepSign_two_mul_add_one]
  have heven : (-1 : ℤ) ^ (2 * m) = 1 := by
    rw [pow_mul]; norm_num
  rw [heven, one_mul]


lemma two_mul_stepExp_odd (m : ℕ) : 2 * stepExp (2 * m + 1) = m * (3 * m + 1) := by
  induction m with
  | zero => simp [stepExp]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, stepExp, stepExp]
    have hf1 : f (2 * m + 1) = m := f_two_mul_add_one m
    have hf2 : f (2 * m + 2) = 2 * (m + 1) := by
      have : 2 * m + 2 = 2 * (m + 1) := by omega
      rw [this, f_two_mul]
    rw [hf1, hf2]
    nlinarith


lemma two_mul_stepExp_even (m : ℕ) : 2 * stepExp (2 * m + 2) = 3 * m * (m + 1) := by
  rw [show 2 * m + 2 = (2 * m) + 2 by omega, stepExp, f_two_mul_add_one]
  have h := two_mul_stepExp_odd m
  nlinarith


lemma odd_add_stepExp_eq_pentagonal (m : ℕ) :
    (2 * m + 1) + stepExp (2 * m + 1) = pentagonal ((m : ℤ) + 1) := by
  have h1 := two_mul_stepExp_odd m
  have h2 := two_mul_natCast_pentagonal ((m : ℤ) + 1)
  zify at h1 ⊢
  linarith


lemma even_add_stepExp_eq_pentagonal (m : ℕ) :
    (2 * m + 2) + stepExp (2 * m + 2) = pentagonal (-((m : ℤ) + 1)) := by
  have h1 := two_mul_stepExp_even m
  have h2 := two_mul_natCast_pentagonal_neg ((m : ℤ) + 1)
  zify at h1 ⊢
  linarith


lemma stepExp_mono {a b : ℕ} (h : a ≤ b) : stepExp a ≤ stepExp b := by
  induction h with
  | refl => exact le_refl _
  | @step m hm ih =>
    cases m with
    | zero =>
      have : stepExp a ≤ 0 := by simpa [stepExp] using ih
      omega
    | succ k =>
      change stepExp a ≤ stepExp (k + 2)
      rw [stepExp]
      omega


lemma two_le_stepExp_of_three_le {r : ℕ} (hr : 3 ≤ r) : 2 ≤ stepExp r := by
  calc 2 = stepExp 3 := stepExp_three.symm
    _ ≤ stepExp r := stepExp_mono hr


lemma sub_two_le_stepExp {r : ℕ} (hr : 3 ≤ r) : r - 2 ≤ stepExp r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h3 : r = 2
    · subst h3; simp [stepExp_three]
    · have hr3 : 3 ≤ r := by omega
      have ih' := ih hr3
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      change (k + 2) + 1 - 2 ≤ stepExp (k + 3)
      rw [stepExp]
      have h1 : k + 1 + 1 = k + 2 := by omega
      rw [h1]
      have hf : 1 ≤ f (k + 2) := one_le_f_of_two_le (by omega)
      omega


/-! ### Section 3: Unrolling `P(n, n)` and Master Bivariate Generating Function -/


/-- Unrolling `P n n` downward by `m` steps (`0 ≤ m ≤ n`). -/
lemma P_unroll (n : ℕ) : ∀ m ≤ n,
    P n n = (∑ r ∈ Finset.Icc 1 m,
        (stepSign r : Polynomial ℤ) * Polynomial.X ^ stepExp r * P (n - r) (n - r))
      + (stepSign (m + 1) : Polynomial ℤ) * Polynomial.X ^ stepExp (m + 1) * P n (n - m) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [stepSign, stepExp]
  | succ m ih =>
    intro hm
    have hm_le : m ≤ n := by omega
    rw [ih hm_le]
    have hpos : n - m = (n - (m + 1)) + 1 := by omega
    have hle : (n - (m + 1)) + 1 ≤ n := by omega
    have hP : P n (n - m) =
        (-1 : Polynomial ℤ) ^ m * Polynomial.X ^ f (m + 1) * P n (n - (m + 1))
          + P (n - (m + 1)) (n - (m + 1)) := by
      conv_lhs => rw [hpos]
      rw [P_succ_of_le hle]
      have hsub1 : n - ((n - (m + 1)) + 1) = m := by omega
      have hsub2 : n - (n - (m + 1)) = m + 1 := by omega
      rw [hsub1, hsub2]
    rw [hP, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hsign : (stepSign (m + 2) : Polynomial ℤ) =
        (-1 : Polynomial ℤ) ^ m * (stepSign (m + 1) : Polynomial ℤ) := by
      rw [stepSign]
      push_cast
      rfl
    have hexp : stepExp (m + 2) = stepExp (m + 1) + f (m + 1) := by
      rw [stepExp]
    rw [hsign, hexp, pow_add]
    ring


/-- **Master Linear Recurrence** for the row polynomials `G n` of OEIS A376586. -/
theorem G_recurrence {n : ℕ} (hn : 1 ≤ n) :
    G n = ∑ r ∈ Finset.Icc 1 n, (stepSign r : Polynomial ℤ) * Polynomial.X ^ stepExp r * G (n - r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change P m m = _
  rw [P_unroll m m (le_refl m), Nat.sub_self, P_zero, mul_one]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  simp only [Nat.sub_self, G_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  have hsub : m + 1 - r = (m - r) + 1 := by omega
  rw [hsub]
  rfl


/-- Bivariate generating function `G(x, z) = ∑_{n ≥ 0} G_n(z) x^n ∈ ℤ[z]⟦X⟧`. -/
noncomputable def GSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk G


/-- Bivariate kernel `K(x, z) = 1 - ∑_{r ≥ 1} σ_r z^{e_r} x^r ∈ ℤ[z]⟦X⟧`. -/
noncomputable def kernelSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun r =>
    if r = 0 then 1 else -((stepSign r : Polynomial ℤ) * Polynomial.X ^ stepExp r)


/-- **Master Bivariate Generating Function Theorem**: `K(x, z) · G(x, z) = 1` in `ℤ[z]⟦X⟧`. -/
theorem kernelSeries_mul_GSeries : kernelSeries * GSeries = 1 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => kernelSeries.coeff i * GSeries.coeff j) n]
  simp only [kernelSeries, GSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [G_zero]
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, one_mul, Nat.sub_zero]
    have hG := G_recurrence (n := m + 1) (by omega)
    rw [hG]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        (if k + 1 = 0 then (1 : Polynomial ℤ)
          else -((stepSign (k + 1) : Polynomial ℤ) * Polynomial.X ^ stepExp (k + 1))) *
          G (m + 1 - (k + 1)) =
        -(∑ r ∈ Finset.Icc 1 (m + 1),
          (stepSign r : Polynomial ℤ) * Polynomial.X ^ stepExp r * G (m + 1 - r)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, by rw [Finset.mem_range]; omega, by omega⟩
      · intro k _
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        ring
    rw [hsum, neg_add_cancel]


/-! ### Section 4: Coefficient Recurrence for `T(n, k)` -/


/-- Exact coefficient form of `G_recurrence`. -/
lemma T_recurrence {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    T n k = ∑ r ∈ Finset.Icc 1 n,
      if stepExp r ≤ k then stepSign r * T (n - r) (k - stepExp r) else 0 := by
  unfold T
  rw [G_recurrence hn, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_assoc, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow_mul']
  simp only [Int.cast_id]
  split_ifs <;> ring


/-! ### Section 5: Conjecture 2 (`T(n, 0) = A000045(n+1)`) and Conjecture 3 (`T(n, 1) = 0`) -/


/-- **Conjecture 2 of OEIS A376586**: `T(n, 0) = F_{n+1}` (OEIS A000045) for all `n ≥ 0`. -/
theorem T_col0_eq_fib (n : ℕ) : T n 0 = (Nat.fib (n + 1) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [T_zero_zero]
    | 1 =>
      rw [T_recurrence (by omega) 0]
      simp [stepExp_one, stepSign_one, T_zero_zero]
    | n + 2 =>
      rw [T_recurrence (by omega) 0]
      have hsplit : Finset.Icc 1 (n + 2) = {1, 2} ∪ Finset.Icc 3 (n + 2) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hsplit, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
        rw [Finset.mem_Icc] at hr2
        omega)]
      have hrest : ∑ r ∈ Finset.Icc 3 (n + 2),
          (if stepExp r ≤ 0 then stepSign r * T (n + 2 - r) (0 - stepExp r) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_Icc] at hr
        have h2 := two_le_stepExp_of_three_le hr.1
        have : ¬ stepExp r ≤ 0 := by omega
        simp [this]
      rw [hrest, add_zero]
      simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), stepExp_one, stepExp_two,
        stepSign_one, stepSign_two, le_refl, ↓reduceIte, one_mul, Nat.sub_zero]
      have h1 : n + 2 - 1 = n + 1 := by omega
      have h2 : n + 2 - 2 = n := by omega
      rw [h1, h2, ih (n + 1) (by omega), ih n (by omega)]
      conv_rhs => rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
      push_cast
      ring


/-- **Conjecture 3 of OEIS A376586**: `T(n, 1) = 0` for all `n ≥ 0`. -/
theorem T_col1_eq_zero (n : ℕ) : T n 1 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact T_zero_succ 0
    | succ m =>
      rw [T_recurrence (Nat.succ_pos m) 1]
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_Icc] at hr
      split_ifs with hle
      · have hr_le : r ≤ 2 := by
          by_contra h
          have h2 := two_le_stepExp_of_three_le (r := r) (by omega)
          omega
        have hexp : stepExp r = 0 := by
          rcases r with _ | _ | _ | r
          · omega
          · exact stepExp_one
          · exact stepExp_two
          · omega
        rw [hexp, Nat.sub_zero, ih (m + 1 - r) (by omega), mul_zero]
      · rfl


/-! ### Section 6: Conjecture 1 (Antidiagonal Sums Equal Integer Partitions `A000041`) -/


/-- The `n`-th antidiagonal sum of OEIS A376586. -/
noncomputable def diagSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), T (n - k) k


/-- Ordinary generating function of the antidiagonal sums. -/
noncomputable def diagSeries : PowerSeries ℤ :=
  PowerSeries.mk diagSum


/-- Generating function of integer partitions `p(n) = Fintype.card (Nat.Partition n)`. -/
noncomputable def partitionGenFun : PowerSeries ℤ :=
  Nat.Partition.genFun (fun _ _ => (1 : ℤ))


lemma coeff_partitionGenFun (n : ℕ) :
    partitionGenFun.coeff n = (Fintype.card (Nat.Partition n) : ℤ) := by
  simp [partitionGenFun, Nat.Partition.coeff_genFun]


/-- Helper: `(1 - X^(i+1)) * (1 + ∑' j, X^((i+1)*(j+1))) = 1` in `ℤ⟦X⟧` under discrete topology. -/
private lemma one_sub_X_pow_mul_geom [TopologicalSpace ℤ] [DiscreteTopology ℤ] (i : ℕ) :
    (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * (1 + ∑' j : ℕ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 1 := by
  have hsum : Summable (fun j : ℕ => (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) := by
    convert Nat.Partition.summable_genFun_term (R := ℤ) (fun _ _ => (1 : ℤ)) i using 1
    ext j
    simp
  ext n
  rw [one_sub_mul, mul_add, mul_one]
  simp only [one_smul, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have h1 : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff n =
      ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff n :=
    hsum.map_tsum _ (WithPiTopology.continuous_coeff ℤ n)
  have h2 : ((X : ℤ⟦X⟧) ^ (i + 1) * ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff n =
      if i + 1 ≤ n then
        ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff (n - (i + 1))
      else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · exact hsum.map_tsum _ (WithPiTopology.continuous_coeff ℤ (n - (i + 1)))
    · rfl
  rw [h1, h2]
  have htsum : ∀ m : ℕ, (∑' j : ℕ, ((X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff m) =
      if (i + 1) ∣ m ∧ 0 < m then 1 else 0 := by
    intro m
    split_ifs with hm
    · rcases hm with ⟨⟨q, hq⟩, hmpos⟩
      have hqpos : 1 ≤ q := by
        rcases q with _ | q <;> omega
      rw [tsum_eq_single (q - 1)]
      · rw [PowerSeries.coeff_X_pow]
        have : m = (i + 1) * (q - 1 + 1) := by
          rw [Nat.sub_add_cancel hqpos]; exact hq
        simp [this]
      · intro b hb
        rw [PowerSeries.coeff_X_pow]
        have hne : m ≠ (i + 1) * (b + 1) := by
          intro heq
          have : q = b + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (hq.symm.trans heq)
          omega
        simp [hne]
    · have hall : ∀ b : ℕ, ((X : ℤ⟦X⟧) ^ ((i + 1) * (b + 1))).coeff m = 0 := by
        intro b
        rw [PowerSeries.coeff_X_pow]
        have hne : m ≠ (i + 1) * (b + 1) := by
          intro heq
          apply hm
          exact ⟨⟨b + 1, heq⟩, by rw [heq]; positivity⟩
        simp [hne]
      simp [hall]
  rw [htsum n]
  by_cases h0 : n = 0
  · subst h0
    have hlt : ¬ i + 1 ≤ 0 := by omega
    simp [hlt]
  · by_cases hEq : n = i + 1
    · subst hEq
      rw [if_pos (le_refl _), Nat.sub_self, htsum 0]
      simp
    · by_cases hle : i + 1 ≤ n
      · rw [if_pos hle, htsum (n - (i + 1))]
        have hpos1 : 0 < n := by omega
        have hpos2 : 0 < n - (i + 1) := by omega
        have hdvd : (i + 1) ∣ n ↔ (i + 1) ∣ (n - (i + 1)) := by
          constructor
          · rintro ⟨q, hq⟩
            refine ⟨q - 1, ?_⟩
            rcases q with _ | q
            · omega
            · simp only [Nat.add_sub_cancel, mul_add, mul_one] at hq ⊢
              omega
          · rintro ⟨q, hq⟩
            refine ⟨q + 1, ?_⟩
            rw [mul_add, mul_one]
            omega
        by_cases hd : (i + 1) ∣ n
        · have hd2 : (i + 1) ∣ (n - (i + 1)) := hdvd.mp hd
          simp [h0, hEq, hpos1, hpos2, hd, hd2]
        · have hd2 : ¬ (i + 1) ∣ (n - (i + 1)) := fun h => hd (hdvd.mpr h)
          simp [h0, hEq, hd, hd2]
      · rw [if_neg hle]
        have hndvd : ¬ ((i + 1) ∣ n ∧ 0 < n) := by
          rintro ⟨⟨q, hq⟩, hpos⟩
          rcases q with _ | q
          · omega
          · have : i + 1 ≤ (i + 1) * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
            omega
        simp [h0, hEq, hndvd]


/-- Euler's Pentagonal Number Theorem × Partition Generating Function:
`pentagonalSeries ℤ * partitionGenFun = 1`. -/
theorem pentagonalSeries_mul_partitionGenFun :
    PowerSeries.pentagonalSeries ℤ * partitionGenFun = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 : HasProd (fun i : ℕ => (1 - (X : ℤ⟦X⟧) ^ (i + 1))) (PowerSeries.pentagonalSeries ℤ) :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1)))
      partitionGenFun :=
    Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hprod := h1.mul h2
  have hfun : (fun i : ℕ => (1 - (X : ℤ⟦X⟧) ^ (i + 1)) *
      (1 + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1)))) = fun _ => (1 : ℤ⟦X⟧) := by
    funext i
    exact one_sub_X_pow_mul_geom i
  rw [hfun] at hprod
  exact hprod.unique hasProd_one


/-- Bijection between `r ≥ 1` and nonzero pentagonal indices `k ≠ 0`. -/
private def rToPentIdx (r : ℕ) : ℤ :=
  if r % 2 = 1 then ((r / 2 : ℕ) : ℤ) + 1 else -((r / 2 : ℕ) : ℤ)


private lemma negOnePow_nat (m : ℕ) : ((m : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_add, Int.negOnePow_one]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, ih, pow_succ]


private lemma r_add_stepExp_eq_pentagonal {r : ℕ} (hr : 1 ≤ r) :
    r + stepExp r = pentagonal (rToPentIdx r) := by
  unfold rToPentIdx
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
    have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    exact odd_add_stepExp_eq_pentagonal m
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 2 := ⟨r / 2 - 1, by omega⟩
    have hm : (2 * m + 2) / 2 = m + 1 := by omega
    rw [hm]
    push_cast
    exact even_add_stepExp_eq_pentagonal m


private lemma stepSign_eq_neg_negOnePow {r : ℕ} (hr : 1 ≤ r) :
    stepSign r = -((rToPentIdx r).negOnePow : ℤ) := by
  unfold rToPentIdx
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
    have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm, stepSign_two_mul_add_one]
    have : (((m : ℤ) + 1).negOnePow : ℤ) = (-1 : ℤ) ^ (m + 1) := by
      rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, negOnePow_nat]
    rw [this, pow_succ]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 2 := ⟨r / 2 - 1, by omega⟩
    have hm : (2 * m + 2) / 2 = m + 1 := by omega
    rw [hm, stepSign_two_mul_add_two]
    have : ((-((m + 1 : ℕ) : ℤ)).negOnePow : ℤ) = (-1 : ℤ) ^ (m + 1) := by
      rw [Int.negOnePow_neg, negOnePow_nat]
    rw [this, pow_succ]
    ring


private lemma rToPentIdx_injective {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂)
    (heq : rToPentIdx r₁ = rToPentIdx r₂) : r₁ = r₂ := by
  unfold rToPentIdx at heq
  split_ifs at heq <;> omega


private lemma exists_r_of_pentagonal_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ rToPentIdx r = k := by
  by_cases hpos : 0 < k
  · refine ⟨2 * (k - 1).toNat + 1, by omega, ?_⟩
    unfold rToPentIdx
    have hmod : (2 * (k - 1).toNat + 1) % 2 = 1 := by omega
    have hdiv : (2 * (k - 1).toNat + 1) / 2 = (k - 1).toNat := by omega
    rw [if_pos hmod, hdiv]
    omega
  · refine ⟨2 * (-k).toNat, by omega, ?_⟩
    unfold rToPentIdx
    have hmod : ¬ (2 * (-k).toNat) % 2 = 1 := by omega
    have hdiv : (2 * (-k).toNat) / 2 = (-k).toNat := by omega
    rw [if_neg hmod, hdiv]
    omega


/-- Antidiagonal sums satisfy Euler's exact pentagonal recurrence. -/
theorem diagSum_pentagonal_recurrence {n : ℕ} (hn : 1 ≤ n) :
    diagSum n = ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r + stepExp r ≤ n),
      stepSign r * diagSum (n - (r + stepExp r)) := by
  unfold diagSum
  have hsplit : ∑ k ∈ Finset.range (n + 1), T (n - k) k =
      ∑ a ∈ Finset.Icc 1 n, T a (n - a) := by
    rw [Finset.sum_range_succ, Nat.sub_self]
    have h0 : T 0 n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact T_zero_succ m
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
    · intro a ha; rw [Finset.mem_Icc] at ha
      exact ⟨n - a, by rw [Finset.mem_range]; omega, by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk
      congr 1; omega
  rw [hsplit]
  have hsub : ∑ a ∈ Finset.Icc 1 n, T a (n - a) =
      ∑ a ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n,
        if r ≤ a ∧ stepExp r ≤ n - a then stepSign r * T (a - r) (n - a - stepExp r) else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [T_recurrence ha.1 (n - a)]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right ha.2)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      simp [hr.2]
    · intro r hr hnot
      rw [Finset.mem_Icc] at hr hnot
      have : ¬ r ≤ a := fun h => hnot ⟨hr.1, h⟩
      simp [this]
  rw [hsub, Finset.sum_comm]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun r => r + stepExp r ≤ n)]
  have hzero : ∑ r ∈ (Finset.Icc 1 n).filter (fun r => ¬ r + stepExp r ≤ n),
      ∑ a ∈ Finset.Icc 1 n,
        (if r ≤ a ∧ stepExp r ≤ n - a then stepSign r * T (a - r) (n - a - stepExp r) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_filter] at hr
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_Icc] at ha
    have : ¬ (r ≤ a ∧ stepExp r ≤ n - a) := by omega
    simp [this]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_filter, Finset.mem_Icc] at hr
  rw [Finset.mul_sum]
  have hfilt : ∑ a ∈ Finset.Icc 1 n,
      (if r ≤ a ∧ stepExp r ≤ n - a then stepSign r * T (a - r) (n - a - stepExp r) else 0) =
      ∑ a ∈ Finset.Icc r (n - stepExp r), stepSign r * T (a - r) (n - a - stepExp r) := by
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]
  refine Finset.sum_bij (fun a _ => n - a - stepExp r) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
  · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
  · intro k hk; rw [Finset.mem_range] at hk
    refine ⟨n - stepExp r - k, by rw [Finset.mem_Icc]; omega, by omega⟩
  · intro a ha; rw [Finset.mem_Icc] at ha
    congr 2; omega


/-- `pentagonalSeries ℤ * diagSeries = 1` in `ℤ⟦X⟧`. -/
theorem pentagonalSeries_mul_diagSeries :
    PowerSeries.pentagonalSeries ℤ * diagSeries = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (PowerSeries.pentagonalSeries ℤ).coeff i * diagSeries.coeff j) n]
  simp only [diagSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    have h0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      have := PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
      simpa [pentagonal_def] using this
    simp [diagSum, T_zero_zero, h0]
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
    rw [Finset.sum_range_succ']
    have h0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      have := PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
      simpa [pentagonal_def] using this
    rw [h0, one_mul, Nat.sub_zero]
    rw [diagSum_pentagonal_recurrence (Nat.succ_pos m)]
    set S := (Finset.Icc 1 (m + 1)).filter (fun r => r + stepExp r ≤ m + 1)
    have hmatch : ∑ k ∈ Finset.range (m + 1),
        (PowerSeries.pentagonalSeries ℤ).coeff (k + 1) * diagSum (m + 1 - (k + 1)) =
        -(∑ r ∈ S, stepSign r * diagSum (m + 1 - (r + stepExp r))) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_of_injOn (fun r => r + stepExp r - 1) ?_ ?_ ?_ ?_
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
        have hsum : r₁ + stepExp r₁ = r₂ + stepExp r₂ := by omega
        rw [r_add_stepExp_eq_pentagonal hr₁.1.1, r_add_stepExp_eq_pentagonal hr₂.1.1] at hsum
        exact rToPentIdx_injective hr₁.1.1 hr₂.1.1 (pentagonal_injective hsum)
      · intro r hr
        dsimp only
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
        rw [Finset.mem_coe, Finset.mem_range]
        omega
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        have hnotmem : (k + 1) ∉ Set.range pentagonal := by
          rintro ⟨p, hp⟩
          have hp0 : p ≠ 0 := by
            intro h; subst h; simp [pentagonal_def] at hp
          obtain ⟨r, hr1, hrp⟩ := exists_r_of_pentagonal_ne_zero hp0
          have hreq : r + stepExp r = k + 1 := by
            rw [r_add_stepExp_eq_pentagonal hr1, hrp, hp]
          have hrS : r ∈ S := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hr1, by omega⟩, by omega⟩
          apply hnot
          refine ⟨r, hrS, ?_⟩
          dsimp only
          omega
        rw [(PowerSeries.coeff_pentagonalSeries_eq_zero_iff (R := ℤ)).mpr hnotmem, zero_mul]
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        have h1 : r + stepExp r - 1 + 1 = r + stepExp r := by omega
        rw [h1, r_add_stepExp_eq_pentagonal hr.1.1, PowerSeries.coeff_pentagonalSeries_pentagonal]
        rw [← r_add_stepExp_eq_pentagonal hr.1.1, stepSign_eq_neg_negOnePow hr.1.1]
        simp only [Int.cast_id]
        ring
    rw [hmatch]
    ring


/-! ### Section 7: Conjecture 4 (Rational Column GFs) and Conjecture 5 (`A084610` Recurrence) -/


/-- Ordinary generating function of the `k`-th column of OEIS A376586. -/
noncomputable def columnSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => T n k


/-- Fibonacci denominator `1 - x - x^2` as a formal power series. -/
noncomputable def fibDenom : PowerSeries ℤ :=
  1 - PowerSeries.X - PowerSeries.X ^ 2


/-- Fibonacci denominator `1 - x - x^2` as a polynomial. -/
noncomputable def fibDenomPoly : Polynomial ℤ :=
  1 - Polynomial.X - Polynomial.X ^ 2


lemma fibDenomPoly_coe : (fibDenomPoly : PowerSeries ℤ) = fibDenom := by
  simp [fibDenomPoly, fibDenom]


lemma fibDenomPoly_natDegree : fibDenomPoly.natDegree ≤ 2 := by
  unfold fibDenomPoly
  calc (1 - Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree
      ≤ max (1 - Polynomial.X : Polynomial ℤ).natDegree (Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_sub_le _ _
    _ ≤ max (max (1 : Polynomial ℤ).natDegree (Polynomial.X : Polynomial ℤ).natDegree) 2 := by
        gcongr
        · exact Polynomial.natDegree_sub_le _ _
        · exact Polynomial.natDegree_X_pow_le 2
    _ ≤ 2 := by simp


private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ)
    (d : ℕ) (h : ∀ i ∈ s, (g i).natDegree ≤ d) : (∑ i ∈ s, g i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))


lemma coeff_fibDenom_mul (g : PowerSeries ℤ) (n : ℕ) :
    (fibDenom * g).coeff n =
      g.coeff n - (if 1 ≤ n then g.coeff (n - 1) else 0) - (if 2 ≤ n then g.coeff (n - 2) else 0) := by
  unfold fibDenom
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub]
  have h1 : (PowerSeries.X * g).coeff n = if 1 ≤ n then g.coeff (n - 1) else 0 := by
    have := PowerSeries.coeff_X_pow_mul' g 1 n
    simpa using this
  have h2 : (PowerSeries.X ^ 2 * g).coeff n = if 2 ≤ n then g.coeff (n - 2) else 0 :=
    PowerSeries.coeff_X_pow_mul' g 2 n
  rw [h1, h2]


/-- Exact column-shift identity in `ℤ⟦X⟧` for `k ≥ 1`. -/
lemma fibDenom_mul_columnSeries_of_pos {k : ℕ} (hk : 1 ≤ k) :
    fibDenom * columnSeries k =
      ∑ r ∈ (Finset.Icc 3 (k + 2)).filter (fun r => stepExp r ≤ k),
        (stepSign r : PowerSeries ℤ) * PowerSeries.X ^ r * columnSeries (k - stepExp r) := by
  ext n
  rw [coeff_fibDenom_mul, map_sum]
  simp only [columnSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    have h0 : T 0 k = 0 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact T_zero_succ k'
    simp only [h0, show ¬ (1 ≤ 0) by omega, ↓reduceIte, sub_zero,
      show ¬ (2 ≤ 0) by omega]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [mul_assoc, show (stepSign r : PowerSeries ℤ) = PowerSeries.C (stepSign r) by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have : ¬ r ≤ 0 := by omega
    simp [this]
  | succ m =>
    rw [T_recurrence (Nat.succ_pos m) k]
    have h12 : (∑ r ∈ Finset.Icc 1 (m + 1),
        if stepExp r ≤ k then stepSign r * T (m + 1 - r) (k - stepExp r) else 0) -
        (if 1 ≤ m + 1 then T (m + 1 - 1) k else 0) -
        (if 2 ≤ m + 1 then T (m + 1 - 2) k else 0) =
        ∑ r ∈ Finset.Icc 3 (m + 1),
          if stepExp r ≤ k then stepSign r * T (m + 1 - r) (k - stepExp r) else 0 := by
      cases m with
      | zero =>
        simp [stepExp_one, stepSign_one]
      | succ m' =>
        have hsplit : Finset.Icc 1 (m' + 2) = {1, 2} ∪ Finset.Icc 3 (m' + 2) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; omega
        rw [hsplit, Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
          rw [Finset.mem_Icc] at hr2
          omega)]
        simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), stepExp_one, stepExp_two,
          stepSign_one, stepSign_two]
        ring
    rw [h12]
    have hrhs : ∑ r ∈ (Finset.Icc 3 (k + 2)).filter (fun r => stepExp r ≤ k),
        ((stepSign r : PowerSeries ℤ) * PowerSeries.X ^ r *
          PowerSeries.mk fun n => T n (k - stepExp r)).coeff (m + 1) =
        ∑ r ∈ (Finset.Icc 3 (k + 2)).filter (fun r => stepExp r ≤ k),
          if r ≤ m + 1 then stepSign r * T (m + 1 - r) (k - stepExp r) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_assoc, show (stepSign r : PowerSeries ℤ) = PowerSeries.C (stepSign r) by simp,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp only [PowerSeries.coeff_mk]
      split_ifs <;> ring
    rw [hrhs]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h3, hm⟩, hexp⟩
      have hsub := sub_two_le_stepExp h3
      exact ⟨⟨⟨h3, by omega⟩, hexp⟩, hm⟩
    · rintro ⟨⟨⟨h3, _⟩, hexp⟩, hm⟩
      exact ⟨⟨h3, hm⟩, hexp⟩


/-- **Conjecture 4 of OEIS A376586**: Every column generating function is rational with
denominator `(1 - x - x^2)^(k/2 + 1)` and numerator of degree `≤ k + 2 * (k / 2)`. -/
theorem columnSeries_rational (k : ℕ) :
    ∃ Q : Polynomial ℤ, Q.natDegree ≤ k + 2 * (k / 2) ∧
      fibDenom ^ (k / 2 + 1) * columnSeries k = (Q : PowerSeries ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.zero_div, zero_add, pow_one, Polynomial.coe_one]
      ext n
      rw [coeff_fibDenom_mul, PowerSeries.coeff_one]
      simp only [columnSeries, PowerSeries.coeff_mk, T_col0_eq_fib]
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte,
          show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
          show n + 2 ≠ 0 by omega]
        rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
        push_cast
        ring
    | succ k' =>
      set k := k' + 1
      have hk_pos : 1 ≤ k := Nat.succ_pos k'
      let S := (Finset.Icc 3 (k + 2)).filter (fun r => stepExp r ≤ k)
      have hterm : ∀ r ∈ S, ∃ Qr : Polynomial ℤ, Qr.natDegree ≤ k + 2 * (k / 2) ∧
          fibDenom ^ (k / 2) *
            ((stepSign r : PowerSeries ℤ) * PowerSeries.X ^ r * columnSeries (k - stepExp r)) =
            (Qr : PowerSeries ℤ) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        have h2 : 2 ≤ stepExp r := two_le_stepExp_of_three_le hr.1.1
        have hlt : k - stepExp r < k := by omega
        obtain ⟨Q0, hdeg0, hEq0⟩ := ih (k - stepExp r) hlt
        have hdiv : (k - stepExp r) / 2 + 1 ≤ k / 2 := by omega
        set d := k / 2 - ((k - stepExp r) / 2 + 1)
        refine ⟨(stepSign r : Polynomial ℤ) * Polynomial.X ^ r * fibDenomPoly ^ d * Q0, ?_, ?_⟩
        · have hdeg_fib : (fibDenomPoly ^ d).natDegree ≤ 2 * d := by
            calc (fibDenomPoly ^ d).natDegree
                ≤ d * fibDenomPoly.natDegree := Polynomial.natDegree_pow_le
              _ ≤ d * 2 := Nat.mul_le_mul_left d fibDenomPoly_natDegree
              _ = 2 * d := by ring
          have hdeg_sX : ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r).natDegree ≤ r := by
            calc ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r).natDegree
                ≤ (stepSign r : Polynomial ℤ).natDegree + (Polynomial.X ^ r : Polynomial ℤ).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + r := by
                  gcongr
                  · exact le_of_eq (Polynomial.natDegree_intCast _)
                  · exact Polynomial.natDegree_X_pow_le r
              _ = r := zero_add r
          have hsub := sub_two_le_stepExp hr.1.1
          calc ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r * fibDenomPoly ^ d * Q0).natDegree
              ≤ ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r * fibDenomPoly ^ d).natDegree + Q0.natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r).natDegree +
                  (fibDenomPoly ^ d).natDegree + Q0.natDegree := by
                gcongr; exact Polynomial.natDegree_mul_le
            _ ≤ r + 2 * d + ((k - stepExp r) + 2 * ((k - stepExp r) / 2)) := by
                gcongr
            _ ≤ k + 2 * (k / 2) := by omega
        · have hpow : fibDenom ^ (k / 2) = fibDenom ^ d * fibDenom ^ ((k - stepExp r) / 2 + 1) := by
            rw [← pow_add, show d + ((k - stepExp r) / 2 + 1) = k / 2 by omega]
          rw [hpow]
          calc fibDenom ^ d * fibDenom ^ ((k - stepExp r) / 2 + 1) *
                ((stepSign r : PowerSeries ℤ) * PowerSeries.X ^ r * columnSeries (k - stepExp r))
              = (stepSign r : PowerSeries ℤ) * PowerSeries.X ^ r * fibDenom ^ d *
                  (fibDenom ^ ((k - stepExp r) / 2 + 1) * columnSeries (k - stepExp r)) := by ring
            _ = (stepSign r : PowerSeries ℤ) * PowerSeries.X ^ r * fibDenom ^ d * (Q0 : PowerSeries ℤ) := by
                  rw [hEq0]
            _ = ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r * fibDenomPoly ^ d * Q0 : Polynomial ℤ) := by
                  change _ = (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
                    ((stepSign r : Polynomial ℤ) * Polynomial.X ^ r * fibDenomPoly ^ d * Q0)
                  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_intCast]
                  simp [fibDenomPoly_coe]
      choose Qr hQr_deg hQr_eq using hterm
      refine ⟨∑ r ∈ S.attach, Qr r.1 r.2, ?_, ?_⟩
      · exact natDegree_sum_le_of_forall _ _ _ fun r _ => hQr_deg r.1 r.2
      · rw [pow_succ, mul_assoc, fibDenom_mul_columnSeries_of_pos hk_pos, Finset.mul_sum]
        change _ = (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (∑ r ∈ S.attach, Qr r.1 r.2)
        rw [map_sum]
        rw [← Finset.sum_attach S]
        apply Finset.sum_congr rfl
        intro r _
        exact hQr_eq r.1 r.2


/-- OEIS A084610: `j`-th coefficient of `(1 + x - x^2)^m`. -/
noncomputable def A084610 (m j : ℕ) : ℤ :=
  ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff j


lemma fibDenomPoly_pow_coeff_rev (m : ℕ) :
    ∀ j ≤ 2 * m, (fibDenomPoly ^ m).coeff (2 * m - j) = (-1 : ℤ) ^ m * A084610 m j := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [A084610]
  | succ m ih =>
    intro j hj
    have hcoeff_mul : ∀ (p : Polynomial ℤ) (a b c : ℤ) (t : ℕ),
        (p * (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)).coeff t =
          a * p.coeff t + (if 1 ≤ t then b * p.coeff (t - 1) else 0) +
            (if 2 ≤ t then c * p.coeff (t - 2) else 0) := by
      intro p a b c t
      rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      rw [mul_comm p (Polynomial.C a), Polynomial.coeff_C_mul]
      rw [mul_left_comm, Polynomial.coeff_C_mul, mul_comm p Polynomial.X,
        show Polynomial.X * p = Polynomial.X ^ 1 * p by simp, Polynomial.coeff_X_pow_mul']
      rw [mul_left_comm, Polynomial.coeff_C_mul, mul_comm p (Polynomial.X ^ 2),
        Polynomial.coeff_X_pow_mul']
      split_ifs <;> ring
    have hf1 : fibDenomPoly =
        Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X + Polynomial.C (-1) * Polynomial.X ^ 2 := by
      unfold fibDenomPoly; simp; ring
    have hf2 : (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) =
        Polynomial.C 1 + Polynomial.C 1 * Polynomial.X + Polynomial.C (-1) * Polynomial.X ^ 2 := by
      simp; ring
    have hlhs_step : fibDenomPoly ^ (m + 1) =
        fibDenomPoly ^ m * (Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X + Polynomial.C (-1) * Polynomial.X ^ 2) := by
      rw [pow_succ, ← hf1]
    have hrhs_step : (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ (m + 1) =
        (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m *
          (Polynomial.C 1 + Polynomial.C 1 * Polynomial.X + Polynomial.C (-1) * Polynomial.X ^ 2) := by
      rw [pow_succ, ← hf2]
    rw [hlhs_step, A084610, hrhs_step, hcoeff_mul, hcoeff_mul]
    have hdeg_fib : (fibDenomPoly ^ m).natDegree ≤ 2 * m := by
      calc (fibDenomPoly ^ m).natDegree
          ≤ m * fibDenomPoly.natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 2 := Nat.mul_le_mul_left m fibDenomPoly_natDegree
        _ = 2 * m := by ring
    have hdeg_pos : ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).natDegree ≤ 2 * m := by
      have h1 : (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
        calc (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree
            ≤ max (1 + Polynomial.X : Polynomial ℤ).natDegree (Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max (max (1 : Polynomial ℤ).natDegree (Polynomial.X : Polynomial ℤ).natDegree) 2 := by
              gcongr
              · exact Polynomial.natDegree_add_le _ _
              · exact Polynomial.natDegree_X_pow_le 2
          _ ≤ 2 := by simp
      calc ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).natDegree
          ≤ m * (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 2 := Nat.mul_le_mul_left m h1
        _ = 2 * m := by ring
    have hterm0 : (fibDenomPoly ^ m).coeff (2 * (m + 1) - j) =
        if 2 ≤ j then (-1 : ℤ) ^ m * A084610 m (j - 2) else 0 := by
      split_ifs with h2
      · rw [show 2 * (m + 1) - j = 2 * m - (j - 2) by omega]
        exact ih (j - 2) (by omega)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hterm1 : (if 1 ≤ 2 * (m + 1) - j then
          (-1 : ℤ) * (fibDenomPoly ^ m).coeff (2 * (m + 1) - j - 1) else 0) =
        if 1 ≤ j then
          if j ≤ 2 * m + 1 then -((-1 : ℤ) ^ m * A084610 m (j - 1)) else 0
        else 0 := by
      split_ifs with h1 h2 h3
      · rw [show 2 * (m + 1) - j - 1 = 2 * m - (j - 1) by omega, ih (j - 1) (by omega)]
        ring
      · omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · omega
      · rfl
      · rfl
    have hterm2 : (if 2 ≤ 2 * (m + 1) - j then
          (-1 : ℤ) * (fibDenomPoly ^ m).coeff (2 * (m + 1) - j - 2) else 0) =
        if j ≤ 2 * m then -((-1 : ℤ) ^ m * A084610 m j) else 0 := by
      split_ifs with h1 h2
      · rw [show 2 * (m + 1) - j - 2 = 2 * m - j by omega, ih j h2]
        ring
      · omega
      · omega
      · rfl
    rw [hterm0, hterm1, hterm2]
    have hrhs0 : ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff j =
        if j ≤ 2 * m then A084610 m j else 0 := by
      split_ifs with h
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hrhs1 : (if 1 ≤ j then
          1 * ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff (j - 1) else 0) =
        if 1 ≤ j then if j ≤ 2 * m + 1 then A084610 m (j - 1) else 0 else 0 := by
      split_ifs with h1 h2
      · simp [A084610]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · rfl
    rw [hrhs0, hrhs1, pow_succ (-1 : ℤ) m]
    split_ifs <;> simp [A084610] <;> ring


/-- **Conjecture 5 of OEIS A376586**: For every `k : ℕ` and every `n ≥ k`, with `m = k / 2 + 1`,
`∑_{j=0}^{2m} A084610(m, j) * T(n + j, k) = 0`. -/
theorem A084610_recurrence (k : ℕ) {n : ℕ} (hn : k ≤ n) :
    ∑ j ∈ Finset.range (2 * (k / 2 + 1) + 1), A084610 (k / 2 + 1) j * T (n + j) k = 0 := by
  set m := k / 2 + 1
  obtain ⟨Q, hQdeg, hQeq⟩ := columnSeries_rational k
  have hzero : (fibDenom ^ m * columnSeries k).coeff (n + 2 * m) = 0 := by
    rw [hQeq, Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  rw [← fibDenomPoly_coe, ← Polynomial.coe_pow, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((fibDenomPoly ^ m : Polynomial ℤ) : PowerSeries ℤ).coeff i *
        (columnSeries k).coeff j) (n + 2 * m)] at hzero
  have hdeg_fib : (fibDenomPoly ^ m).natDegree ≤ 2 * m := by
    calc (fibDenomPoly ^ m).natDegree
        ≤ m * fibDenomPoly.natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 2 := Nat.mul_le_mul_left m fibDenomPoly_natDegree
      _ = 2 * m := by ring
  have htrunc : ∑ i ∈ Finset.range (n + 2 * m + 1),
      ((fibDenomPoly ^ m : Polynomial ℤ) : PowerSeries ℤ).coeff i *
        (columnSeries k).coeff (n + 2 * m - i) =
      ∑ i ∈ Finset.range (2 * m + 1),
        (fibDenomPoly ^ m).coeff i * T (n + 2 * m - i) k := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * m + 1 ≤ n + 2 * m + 1))]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.coeff_coe]
      simp [columnSeries]
    · intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [htrunc] at hzero
  have hrev : ∑ i ∈ Finset.range (2 * m + 1), (fibDenomPoly ^ m).coeff i * T (n + 2 * m - i) k =
      (-1 : ℤ) ^ m * ∑ j ∈ Finset.range (2 * m + 1), A084610 m j * T (n + j) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => 2 * m - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨2 * m - j, by rw [Finset.mem_range]; omega, by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have hsub1 : 2 * m - (2 * m - i) = i := by omega
      have hsub2 : n + 2 * m - i = n + (2 * m - i) := by omega
      have hcoeff := fibDenomPoly_pow_coeff_rev m (2 * m - i) (by omega)
      rw [hsub1] at hcoeff
      rw [hcoeff, hsub2]
      ring
  rw [hrev] at hzero
  have hne : (-1 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  exact (mul_eq_zero.mp hzero).resolve_left hne


/-- **Conjecture 1 of OEIS A376586**: The `n`-th antidiagonal sum equals the integer partition
function `p(n) = Fintype.card (Nat.Partition n)` (OEIS A000041). -/
theorem antidiag_sum_eq_partition_card (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T (n - k) k = (Fintype.card (Nat.Partition n) : ℤ) := by
  have heq : diagSeries = partitionGenFun := by
    calc diagSeries
        = 1 * diagSeries := (one_mul _).symm
      _ = (partitionGenFun * PowerSeries.pentagonalSeries ℤ) * diagSeries := by
          rw [mul_comm partitionGenFun, pentagonalSeries_mul_partitionGenFun]
      _ = partitionGenFun * (PowerSeries.pentagonalSeries ℤ * diagSeries) := mul_assoc _ _ _
      _ = partitionGenFun * 1 := by rw [pentagonalSeries_mul_diagSeries]
      _ = partitionGenFun := mul_one _
  have hcoeff := congrArg (fun s => s.coeff n) heq
  simpa [diagSeries, diagSum, coeff_partitionGenFun] using hcoeff


end OEIS376586


#print axioms OEIS376586.kernelSeries_mul_GSeries
#print axioms OEIS376586.T_col0_eq_fib
#print axioms OEIS376586.T_col1_eq_zero
#print axioms OEIS376586.antidiag_sum_eq_partition_card
#print axioms OEIS376586.columnSeries_rational
#print axioms OEIS376586.A084610_recurrence