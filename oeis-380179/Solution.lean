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

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# OEIS A380179: Complete Proof of Mikhail Kurkov's Conjecture via r-Stirling Decomposition

This file formalizes and proves the open conjecture in [OEIS A380179](https://oeis.org/A380179)
(Mikhail Kurkov, Jan 14, 2025): for the triangle
```
T(n, k) = -C(n + 1, k) + ∑_{i=0}^{k} ∑_{j=0}^{i+1} (i + 1)^(n - i + j) * (-1)^(k - i) / (j! * (k - i)!)
```
(`0 ≤ k ≤ n`), we prove:
1. **Exact `r`-Stirling Decomposition (`T_eq_rStirling_sum`)**:
   For all `0 ≤ k ≤ n`,
   `T(n, k) = -(C(n + 1, k) : ℚ) + ∑ r ∈ range (k + 2), (rStirling2 r (n + 1 - r) (k + 1 - r) : ℚ)`,
   where `rStirling2 r a b` denotes Broder's `r`-Stirling number of the second kind `{a + r \brace b + r}_r`.
2. **Integrality, Exact Boundaries, and Stirling Lower Bound (`T_eq_nat`, `T_ge_stirling2`, `T_pos`, `T_zero`, `T_diag`)**:
   Every entry `T(n, k)` (`0 ≤ k ≤ n`) is a positive integer satisfying
   `T(n, k) ≥ rStirling2 0 (n + 1) (k + 1) ≥ 1`, with `T(n, 0) = 1` and `T(n, n) = 1`.
3. **Kurkov's Conjecture (`conjecture_A380179`)**:
   For every `n : ℕ`,
   `(2 ^ n : ℚ) + ∑ k ∈ Ico 1 n, T (n - 1) k = (A347420 n : ℚ)`,
   where `A347420 n = ∑ r ∈ range (n + 1), rBell r (n - r)` is the sum of `r`-Bell numbers
   (Alois P. Heinz's formula in [OEIS A347420](https://oeis.org/A347420)).
4. **Austin's `r`-Bell Recurrence (`rBell_succ`)**:
   Confirms `rBell r (a + 1) = r * rBell r a + rBell (r + 1) a`, matching [OEIS A108087](https://oeis.org/A108087).
-/

open Finset

namespace OEIS380179

/-! ### Section 1: Broder's `r`-Stirling Numbers and `r`-Bell Numbers -/

/-- Shifted `r`-Stirling number of the second kind: `rStirling2 r a b = {a + r \brace b + r}_r`.
    For `r = 0`, `rStirling2 0 a b` is the ordinary Stirling number of the second kind `{a \brace b}`. -/
def rStirling2 (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, 0 => r * rStirling2 r a 0
  | a + 1, b + 1 => (b + 1 + r) * rStirling2 r a (b + 1) + rStirling2 r a b

/-- The `r`-Bell number `B_{a + r, r} = A108087(a, r) = ∑_{b=0}^{a} {a + r \brace b + r}_r`. -/
def rBell (r a : ℕ) : ℕ :=
  ∑ b ∈ range (a + 1), rStirling2 r a b

/-- OEIS A347420: `a(n) = ∑_{r=0}^{n} B_{n, r} = ∑_{r=0}^{n} A108087(n - r, r)`. -/
def A347420 (n : ℕ) : ℕ :=
  ∑ r ∈ range (n + 1), rBell r (n - r)

/-- Exact OEIS A380179 rational double-sum definition of `T(n, k)` for `0 ≤ k ≤ n`. -/
def T (n k : ℕ) : ℚ :=
  -(Nat.choose (n + 1) k : ℚ) +
    ∑ i ∈ range (k + 1), ∑ j ∈ range (i + 2),
      (((i + 1 : ℚ) ^ (n - i + j)) * ((-1 : ℚ) ^ (k - i))) /
        ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ))

@[simp]
lemma rStirling2_zero_right (r a : ℕ) : rStirling2 r a 0 = r ^ a := by
  induction a with
  | zero => simp [rStirling2]
  | succ a ih => simp [rStirling2, ih, pow_succ, mul_comm]

lemma rStirling2_eq_zero_of_lt {r a b : ℕ} (h : a < b) : rStirling2 r a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [rStirling2]
      rw [ih (by omega), ih (by omega)]
      simp

@[simp]
lemma rStirling2_diag (r a : ℕ) : rStirling2 r a a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [rStirling2, ih, rStirling2_eq_zero_of_lt (Nat.lt_succ_self a), mul_zero, zero_add]

@[simp]
lemma rStirling2_zero_one (n : ℕ) : rStirling2 0 (n + 1) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0 + 1 + 0) * rStirling2 0 (n + 1) 1 + rStirling2 0 (n + 1) 0 = 1
    rw [ih, rStirling2_zero_right, zero_pow (Nat.succ_ne_zero n)]; ring

lemma rStirling2_zero_pos {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) : 1 ≤ rStirling2 0 a b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [rStirling2]
      by_cases hb0 : b = 0
      · subst hb0
        by_cases ha0 : a = 0
        · subst ha0; decide
        · have h1 := ih (b := 1) (by omega) (by omega)
          simp only [zero_add]; omega
      · have h1 := ih (b := b) (by omega) (by omega)
        omega

/-- Lower bound for `r ≥ 1`: `{a + r \brace b + r}_r ≥ C(a, b)` for all `a, b`. -/
lemma rStirling2_ge_choose {r : ℕ} (hr : 1 ≤ r) (a b : ℕ) :
    Nat.choose a b ≤ rStirling2 r a b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [rStirling2]
    | succ b => simp [rStirling2]
  | succ a ih =>
    cases b with
    | zero =>
      simp only [Nat.choose_zero_right, rStirling2_zero_right]
      exact Nat.one_le_pow _ _ hr
    | succ b =>
      simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, rStirling2]
      have h1 := ih (b + 1)
      have h2 := ih b
      have hmul : rStirling2 r a (b + 1) ≤ (b + 1 + r) * rStirling2 r a (b + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- Hockey-stick identity in the form `∑_{r=1}^{k+1} C(n + 1 - r, k + 1 - r) = C(n + 1, k)`. -/
lemma hockey_stick_choose (n k : ℕ) (hkn : k ≤ n) :
    ∑ r ∈ Icc 1 (k + 1), Nat.choose (n + 1 - r) (k + 1 - r) = Nat.choose (n + 1) k := by
  have hbij : ∑ r ∈ Icc 1 (k + 1), Nat.choose (n + 1 - r) (k + 1 - r) =
      ∑ u ∈ range (k + 1), Nat.choose (n - k + u) u := by
    refine sum_nbij (fun r => k + 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Icc] at hr; simp only [mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_coe, mem_Icc] at hr₁ hr₂; dsimp only at h; omega
    · intro u hu; simp only [mem_coe, mem_range] at hu
      exact ⟨k + 1 - u, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
    · intro r hr; simp only [mem_Icc] at hr
      congr 1; omega
  rw [hbij]
  have hgen : ∀ d m : ℕ, ∑ u ∈ range (m + 1), Nat.choose (d + u) u = Nat.choose (d + m + 1) m := by
    intro d m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [sum_range_succ, ihm]
      have h2 : d + (m + 1) = d + m + 1 := by omega
      rw [h2]
      conv_rhs => rw [Nat.choose_succ_succ]
  rw [hgen (n - k) k]
  congr 1
  omega

/-! ### Section 2: Broder's Explicit Alternating Formula for `r`-Stirling Numbers -/

/-- Auxiliary alternating sum `∑_{u=0}^{b} (-1)^(b - u) * C(b, u) * (u + r)^a` in `ℚ`. -/
lemma rStirling2_alt_sum (r a b : ℕ) :
    ∑ u ∈ range (b + 1), ((-1 : ℚ) ^ (b - u)) * (Nat.choose b u : ℚ) * ((u + r : ℚ) ^ a) =
      (Nat.factorial b : ℚ) * (rStirling2 r a b : ℚ) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [rStirling2]
    | succ b =>
      simp only [pow_zero, mul_one, rStirling2, Nat.cast_zero, mul_zero]
      have hbin : ∑ u ∈ range (b + 2), ((-1 : ℚ) ^ (b + 1 - u)) * (Nat.choose (b + 1) u : ℚ) =
          (1 + (-1 : ℚ)) ^ (b + 1) := by
        rw [add_pow]
        refine sum_congr rfl fun u _ => ?_
        rw [one_pow, one_mul, mul_comm]
      rw [hbin]; simp
  | succ a ih =>
    cases b with
    | zero =>
      simp [rStirling2, pow_succ, mul_comm]
    | succ b =>
      have hsplit :
          ∑ u ∈ range (b + 2), ((-1 : ℚ) ^ (b + 1 - u)) * (Nat.choose (b + 1) u : ℚ) *
              ((u + r : ℚ) ^ (a + 1)) =
          ((b + 1 + r : ℚ) *
            ∑ u ∈ range (b + 2), ((-1 : ℚ) ^ (b + 1 - u)) * (Nat.choose (b + 1) u : ℚ) *
              ((u + r : ℚ) ^ a)) -
          ∑ u ∈ range (b + 2), ((-1 : ℚ) ^ (b + 1 - u)) * (Nat.choose (b + 1) u : ℚ) *
              ((b + 1 - u : ℚ) * ((u + r : ℚ) ^ a)) := by
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [pow_succ]
        ring
      rw [hsplit, ih (b + 1)]
      have hsecond :
          ∑ u ∈ range (b + 2), ((-1 : ℚ) ^ (b + 1 - u)) * (Nat.choose (b + 1) u : ℚ) *
              ((b + 1 - u : ℚ) * ((u + r : ℚ) ^ a)) =
          -((b + 1 : ℚ) *
            ∑ u ∈ range (b + 1), ((-1 : ℚ) ^ (b - u)) * (Nat.choose b u : ℚ) *
              ((u + r : ℚ) ^ a)) := by
        rw [sum_range_succ]
        simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero]
        rw [mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun u hu => ?_
        rw [mem_range] at hu
        have hchoose : (Nat.choose (b + 1) u : ℚ) * ((b + 1 - u : ℕ) : ℚ) =
            ((b + 1 : ℕ) : ℚ) * (Nat.choose b u : ℚ) := by
          have hnat : Nat.choose (b + 1) u * (b + 1 - u) = (b + 1) * Nat.choose b u := by
            linarith [Nat.choose_mul_succ_eq b u]
          exact_mod_cast hnat
        have hcast : ((b + 1 - u : ℕ) : ℚ) = (b : ℚ) + 1 - (u : ℚ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hpow : (-1 : ℚ) ^ (b + 1 - u) = -((-1 : ℚ) ^ (b - u)) := by
          rw [show b + 1 - u = (b - u) + 1 by omega, pow_succ]
          ring
        rw [hpow]
        have hch' : (Nat.choose (b + 1) u : ℚ) * ((b : ℚ) + 1 - (u : ℚ)) =
            ((b : ℚ) + 1) * (Nat.choose b u : ℚ) := by
          rw [← hcast]; simpa [Nat.cast_add, Nat.cast_one] using hchoose
        calc
          -(-1 : ℚ) ^ (b - u) * (Nat.choose (b + 1) u : ℚ) *
              (((b : ℚ) + 1 - (u : ℚ)) * (u + r : ℚ) ^ a)
            = -(-1 : ℚ) ^ (b - u) * ((Nat.choose (b + 1) u : ℚ) * ((b : ℚ) + 1 - (u : ℚ))) *
                (u + r : ℚ) ^ a := by ring
          _ = -(-1 : ℚ) ^ (b - u) * (((b : ℚ) + 1) * (Nat.choose b u : ℚ)) *
                (u + r : ℚ) ^ a := by rw [hch']
          _ = -(((b : ℚ) + 1) * ((-1 : ℚ) ^ (b - u) * (Nat.choose b u : ℚ) *
                (u + r : ℚ) ^ a)) := by ring
      rw [hsecond, ih b]
      simp only [rStirling2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Divided form of Broder's explicit formula for `r`-Stirling numbers in `ℚ`. -/
lemma rStirling2_div_formula (r a b : ℕ) :
    ∑ u ∈ range (b + 1), (((-1 : ℚ) ^ (b - u)) * ((u + r : ℚ) ^ a)) /
        ((Nat.factorial u : ℚ) * (Nat.factorial (b - u) : ℚ)) =
      (rStirling2 r a b : ℚ) := by
  have hfac_ne : (Nat.factorial b : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero b
  apply mul_left_cancel₀ hfac_ne
  rw [mul_sum, ← rStirling2_alt_sum r a b]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  have hfu : (Nat.factorial u : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero u
  have hfbu : (Nat.factorial (b - u) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (b - u)
  have hch : (Nat.factorial b : ℚ) =
      (Nat.choose b u : ℚ) * ((Nat.factorial u : ℚ) * (Nat.factorial (b - u) : ℚ)) := by
    have hnat : Nat.choose b u * (Nat.factorial u * Nat.factorial (b - u)) = Nat.factorial b := by
      have := Nat.choose_mul_factorial_mul_factorial (show u ≤ b by omega)
      linarith [this]
    exact_mod_cast hnat.symm
  field_simp [hfu, hfbu]
  rw [hch]
  ring

/-! ### Section 3: Exact `r`-Stirling Decomposition, Integrality, and Positivity of `T(n, k)` -/

/-- **Theorem 1 (Exact `r`-Stirling Decomposition of OEIS A380179)**:
    For all `0 ≤ k ≤ n`,
    `T(n, k) = -C(n + 1, k) + ∑_{r=0}^{k+1} {n + 1 \brace k + 1}_r`. -/
theorem T_eq_rStirling_sum (n k : ℕ) (hkn : k ≤ n) :
    T n k = -(Nat.choose (n + 1) k : ℚ) +
      ∑ r ∈ range (k + 2), (rStirling2 r (n + 1 - r) (k + 1 - r) : ℚ) := by
  unfold T
  congr 1
  -- Reindex the double sum over `(i, j)` (`0 ≤ i ≤ k`, `0 ≤ j ≤ i + 1`) by `(r, u)` where
  -- `r = i + 1 - j` (`0 ≤ r ≤ k + 1`) and `u = j` (`0 ≤ u ≤ k + 1 - r`, with `u ≥ 1` when `r = 0`).
  have hswap :
      (∑ i ∈ range (k + 1), ∑ j ∈ range (i + 2),
        (((i + 1 : ℚ) ^ (n - i + j)) * ((-1 : ℚ) ^ (k - i))) /
          ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ))) =
      ∑ r ∈ range (k + 2), ∑ u ∈ range (k + 2 - r),
        (((-1 : ℚ) ^ (k + 1 - r - u)) * ((u + r : ℚ) ^ (n + 1 - r))) /
          ((Nat.factorial u : ℚ) * (Nat.factorial (k + 1 - r - u) : ℚ)) := by
    -- Split `r = 0` vs `r ≥ 1` on the RHS; at `r = 0`, `u = 0` contributes `0^(n+1) = 0`.
    conv_rhs => rw [sum_range_succ']
    have hr0 :
        ∑ u ∈ range (k + 2 - 0),
          (((-1 : ℚ) ^ (k + 1 - 0 - u)) * ((u + (0 : ℕ) : ℚ) ^ (n + 1 - 0))) /
            ((Nat.factorial u : ℚ) * (Nat.factorial (k + 1 - 0 - u) : ℚ)) =
        ∑ i ∈ range (k + 1),
          (((i + 1 : ℚ) ^ (n + 1)) * ((-1 : ℚ) ^ (k - i))) /
            ((Nat.factorial (i + 1) : ℚ) * (Nat.factorial (k - i) : ℚ)) := by
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]
      push_cast
      ring
    -- Now split each `j ∈ range (i + 2)` on the LHS into `j = i + 1` (corresponding to `r = 0`)
    -- and `j ∈ range (i + 1)` (corresponding to `r = i + 1 - j ∈ [1, k + 1]`).
    have hlhs_split :
        (∑ i ∈ range (k + 1), ∑ j ∈ range (i + 2),
          (((i + 1 : ℚ) ^ (n - i + j)) * ((-1 : ℚ) ^ (k - i))) /
            ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ))) =
        (∑ i ∈ range (k + 1), ∑ j ∈ range (i + 1),
          (((i + 1 : ℚ) ^ (n - i + j)) * ((-1 : ℚ) ^ (k - i))) /
            ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ))) +
        (∑ i ∈ range (k + 1),
          (((i + 1 : ℚ) ^ (n + 1)) * ((-1 : ℚ) ^ (k - i))) /
            ((Nat.factorial (i + 1) : ℚ) * (Nat.factorial (k - i) : ℚ))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [sum_range_succ]
      congr 1
      have hexp : n - i + (i + 1) = n + 1 := by omega
      rw [hexp]
    rw [hlhs_split, hr0]
    congr 1
    -- Bijection between `{(i, j) | 0 ≤ i ≤ k, 0 ≤ j ≤ i}` and `{(r', u) | 0 ≤ r' ≤ k, 0 ≤ u ≤ k - r'}`
    -- via `r' = i - j` (so `r = r' + 1 = i + 1 - j`), `u = j`, inverse `i = r' + u`, `j = u`.
    rw [sum_sigma', sum_sigma']
    refine sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [mem_sigma, mem_range] at hp ⊢
      omega
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [mem_coe, mem_sigma, mem_range] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨h1, h2⟩
      subst h2
      have : i₁ = i₂ := by omega
      subst this
      rfl
    · intro ⟨r', u⟩ hq
      simp only [mem_coe, mem_sigma, mem_range] at hq
      refine ⟨⟨r' + u, u⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_range]; omega
      · simp only [Sigma.mk.injEq, heq_eq_eq]; exact ⟨by omega, trivial⟩
    · intro ⟨i, j⟩ hp
      simp only [mem_sigma, mem_range] at hp
      have h1 : k + 1 - (i - j + 1) - j = k - i := by omega
      have h2 : n + 1 - (i - j + 1) = n - i + j := by omega
      have h3 : (j : ℚ) + ((i - j + 1 : ℕ) : ℚ) = (i : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
        ring
      dsimp only
      rw [h1, h2, h3]
      ring
  rw [hswap]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have hdiv := rStirling2_div_formula r (n + 1 - r) (k + 1 - r)
  have hlen : k + 1 - r + 1 = k + 2 - r := by omega
  simpa only [hlen] using hdiv

/-- **Theorem 2a (Integrality and Exact Natural-Number Formula for `T(n, k)`)**:
    For all `0 ≤ k ≤ n`, `T(n, k)` is a natural number equal to
    `∑_{r=0}^{k+1} {n + 1 \brace k + 1}_r - C(n + 1, k)`. -/
theorem T_ge_stirling2_nat (n k : ℕ) (hkn : k ≤ n) :
    Nat.choose (n + 1) k + rStirling2 0 (n + 1) (k + 1) ≤
      ∑ r ∈ range (k + 2), rStirling2 r (n + 1 - r) (k + 1 - r) := by
  rw [sum_range_succ']
  simp only [Nat.sub_zero]
  have hsum :
      Nat.choose (n + 1) k ≤ ∑ r ∈ range (k + 1), rStirling2 (r + 1) (n + 1 - (r + 1)) (k + 1 - (r + 1)) := by
    rw [← hockey_stick_choose n k hkn]
    have hshift :
        ∑ r ∈ Icc 1 (k + 1), Nat.choose (n + 1 - r) (k + 1 - r) =
        ∑ r ∈ range (k + 1), Nat.choose (n + 1 - (r + 1)) (k + 1 - (r + 1)) := by
      refine sum_nbij (fun r => r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr; simp only [mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_coe, mem_Icc] at hr₁ hr₂; dsimp only at h; omega
      · intro r hr; simp only [mem_coe, mem_range] at hr
        exact ⟨r + 1, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
      · intro r hr; simp only [mem_Icc] at hr
        congr 1 <;> omega
    rw [hshift]
    exact sum_le_sum fun r _ => rStirling2_ge_choose (by omega) _ _
  omega

/-- Natural-number value of `T(n, k)` for `0 ≤ k ≤ n`. -/
def TNat (n k : ℕ) : ℕ :=
  (∑ r ∈ range (k + 2), rStirling2 r (n + 1 - r) (k + 1 - r)) - Nat.choose (n + 1) k

theorem T_eq_TNat (n k : ℕ) (hkn : k ≤ n) : T n k = (TNat n k : ℚ) := by
  rw [T_eq_rStirling_sum n k hkn]
  unfold TNat
  have hle : Nat.choose (n + 1) k ≤ ∑ r ∈ range (k + 2), rStirling2 r (n + 1 - r) (k + 1 - r) :=
    le_trans (Nat.le_add_right _ _) (T_ge_stirling2_nat n k hkn)
  rw [Nat.cast_sub hle, Nat.cast_sum]
  ring

/-- **Theorem 2b (Stirling Lower Bound and Strict Positivity)**:
    For all `0 ≤ k ≤ n`, `TNat n k ≥ {n + 1 \brace k + 1} ≥ 1`. -/
theorem TNat_ge_stirling2 (n k : ℕ) (hkn : k ≤ n) :
    rStirling2 0 (n + 1) (k + 1) ≤ TNat n k := by
  unfold TNat
  have h := T_ge_stirling2_nat n k hkn
  omega

theorem TNat_pos (n k : ℕ) (hkn : k ≤ n) : 1 ≤ TNat n k :=
  le_trans (rStirling2_zero_pos (by omega) (by omega)) (TNat_ge_stirling2 n k hkn)

/-- **Theorem 2c (Exact Boundary Values)**: `T(n, 0) = 1` and `T(n, n) = 1` for all `n ≥ 0`. -/
theorem TNat_zero (n : ℕ) : TNat n 0 = 1 := by
  unfold TNat
  rw [sum_range_succ, sum_range_one]
  simp

theorem TNat_diag (n : ℕ) : TNat n n = 1 := by
  unfold TNat
  have hsum : ∑ r ∈ range (n + 2), rStirling2 r (n + 1 - r) (n + 1 - r) = n + 2 := by
    simp [rStirling2_diag]
  rw [hsum, Nat.choose_succ_self_right]
  omega

/-! ### Section 4: Proof of Mikhail Kurkov's Conjecture (OEIS A380179) -/

/-- **Main Theorem (Mikhail Kurkov's Conjecture in OEIS A380179)**:
    For every `n : ℕ`,
    `2^n + ∑_{k=1}^{n-1} T(n - 1, k) = A347420(n)`. -/
theorem conjecture_A380179 (n : ℕ) :
    (2 : ℚ) ^ n + ∑ k ∈ Ico 1 n, T (n - 1) k = (A347420 n : ℚ) := by
  cases n with
  | zero =>
    simp [A347420, rBell, rStirling2]
  | succ m =>
    have hT : ∑ k ∈ Ico 1 (m + 1), T m k =
        ∑ k ∈ Ico 1 (m + 1),
          (-(Nat.choose (m + 1) k : ℚ) +
            ∑ r ∈ range (k + 2), (rStirling2 r (m + 1 - r) (k + 1 - r) : ℚ)) :=
      sum_congr rfl fun k hk => T_eq_rStirling_sum m k (by rw [mem_Ico] at hk; omega)
    simp only [Nat.add_sub_cancel]
    rw [hT, sum_add_distrib, sum_neg_distrib]
    -- Evaluate `2^(m+1) - ∑_{k=1}^{m} C(m+1, k) = 2`
    have hbin_sum :
        (2 : ℚ) ^ (m + 1) - ∑ k ∈ Ico 1 (m + 1), (Nat.choose (m + 1) k : ℚ) = 2 := by
      have hfull : ∑ k ∈ range (m + 2), (Nat.choose (m + 1) k : ℚ) = (2 : ℚ) ^ (m + 1) := by
        exact_mod_cast Nat.sum_range_choose (m + 1)
      have hsplit : ∑ k ∈ range (m + 2), (Nat.choose (m + 1) k : ℚ) =
          (Nat.choose (m + 1) 0 : ℚ) +
          (∑ k ∈ Ico 1 (m + 1), (Nat.choose (m + 1) k : ℚ)) +
          (Nat.choose (m + 1) (m + 1) : ℚ) := by
        rw [sum_range_succ, sum_range_succ']
        have hIco : ∑ x ∈ range m, (Nat.choose (m + 1) (x + 1) : ℚ) =
            ∑ k ∈ Ico 1 (m + 1), (Nat.choose (m + 1) k : ℚ) := by
          refine sum_nbij (fun x => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [mem_range] at hx; simp only [mem_Ico]; omega
          · intro x₁ _ x₂ _ h; dsimp only at h; omega
          · intro k hk; simp only [mem_coe, mem_Ico] at hk
            exact ⟨k - 1, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
          · intro x _; rfl
        rw [hIco]
        ring
      rw [hsplit, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at hfull
      linarith
    -- Match the `k = 0` term `∑_{r=0}^{1} rStirling2 r (m + 1 - r) (1 - r) = 2`
    have hk0 : ∑ r ∈ range 2, (rStirling2 r (m + 1 - r) (1 - r) : ℚ) = 2 := by
      rw [sum_range_succ, sum_range_one]
      simp; norm_num
    have hcombine :
        (2 : ℚ) ^ (m + 1) +
          (-(∑ k ∈ Ico 1 (m + 1), (Nat.choose (m + 1) k : ℚ)) +
            ∑ k ∈ Ico 1 (m + 1), ∑ r ∈ range (k + 2),
              (rStirling2 r (m + 1 - r) (k + 1 - r) : ℚ)) =
        ∑ k ∈ range (m + 1), ∑ r ∈ range (k + 2),
          (rStirling2 r (m + 1 - r) (k + 1 - r) : ℚ) := by
      rw [sum_range_succ']
      have hIco : ∑ x ∈ range m, ∑ r ∈ range (x + 1 + 2),
            (rStirling2 r (m + 1 - r) (x + 1 + 1 - r) : ℚ) =
          ∑ k ∈ Ico 1 (m + 1), ∑ r ∈ range (k + 2),
            (rStirling2 r (m + 1 - r) (k + 1 - r) : ℚ) := by
        refine sum_nbij (fun x => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_range] at hx; simp only [mem_Ico]; omega
        · intro x₁ _ x₂ _ h; dsimp only at h; omega
        · intro k hk; simp only [mem_coe, mem_Ico] at hk
          exact ⟨k - 1, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
        · intro x _; rfl
      rw [hIco]
      simp only [zero_add]
      rw [hk0]
      linarith [hbin_sum]
    rw [hcombine]
    -- Now prove the natural-number double-sum swap:
    -- `∑_{k=0}^{m} ∑_{r=0}^{k+1} rStirling2 r (m+1-r) (k+1-r) = ∑_{r=0}^{m+1} rBell r (m+1-r)`
    have hnat :
        ∑ k ∈ range (m + 1), ∑ r ∈ range (k + 2), rStirling2 r (m + 1 - r) (k + 1 - r) =
        A347420 (m + 1) := by
      unfold A347420 rBell
      -- Split `r = 0` on both sides: on RHS, `b = 0` has `rStirling2 0 (m+1) 0 = 0^(m+1) = 0`.
      conv_rhs => rw [sum_range_succ']
      have hr0_rhs : ∑ b ∈ range (m + 1 - 0 + 1), rStirling2 0 (m + 1 - 0) b =
          ∑ k ∈ range (m + 1), rStirling2 0 (m + 1) (k + 1) := by
        simp only [Nat.sub_zero]
        rw [sum_range_succ']
        simp [rStirling2_zero_right]
      rw [hr0_rhs]
      have hlhs_r0 :
          ∑ k ∈ range (m + 1), ∑ r ∈ range (k + 2), rStirling2 r (m + 1 - r) (k + 1 - r) =
          (∑ k ∈ range (m + 1), ∑ r ∈ range (k + 1),
            rStirling2 (r + 1) (m + 1 - (r + 1)) (k + 1 - (r + 1))) +
          ∑ k ∈ range (m + 1), rStirling2 0 (m + 1) (k + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_range_succ']
        simp only [Nat.sub_zero]
      rw [hlhs_r0]
      congr 1
      -- Bijection between `{(k, r') | 0 ≤ k ≤ m, 0 ≤ r' ≤ k}` and
      -- `{(r', b) | 0 ≤ r' ≤ m, 0 ≤ b ≤ m - r'}` via `b = k - r'`, inverse `k = r' + b`.
      rw [sum_sigma', sum_sigma']
      refine sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro ⟨k, r'⟩ hp
        simp only [mem_sigma, mem_range] at hp ⊢
        omega
      · intro ⟨k₁, r₁⟩ hp₁ ⟨k₂, r₂⟩ hp₂ heq
        simp only [mem_coe, mem_sigma, mem_range] at hp₁ hp₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨hr, hb⟩
        subst hr
        have : k₁ = k₂ := by omega
        subst this
        rfl
      · intro ⟨r', b⟩ hq
        simp only [mem_coe, mem_sigma, mem_range] at hq
        refine ⟨⟨r' + b, r'⟩, ?_, ?_⟩
        · simp only [mem_coe, mem_sigma, mem_range]; omega
        · simp only [Sigma.mk.injEq, heq_eq_eq]; exact ⟨trivial, by omega⟩
      · intro ⟨k, r'⟩ hp
        simp only [mem_sigma, mem_range] at hp
        dsimp only
        congr 1
        omega
    exact_mod_cast hnat

/-- Natural-number version of Kurkov's conjecture (`A347420 n = 2^n + ∑_{k=1}^{n-1} TNat (n - 1) k`). -/
theorem conjecture_A380179_nat (n : ℕ) :
    2 ^ n + ∑ k ∈ Ico 1 n, TNat (n - 1) k = A347420 n := by
  have hq := conjecture_A380179 n
  have hT : ∑ k ∈ Ico 1 n, T (n - 1) k = ∑ k ∈ Ico 1 n, (TNat (n - 1) k : ℚ) :=
    sum_congr rfl fun k hk => T_eq_TNat (n - 1) k (by rw [mem_Ico] at hk; omega)
  rw [hT] at hq
  exact_mod_cast hq

/-! ### Section 5: Cross-Verification with OEIS A108087 Recurrence -/

/-- Bradley Austin's recurrence (OEIS A108087): `B_{a+1+r, r} = r * B_{a+r, r} + B_{a+1+r, r+1}`. -/
theorem rBell_succ (r a : ℕ) : rBell r (a + 1) = r * rBell r a + rBell (r + 1) a := by
  have hshift : ∀ a b, rStirling2 (r + 1) a b =
      (b + 1) * rStirling2 r a (b + 1) + rStirling2 r a b := by
    intro a
    induction a with
    | zero =>
      intro b
      cases b <;> simp [rStirling2]
    | succ a ih =>
      intro b
      cases b with
      | zero =>
        simp only [rStirling2, ih 0, rStirling2_zero_right]
        ring
      | succ b =>
        simp only [rStirling2, ih (b + 1), ih b]
        ring
  unfold rBell
  rw [sum_range_succ']
  have hsplit :
      ∑ b ∈ range (a + 1), rStirling2 r (a + 1) (b + 1) =
      (∑ b ∈ range (a + 1), r * rStirling2 r a (b + 1)) +
      (∑ b ∈ range (a + 1), rStirling2 (r + 1) a b) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [rStirling2, hshift]
    ring
  rw [hsplit]
  have hr :
      (∑ b ∈ range (a + 1), r * rStirling2 r a (b + 1)) + rStirling2 r (a + 1) 0 =
      r * ∑ b ∈ range (a + 1), rStirling2 r a b := by
    have htail : rStirling2 r a (a + 1) = 0 := rStirling2_eq_zero_of_lt (Nat.lt_succ_self a)
    have h1 : ∑ b ∈ range (a + 1), r * rStirling2 r a (b + 1) + r * rStirling2 r a 0 =
        ∑ b ∈ range (a + 2), r * rStirling2 r a b := by
      conv_rhs => rw [sum_range_succ']
    have h2 : ∑ b ∈ range (a + 2), r * rStirling2 r a b =
        ∑ b ∈ range (a + 1), r * rStirling2 r a b := by
      rw [sum_range_succ, htail, mul_zero, add_zero]
    rw [rStirling2, h1, h2, ← mul_sum]
  omega

end OEIS380179
