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

/-! A finite r-Stirling decomposition and Kurkov’s row-sum identity, over the rationals and over the naturals. -/

namespace OEIS380179

open Finset

def rStirling2 (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, 0 => r * rStirling2 r a 0
  | a + 1, b + 1 => (b + 1 + r) * rStirling2 r a (b + 1) + rStirling2 r a b

def rBell (r a : ℕ) : ℕ :=
  ∑ b ∈ range (a + 1), rStirling2 r a b

def A347420 (n : ℕ) : ℕ :=
  ∑ r ∈ range (n + 1), rBell r (n - r)

def T (n k : ℕ) : ℚ :=
  -(Nat.choose (n + 1) k : ℚ) +
    ∑ i ∈ range (k + 1), ∑ j ∈ range (i + 2),
      (((i + 1 : ℚ) ^ (n - i + j)) * ((-1 : ℚ) ^ (k - i))) /
        ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ))

def TNat (n k : ℕ) : ℕ :=
  (∑ r ∈ range (k + 2), rStirling2 r (n + 1 - r) (k + 1 - r)) - Nat.choose (n + 1) k

theorem T_eq_rStirling_sum (n k : ℕ) (hkn : k ≤ n) :
    T n k = -(Nat.choose (n + 1) k : ℚ) +
      ∑ r ∈ range (k + 2), (rStirling2 r (n + 1 - r) (k + 1 - r) : ℚ) := by
  sorry

theorem conjecture_A380179 (n : ℕ) :
    (2 : ℚ) ^ n + ∑ k ∈ Ico 1 n, T (n - 1) k = (A347420 n : ℚ) := by
  sorry

theorem conjecture_A380179_nat (n : ℕ) :
    2 ^ n + ∑ k ∈ Ico 1 n, TNat (n - 1) k = A347420 n := by
  sorry

end OEIS380179
