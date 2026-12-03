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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The Alexandersson polynomial recurrence, and the identity between the row sums and OEIS A053871. -/

namespace OEIS395454

open Finset Polynomial

def E2 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
    ((k + 2 : ℕ) : ℤ) * E2 n (k + 1) + (2 * ((n + 1 : ℕ) : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) * E2 n k

def T_param (lam : ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n then
    ∑ j ∈ Finset.range (n + 1), lam ^ (n - j) * (Nat.choose n j : ℤ) * E2 j (n - k)
  else 0

noncomputable def P_param (lam : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (T_param lam n k) * Polynomial.X ^ k

def T_A395454 (n k : ℕ) : ℤ := T_param (-1) n k

noncomputable def P_A395454 (n : ℕ) : Polynomial ℤ := P_param (-1) n

noncomputable def P_Alex (n : ℕ) : Polynomial ℤ := P_A395454 (n - 1)

def A053871 : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => 2 * ((n + 1 : ℕ) : ℤ) * (A053871 (n + 1) + A053871 n)

theorem alexandersson_conjecture_A395454 {n : ℕ} (hn : 3 ≤ n) :
    P_Alex n =
      (Polynomial.C (n : ℤ) - Polynomial.C 2 * Polynomial.X + Polynomial.C (n : ℤ) * Polynomial.X - Polynomial.C 2) *
          P_Alex (n - 1)
        + (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (P_Alex (n - 1))
        + Polynomial.X * Polynomial.C (2 * (n : ℤ) - 4) * P_Alex (n - 2) := by
  sorry

theorem rowSum_A395454_eq_A053871 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T_A395454 n k = A053871 n := by
  sorry

end OEIS395454
