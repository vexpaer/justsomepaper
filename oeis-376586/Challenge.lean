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

/-! A master generating-function identity, the Fibonacci first column, vanishing second column, antidiagonal partition counts, rational columns and their recurrence. -/

namespace OEIS376586

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

def f (m : ℕ) : ℕ :=
  if m % 2 = 1 then (m - 1) / 2 else m

noncomputable def P (n k : ℕ) : Polynomial ℤ :=
  match k with
  | 0 => 1
  | k + 1 =>
    if _ : k + 1 ≤ n then
      (-1 : Polynomial ℤ) ^ (n - (k + 1)) * Polynomial.X ^ f (n - k) * P n k + P k k
    else
      0
termination_by (n, k)

noncomputable def G : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => P n n

noncomputable def T (n k : ℕ) : ℤ := (G n).coeff k

def stepSign : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | r + 2 => (-1 : ℤ) ^ r * stepSign (r + 1)

def stepExp : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | r + 2 => stepExp (r + 1) + f (r + 1)

noncomputable def GSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk G

noncomputable def kernelSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun r =>
    if r = 0 then 1 else -((stepSign r : Polynomial ℤ) * Polynomial.X ^ stepExp r)

noncomputable def columnSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => T n k

noncomputable def fibDenom : PowerSeries ℤ :=
  1 - PowerSeries.X - PowerSeries.X ^ 2

noncomputable def fibDenomPoly : Polynomial ℤ :=
  1 - Polynomial.X - Polynomial.X ^ 2

noncomputable def A084610 (m j : ℕ) : ℤ :=
  ((1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ m).coeff j

theorem kernelSeries_mul_GSeries : kernelSeries * GSeries = 1 := by
  sorry

theorem T_col0_eq_fib (n : ℕ) : T n 0 = (Nat.fib (n + 1) : ℤ) := by
  sorry

theorem T_col1_eq_zero (n : ℕ) : T n 1 = 0 := by
  sorry

theorem columnSeries_rational (k : ℕ) :
    ∃ Q : Polynomial ℤ, Q.natDegree ≤ k + 2 * (k / 2) ∧
      fibDenom ^ (k / 2 + 1) * columnSeries k = (Q : PowerSeries ℤ) := by
  sorry

theorem A084610_recurrence (k : ℕ) {n : ℕ} (hn : k ≤ n) :
    ∑ j ∈ Finset.range (2 * (k / 2 + 1) + 1), A084610 (k / 2 + 1) j * T (n + j) k = 0 := by
  sorry

theorem antidiag_sum_eq_partition_card (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), T (n - k) k = (Fintype.card (Nat.Partition n) : ℤ) := by
  sorry

end OEIS376586
