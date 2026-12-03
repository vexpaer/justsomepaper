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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! Over the natural numbers, for d dividing 24 and positive e, the least positive eventual period modulo d·5^e is 4·5^(e−1). This entry selects the natural-number theorem. -/

namespace OEIS395523



def isEventualPeriod (n p : ℕ) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x : ℕ, Nat.fib^[m + p] x ≡ Nat.fib^[m] x [MOD n]

theorem conjecture2_A395523 {d e p : ℕ} (hd : d ∣ 24) (he : 1 ≤ e) :
    isEventualPeriod (d * 5 ^ e) p ↔ 4 * 5 ^ (e - 1) ∣ p := by
  sorry

theorem conjecture2_A395523_minimal {d e : ℕ} (hd : d ∣ 24) (he : 1 ≤ e) :
    isEventualPeriod (d * 5 ^ e) (4 * 5 ^ (e - 1)) ∧
      ∀ p : ℕ, 0 < p → isEventualPeriod (d * 5 ^ e) p → 4 * 5 ^ (e - 1) ≤ p := by
  sorry

end OEIS395523
