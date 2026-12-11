/-
Copyright 2026 The Formal Conjectures Authors.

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

module

public import Mathlib

@[expose] public section

/-! An independently auditable statement of the results selected below. -/

namespace OeisA326602

open scoped BigOperators
open Finset PowerSeries

noncomputable def geomAlt (d : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun N => if d ∣ N then (-1 : ℤ) ^ (N / d) else 0

noncomputable def termSeries (n : ℕ) : ℤ⟦X⟧ :=
  (X ^ (2 * n) + X) ^ n * (geomAlt (2 * n + 1)) ^ (n + 1)

noncomputable def A : ℤ⟦X⟧ :=
  PowerSeries.mk fun N => ∑ n ∈ range (N + 1), coeff N (termSeries n)

noncomputable def a (n : ℕ) : ℤ :=
  coeff (2 * n) A

theorem coeff_A_odd_eq_zero (n : ℕ) : coeff (2 * n + 1) A = 0 := by
  sorry

theorem conjecture_parity (n : ℕ) : Odd (a n) ↔ ∃ b : ℕ, n = b ^ 2 := by
  sorry

end OeisA326602
