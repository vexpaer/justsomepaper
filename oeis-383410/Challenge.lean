/-
Copyright 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

@[expose] public section

/-! An independently auditable statement of the results selected below. -/

namespace OEIS383410

open scoped BigOperators
open Finset PowerSeries

def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => (m + 1) * stirling2 n (m + 1) + stirling2 n m

def A_gen (r : ℕ) : ℕ → ℕ → ℕ
  | 0, k => r ^ k
  | n + 1, k =>
      ∑ i ∈ (range (n + 1)).attach, ∑ j ∈ range (k + 2),
        n.choose i.1 * (k + 1).choose j * A_gen r i.1 j
termination_by n _ => n
decreasing_by
  exact Finset.mem_range.mp i.2

def A383410 (n k : ℕ) : ℕ := A_gen 1 n k

noncomputable def egfCol0 (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (A_gen r n 0 : ℚ) / (n.factorial : ℚ)

theorem A_gen_eq_closed_form (r : ℕ) (n : ℕ) : ∀ (k : ℕ),
    A_gen r n k =
      ∑ m ∈ range (n + 1), (m + r).choose r * m.factorial * stirling2 n m * (m + r) ^ k := by
  sorry

theorem egfCol0_mul_two_sub_exp_pow : ∀ (r : ℕ),
    egfCol0 r * (2 - PowerSeries.exp ℚ) ^ (r + 1) = 1 := by
  sorry

theorem conjecture_kurkov_a383410_egf :
    (PowerSeries.mk fun n => (A383410 n 0 : ℚ) / (n.factorial : ℚ)) *
      (2 - PowerSeries.exp ℚ) ^ 2 = 1 := by
  sorry

end OEIS383410
