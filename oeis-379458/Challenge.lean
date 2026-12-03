/-
Copyright 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

@[expose] public section

/-! An independently auditable statement of the results selected below. -/

namespace OEIS379458

open scoped BigOperators
open Finset PowerSeries

noncomputable def fderivPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

def A_gen (c : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, k =>
      A_gen c n (k + 1) +
        c * ((k + 1).factorial : ℚ) * ∑ j ∈ range (k + 1), A_gen c n j / (j.factorial : ℚ)

def A379458 (n k : ℕ) : ℚ := A_gen 2 n k

theorem conjecture_kurkov_a379458 {φ H : PowerSeries ℚ}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hφ : (1 - φ) * fderivPS φ = 1 + φ)
    (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : fderivPS H = fderivPS φ * H) (n : ℕ) :
    A379458 n 0 = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) H := by
  sorry

end OEIS379458
