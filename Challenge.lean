/-
Copyright 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib

@[expose] public section

/-! An independently auditable statement of the results selected below. -/

namespace OEIS371798

open scoped BigOperators
open Finset PowerSeries

noncomputable def catSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

noncomputable def sqrtSeries : PowerSeries ℚ :=
  1 - 2 * X * catSeries

def aSeq (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      ∑ k ∈ range ((n + 1) / 2 + 1),
        q ^ k * ((2 * (n + 1) - 2 * k - 1).choose (n + 1 - 2 * k) : ℚ)

noncomputable def aSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (aSeq q)

noncomputable def A371798Series : PowerSeries ℚ := aSeries (-1)

theorem aSeries_linear_eq (q : ℚ) :
    (PowerSeries.C q * (1 - 4 * X) +
      (2 - PowerSeries.C q + 2 * PowerSeries.C q * X) * sqrtSeries) * aSeries q =
      1 + sqrtSeries := by
  sorry

theorem conjecture_spezia_a371798 :
    (A371798Series - 1) *
      ((2 - 11 * X + 14 * X ^ 2 - 8 * X ^ 3) + (2 - 3 * X) * sqrtSeries) =
      X * (4 - 10 * X + 8 * X ^ 2) := by
  sorry

end OEIS371798
