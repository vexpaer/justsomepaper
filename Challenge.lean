module

/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
public import Defs

@[expose] public section

open PowerSeries Finset BigOperators

namespace SprugnoliProductionMatrix

section
variable {R : Type*} [CommRing R]

theorem conjecture_38 [IsDomain R] {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0)
    (hpar : ∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) :
    ∃ g f1 f2, IsSprugnoli M g f1 f2 := by
  sorry

theorem sprugnoli_iff_twoStriped_even [IsDomain R] {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0) :
    (∃ g f1 f2, IsSprugnoli M g f1 f2) ↔ (∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) := by
  sorry

theorem integer_sprugnoli_of_twoStriped {M : ℕ → ℕ → ℤ} {z a b : ℕ → ℤ}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0)
    (hpar : ∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) :
    ∃ g f1 f2 : PowerSeries ℤ, IsSprugnoli M g f1 f2 := by
  sorry

end
end SprugnoliProductionMatrix
