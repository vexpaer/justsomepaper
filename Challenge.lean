module

/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open PowerSeries Finset BigOperators

namespace SprugnoliProductionMatrix


noncomputable section

section Definitions

variable {R : Type*} [CommRing R]

/-- A lower-triangular infinite matrix indexed by `ℕ × ℕ`. -/
def IsLowerTriangular (M : ℕ → ℕ → R) : Prop :=
  ∀ n k, n < k → M n k = 0

/-- The two-striped production matrix `P(z, a, b)` of equation (10) in Barry (2026). -/
def twoStripedProd (z a b : ℕ → R) (i k : ℕ) : R :=
  match k with
  | 0 => z i
  | k' + 1 =>
    if k' % 2 = 0 then
      if k' ≤ i then a (i - k') else 0
    else
      if k' ≤ i then b (i - k') else 0

/-- The production matrix recurrence `M * P = M̄` for a lower-triangular matrix `M`. -/
def HasProductionMatrix (M P : ℕ → ℕ → R) : Prop :=
  ∀ n k, M (n + 1) k = ∑ i ∈ Finset.range (n + 1), M n i * P i k

/-- Generating function of column `k` of a matrix `M`. -/
def colGF (M : ℕ → ℕ → R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun n => M n k)

/-- A formal power series is even if all its odd-indexed coefficients vanish. -/
def IsEvenSeries (f : PowerSeries R) : Prop :=
  ∀ k, PowerSeries.coeff (2 * k + 1) f = 0

/-- A formal power series is odd if all its even-indexed coefficients vanish. -/
def IsOddSeries (f : PowerSeries R) : Prop :=
  ∀ k, PowerSeries.coeff (2 * k) f = 0

/-- A generalized Sprugnoli array `(g, f1, u)` with `g ∈ F_0`, `f1 ∈ F_1`, `u ∈ F_2`. -/
def IsGenSprugnoli (M : ℕ → ℕ → R) (g f1 u : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 g ≠ 0 ∧
  PowerSeries.coeff 0 f1 = 0 ∧ PowerSeries.coeff 1 f1 ≠ 0 ∧
  PowerSeries.coeff 0 u = 0 ∧ PowerSeries.coeff 1 u = 0 ∧ PowerSeries.coeff 2 u ≠ 0 ∧
  (∀ m, colGF M (2 * m) = g * u ^ m) ∧
  (∀ m, colGF M (2 * m + 1) = g * f1 * u ^ m)

/-- A Sprugnoli array `(g, f1, f2)` per Definition 3 of Barry (2026):
`g ∈ F_0`, `f1 ∈ F_1`, `f2 ∈ F_1` odd, with columns `g * (X * f2)^m` and
`g * f1 * (X * f2)^m`. -/
def IsSprugnoli (M : ℕ → ℕ → R) (g f1 f2 : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 g ≠ 0 ∧
  PowerSeries.coeff 0 f1 = 0 ∧ PowerSeries.coeff 1 f1 ≠ 0 ∧
  PowerSeries.coeff 0 f2 = 0 ∧ PowerSeries.coeff 1 f2 ≠ 0 ∧
  IsOddSeries f2 ∧
  (∀ m, colGF M (2 * m) = g * (PowerSeries.X * f2) ^ m) ∧
  (∀ m, colGF M (2 * m + 1) = g * f1 * (PowerSeries.X * f2) ^ m)

/-- Even bisection composition `c^e(u) = ∑ r, c(2r) u^r` (well-defined when `coeff 0 u = 0`). -/
def compEven (c : ℕ → R) (u : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n + 1), c (2 * r) * PowerSeries.coeff n (u ^ r))

/-- Odd bisection composition `c^o(u) = ∑ r, c(2r+1) u^r` (well-defined when `coeff 0 u = 0`). -/
def compOdd (c : ℕ → R) (u : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n + 1), c (2 * r + 1) * PowerSeries.coeff n (u ^ r))

end Definitions
end
end SprugnoliProductionMatrix

/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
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
