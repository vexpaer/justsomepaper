module
public import Mathlib.Tactic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.GCD
@[expose] public section

namespace HigherOrderFibConvolutions
open Finset Polynomial PowerSeries
def tilingCount (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    (Finset.Icc 1 (min m (n + 1))).attach.sum fun k => tilingCount m (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk := (Finset.mem_Icc.mp k.2).1
  omega

def tInt (m : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (tilingCount m n.toNat : ℤ) else 0

def evenWalks (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n / 2 + 1), tilingCount m (2 * j) * tilingCount m (n - 2 * j)

def oddWalks (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((n + 1) / 2), tilingCount m (2 * j + 1) * tilingCount m (n - (2 * j + 1))

noncomputable def Q_poly (m : ℕ) : Polynomial ℤ :=
  1 - ∑ k ∈ Finset.Icc 1 m, Polynomial.X ^ k

def discMag (m : ℕ) : ℤ :=
  ((m : ℤ) + 1) ^ (m - 1) +
  2 * ∑ r ∈ Finset.Icc 2 m, ((Nat.choose m r : ℤ) * ((m : ℤ) - 1) ^ (r - 2) * ((m : ℤ) + 1) ^ (m - r))

noncomputable def S_poly (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range m, Polynomial.C (((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j) * Polynomial.X ^ j

noncomputable def R_poly (m : ℕ) : Polynomial ℤ :=
  1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ (m + 1)

noncomputable def q_poly (m : ℕ) : Polynomial ℤ :=
  Polynomial.C (((m : ℤ) + 1) * (2 * (m : ℤ)) ^ (m - 2) * (3 * (m : ℤ) - 1)) -
  Polynomial.C (((m : ℤ) + 1) * (2 * (m : ℤ)) ^ (m - 1)) * Polynomial.X

noncomputable def U_raw (m : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X) * (Polynomial.C (((m : ℤ) + 1) ^ 2) * S_poly m) -
  (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m) +
  q_poly m * Polynomial.derivative (Q_poly m)

noncomputable def V_raw (m : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X) *
    (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m) -
  q_poly m * Q_poly m

noncomputable def U_poly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ (U_raw m).support, Polynomial.C ((U_raw m).coeff k / ((m : ℤ) - 1) ^ 2) * Polynomial.X ^ k

noncomputable def V_poly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ (V_raw m).support, Polynomial.C ((V_raw m).coeff k / ((m : ℤ) - 1) ^ 2) * Polynomial.X ^ k

def D_min (m : ℕ) : ℤ :=
  if m % 2 = 0 then discMag m else discMag m / (2 : ℤ) ^ (m - 2)

open Finset Polynomial PowerSeries
theorem odd_length_even_eq_odd (m k : ℕ) :
    evenWalks m (2 * k + 1) = oddWalks m (2 * k + 1) := by sorry
theorem even_sub_odd_formula (m k : ℕ) :
    (evenWalks m (2 * k) : ℤ) - (oddWalks m (2 * k) : ℤ) =
    ∑ j ∈ Finset.range (k + 1), (tilingCount (m / 2) (k - j) : ℤ) * (tilingCount m (2 * j) : ℤ) := by sorry
theorem tribonacci_even_sub_odd (k : ℕ) :
    (evenWalks 3 (2 * k) : ℤ) - (oddWalks 3 (2 * k) : ℤ) =
    ∑ j ∈ Finset.range (k + 1), (tilingCount 3 (2 * j) : ℤ) := by sorry
theorem discMag_mul_sq (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℤ) - 1) ^ 2 * discMag m = 2 ^ (m + 1) * (m : ℤ) ^ m - ((m : ℤ) + 1) ^ (m + 1) := by sorry
theorem bezout_identity_Q (m : ℕ) (hm : 2 ≤ m) :
    U_poly m * Q_poly m + V_poly m * Polynomial.derivative (Q_poly m) = -Polynomial.C (discMag m) := by sorry
theorem self_convolution_discriminant_identity (m n : ℕ) (hm : 2 ≤ m) :
    discMag m * (∑ i ∈ Finset.range (n + 1), (tilingCount m i : ℤ) * (tilingCount m (n - i) : ℤ)) =
    ∑ k ∈ Finset.range m, (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) -
    ∑ k ∈ Finset.range (m - 1), (U_poly m).coeff k * tInt m ((n : ℤ) - k) := by sorry
theorem minimal_denominator_coprime (m : ℕ) (hm : 2 ≤ m) :
    IsCoprime (if m % 2 = 0 then (2 * (m : ℤ)) ^ (m - 2) else (m : ℤ) ^ (m - 2)) (D_min m) := by sorry
theorem slavik_denominators :
    discMag 2 = 5 ∧ D_min 2 = 5 ∧
    discMag 3 = 44 ∧ D_min 3 = 22 ∧
    discMag 4 = 563 ∧ D_min 4 = 563 ∧
    discMag 5 = 9584 ∧ D_min 5 = 1198 ∧
    discMag 6 = 205937 ∧ D_min 6 = 205937 := by sorry
theorem self_convolution_minimal_denominator_identity (m n : ℕ) (hm : 2 ≤ m) :
    let g : ℤ := if m % 2 = 0 then 1 else (2 : ℤ) ^ (m - 2)
    D_min m * (∑ i ∈ Finset.range (n + 1), (tilingCount m i : ℤ) * (tilingCount m (n - i) : ℤ)) =
    ∑ k ∈ Finset.range m, ((V_poly m).coeff k / g) * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) -
    ∑ k ∈ Finset.range (m - 1), ((U_poly m).coeff k / g) * tInt m ((n : ℤ) - k) := by sorry
end HigherOrderFibConvolutions
