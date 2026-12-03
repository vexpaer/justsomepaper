module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic

@[expose] public section

/-! The unconditional eighth-root subadditivity of the four-replica functional on Hermitian matrices. The full E27 conjecture and conditional later bounds are outside scope. -/

namespace E27NonlocalMagic

open Finset Matrix Complex

lemma xor_lt_two_pow {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a ^^^ b < 2 ^ n :=
  Nat.xor_lt_two_pow ha hb

def fxor {n : ℕ} (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨x.1 ^^^ y.1, xor_lt_two_pow x.2 y.2⟩

noncomputable def psi4 (n : ℕ)
    (X1 X2 X3 X4 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (p q : Fin (2 ^ n) × Fin (2 ^ n)) : ℂ :=
  ((2 ^ n : ℕ) : ℂ)⁻¹ *
    ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      X1 x y * X2 (fxor x p.1) (fxor y q.1) *
      X3 (fxor x p.2) (fxor y q.2) *
      X4 (fxor (fxor x p.1) p.2) (fxor (fxor y q.1) q.2)

noncomputable def G4 (n : ℕ)
    (X1 X2 X3 X4 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  ((2 ^ n : ℕ) : ℝ) ^ 2 *
    ∑ p : Fin (2 ^ n) × Fin (2 ^ n), ∑ q : Fin (2 ^ n) × Fin (2 ^ n),
      ‖psi4 n X1 X2 X3 X4 p q‖ ^ 2

noncomputable def G_mat (n : ℕ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  G4 n N N N N

theorem G_mat_eighth_root_subadd (n : ℕ)
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (G_mat n (A + B)) ^ ((1 : ℝ) / 8) ≤
      (G_mat n A) ^ ((1 : ℝ) / 8) + (G_mat n B) ^ ((1 : ℝ) / 8) := by
  sorry

end E27NonlocalMagic
