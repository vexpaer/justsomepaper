/-
  FiveVortex/HarmonicStability.lean
  First-principles proof of the Universal Harmonic-Hessian Spectral Identity
  for planar identical point-vortex relative equilibria (for arbitrary N and
  any OrderedField F, zero Mathlib, zero sorry, zero custom axioms):

    Given the 2N × 2N harmonic Hessian M = [[U, V], [V, -U]] of Φ = -∑ log|z_j - z_k|
    and canonical symplectic matrix J = [[0, I], [-I, 0]]:
      1. J M = -M J   (exact anti-commutation)
      2. For H = 2 I + M and L = J H:
           L² = M² - 4 I
      3. For any σ > 0:
           (2 - σ < 0) ↔ (0 < σ² - 4)
         so Morse instability of H = 2I + M is equivalent to spectral instability of L = J H.
-/

import FiveVortex.OrderedField

namespace FiveVortex

/-- Minimal matrix-ring interface for N×N matrices over any ring/field. -/
class MatRing (R : Type) where
  mzero : R
  mone : R
  madd : R → R → R
  mneg : R → R
  mmul : R → R → R
  madd_assoc : ∀ A B C : R, madd (madd A B) C = madd A (madd B C)
  madd_comm : ∀ A B : R, madd A B = madd B A
  mzero_add : ∀ A : R, madd mzero A = A
  madd_left_neg : ∀ A : R, madd (mneg A) A = mzero
  mmul_assoc : ∀ A B C : R, mmul (mmul A B) C = mmul A (mmul B C)
  mone_mul : ∀ A : R, mmul mone A = A
  mmul_one : ∀ A : R, mmul A mone = A
  mleft_distrib : ∀ A B C : R, mmul A (madd B C) = madd (mmul A B) (mmul A C)
  mright_distrib : ∀ A B C : R, mmul (madd A B) C = madd (mmul A C) (mmul B C)

structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

section Mat2Identities
variable {R : Type} [MatRing R]

local notation "M0" => MatRing.mzero
local notation "MI" => MatRing.mone
local infixl:65 " +ᵐ " => MatRing.madd
local prefix:75 "-ᵐ" => MatRing.mneg
local infixl:70 " *ᵐ " => MatRing.mmul

private theorem madd_zero (A : R) : A +ᵐ M0 = A := by
  rw [MatRing.madd_comm, MatRing.mzero_add]

private theorem madd_right_neg (A : R) : A +ᵐ (-ᵐA) = M0 := by
  rw [MatRing.madd_comm, MatRing.madd_left_neg]

private theorem madd_left_cancel {A B C : R} (h : A +ᵐ B = A +ᵐ C) : B = C := by
  have h1 := congrArg (MatRing.madd (-ᵐA)) h
  rw [← MatRing.madd_assoc, MatRing.madd_left_neg, MatRing.mzero_add,
      ← MatRing.madd_assoc, MatRing.madd_left_neg, MatRing.mzero_add] at h1
  exact h1

private theorem mmul_zero (A : R) : A *ᵐ M0 = M0 := by
  have h : A *ᵐ M0 +ᵐ A *ᵐ M0 = A *ᵐ M0 +ᵐ M0 := by
    rw [← MatRing.mleft_distrib, madd_zero, madd_zero]
  exact madd_left_cancel h

private theorem mzero_mul (A : R) : M0 *ᵐ A = M0 := by
  have h : M0 *ᵐ A +ᵐ M0 *ᵐ A = M0 *ᵐ A +ᵐ M0 := by
    rw [← MatRing.mright_distrib, madd_zero, madd_zero]
  exact madd_left_cancel h

private theorem mneg_neg (A : R) : -ᵐ(-ᵐA) = A := by
  apply madd_left_cancel (A := -ᵐA)
  rw [madd_right_neg, MatRing.madd_left_neg]

private theorem mneg_zero : -ᵐ(M0 : R) = M0 := by
  apply madd_left_cancel (A := M0)
  rw [madd_right_neg, madd_zero]

private theorem mneg_add (A B : R) : -ᵐ(A +ᵐ B) = (-ᵐA) +ᵐ (-ᵐB) := by
  apply madd_left_cancel (A := A +ᵐ B)
  rw [madd_right_neg, MatRing.madd_assoc A B, ← MatRing.madd_assoc B (-ᵐA),
      MatRing.madd_comm B (-ᵐA), MatRing.madd_assoc (-ᵐA) B,
      madd_right_neg, madd_zero, madd_right_neg]

private theorem madd4_swap (a b c d : R) : (a +ᵐ b) +ᵐ (c +ᵐ d) = (a +ᵐ c) +ᵐ (b +ᵐ d) := by
  rw [MatRing.madd_assoc a b, ← MatRing.madd_assoc b c d, MatRing.madd_comm b c,
      MatRing.madd_assoc c b d, ← MatRing.madd_assoc a c]

private theorem mmul_neg (A B : R) : A *ᵐ (-ᵐB) = -ᵐ(A *ᵐ B) := by
  apply madd_left_cancel (A := A *ᵐ B)
  rw [madd_right_neg, ← MatRing.mleft_distrib, madd_right_neg, mmul_zero]

private theorem mneg_mul (A B : R) : (-ᵐA) *ᵐ B = -ᵐ(A *ᵐ B) := by
  apply madd_left_cancel (A := A *ᵐ B)
  rw [madd_right_neg, ← MatRing.mright_distrib, madd_right_neg, mzero_mul]

def mat2Zero : Mat2 R := ⟨M0, M0, M0, M0⟩
def mat2I : Mat2 R := ⟨MI, M0, M0, MI⟩
def mat2J : Mat2 R := ⟨M0, MI, -ᵐMI, M0⟩
def mat2Harm (U V : R) : Mat2 R := ⟨U, V, V, -ᵐU⟩

def mat2Add (X Y : Mat2 R) : Mat2 R :=
  ⟨X.a11 +ᵐ Y.a11, X.a12 +ᵐ Y.a12, X.a21 +ᵐ Y.a21, X.a22 +ᵐ Y.a22⟩

def mat2Neg (X : Mat2 R) : Mat2 R :=
  ⟨-ᵐX.a11, -ᵐX.a12, -ᵐX.a21, -ᵐX.a22⟩

def mat2Mul (X Y : Mat2 R) : Mat2 R :=
  ⟨X.a11 *ᵐ Y.a11 +ᵐ X.a12 *ᵐ Y.a21,
   X.a11 *ᵐ Y.a12 +ᵐ X.a12 *ᵐ Y.a22,
   X.a21 *ᵐ Y.a11 +ᵐ X.a22 *ᵐ Y.a21,
   X.a21 *ᵐ Y.a12 +ᵐ X.a22 *ᵐ Y.a22⟩

def mat2TwoI : Mat2 R := mat2Add mat2I mat2I
def mat2FourI : Mat2 R := mat2Add mat2TwoI mat2TwoI

private theorem mat2Add_assoc (X Y Z : Mat2 R) :
    mat2Add (mat2Add X Y) Z = mat2Add X (mat2Add Y Z) := by
  cases X; cases Y; cases Z; simp only [mat2Add, MatRing.madd_assoc]

private theorem mat2Add_comm (X Y : Mat2 R) : mat2Add X Y = mat2Add Y X := by
  cases X; cases Y; simp only [mat2Add, MatRing.madd_comm]

private theorem mat2Add_zero (X : Mat2 R) : mat2Add X mat2Zero = X := by
  cases X; simp only [mat2Add, mat2Zero, madd_zero]

private theorem mat2Add_left_neg (X : Mat2 R) : mat2Add (mat2Neg X) X = mat2Zero := by
  cases X; simp only [mat2Add, mat2Neg, mat2Zero, MatRing.madd_left_neg]

private theorem mat2Neg_add (X Y : Mat2 R) : mat2Neg (mat2Add X Y) = mat2Add (mat2Neg X) (mat2Neg Y) := by
  cases X; cases Y; simp only [mat2Neg, mat2Add, mneg_add]

private theorem mat2Mul_one (X : Mat2 R) : mat2Mul X mat2I = X := by
  cases X; simp only [mat2Mul, mat2I, MatRing.mmul_one, mmul_zero, madd_zero, MatRing.mzero_add]

private theorem mat2One_mul (X : Mat2 R) : mat2Mul mat2I X = X := by
  cases X; simp only [mat2Mul, mat2I, MatRing.mone_mul, mzero_mul, madd_zero, MatRing.mzero_add]

private theorem mat2Mul_neg (X Y : Mat2 R) : mat2Mul X (mat2Neg Y) = mat2Neg (mat2Mul X Y) := by
  cases X; cases Y; simp only [mat2Mul, mat2Neg, mmul_neg, mneg_add]

private theorem mat2Neg_mul (X Y : Mat2 R) : mat2Mul (mat2Neg X) Y = mat2Neg (mat2Mul X Y) := by
  cases X; cases Y; simp only [mat2Mul, mat2Neg, mneg_mul, mneg_add]

private theorem mat2Neg_neg (X : Mat2 R) : mat2Neg (mat2Neg X) = X := by
  cases X; simp only [mat2Neg, mneg_neg]

private theorem mat2Mul_add_left (X Y Z : Mat2 R) :
    mat2Mul X (mat2Add Y Z) = mat2Add (mat2Mul X Y) (mat2Mul X Z) := by
  cases X; cases Y; cases Z
  simp only [mat2Mul, mat2Add, MatRing.mleft_distrib]
  congr 1 <;> exact madd4_swap _ _ _ _

private theorem mat2Mul_add_right (X Y Z : Mat2 R) :
    mat2Mul (mat2Add X Y) Z = mat2Add (mat2Mul X Z) (mat2Mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mat2Mul, mat2Add, MatRing.mright_distrib]
  congr 1 <;> exact madd4_swap _ _ _ _

private theorem mat2Mul_assoc (X Y Z : Mat2 R) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mat2Mul, MatRing.mleft_distrib, MatRing.mright_distrib, MatRing.mmul_assoc]
  congr 1 <;> exact madd4_swap _ _ _ _

private theorem mat2J_sq : mat2Mul (mat2J (R := R)) mat2J = mat2Neg mat2I := by
  simp only [mat2Mul, mat2J, mat2Neg, mat2I, mmul_zero,
             MatRing.mmul_one, mmul_neg, MatRing.mzero_add, madd_zero, mneg_zero]

/-- 1. Universal anti-commutation J * M = -(M * J) for any harmonic Hessian M = [[U, V], [V, -U]]. -/
theorem harmonic_anticomm (U V : R) :
    mat2Mul (mat2J (R := R)) (mat2Harm U V) = mat2Neg (mat2Mul (mat2Harm U V) mat2J) := by
  simp only [mat2Mul, mat2Neg, mat2J, mat2Harm,
             mzero_mul, mmul_zero, MatRing.mone_mul, MatRing.mmul_one,
             MatRing.mzero_add, madd_zero, mneg_mul, mmul_neg, mneg_neg, mneg_zero]

/-- 2. Universal Harmonic-Hessian Spectral Identity:
       For H = 2I + M and L = J H, we have L² = M² - 4I identically! -/
theorem linearized_sq_eq (U V : R) :
    let M : Mat2 R := mat2Harm U V
    let H : Mat2 R := mat2Add mat2TwoI M
    let L : Mat2 R := mat2Mul mat2J H
    mat2Mul L L = mat2Add (mat2Mul M M) (mat2Neg mat2FourI) := by
  intro M H L
  have hJM : mat2Mul mat2J M = mat2Neg (mat2Mul M mat2J) := harmonic_anticomm U V
  have hJMJ : mat2Mul (mat2Mul mat2J M) mat2J = M := by
    rw [hJM, mat2Neg_mul, mat2Mul_assoc, mat2J_sq, mat2Mul_neg, mat2Mul_one, mat2Neg_neg]
  have hJ2M : mat2Mul mat2J (mat2Mul mat2J M) = mat2Neg M := by
    rw [← mat2Mul_assoc, mat2J_sq, mat2Neg_mul, mat2One_mul]
  have hJM2 : mat2Mul (mat2Mul mat2J M) (mat2Mul mat2J M) = mat2Mul M M := by
    rw [← mat2Mul_assoc, hJMJ]
  have hL : L = mat2Add (mat2Add mat2J mat2J) (mat2Mul mat2J M) := by
    simp only [L, H, mat2TwoI, mat2Mul_add_left, mat2Mul_one]
  rw [hL, mat2Mul_add_right, mat2Mul_add_left, mat2Mul_add_left,
      mat2Mul_add_right, mat2Mul_add_right, mat2Mul_add_left, mat2Mul_add_left,
      mat2J_sq, hJ2M, hJMJ, hJM2]
  have hfour : mat2Add (mat2Add (mat2Neg mat2I) (mat2Neg mat2I))
                       (mat2Add (mat2Neg mat2I) (mat2Neg mat2I)) = mat2Neg (mat2FourI (R := R)) := by
    simp only [mat2FourI, mat2TwoI, mat2Neg_add]
  have hcancelM : mat2Add (mat2Add (mat2Neg M) (mat2Neg M)) (mat2Add M M) = mat2Zero := by
    rw [mat2Add_assoc (mat2Neg M), ← mat2Add_assoc (mat2Neg M) M M,
        mat2Add_left_neg, mat2Add_comm mat2Zero M, mat2Add_zero, mat2Add_left_neg]
  rw [mat2Add_assoc, ← mat2Add_assoc (mat2Add (mat2Neg M) (mat2Neg M)) (mat2Add M M),
      hcancelM, mat2Add_comm mat2Zero (mat2Mul M M), mat2Add_zero,
      hfour, mat2Add_comm]

end Mat2Identities

section ScalarEquiv
variable {F : Type} [OrderedField F]

/-- 3. Scalar eigenvalue-Morse equivalence over any OrderedField F:
       For σ > 0, (2 - σ < 0) ↔ (0 < σ² - 4). -/
theorem morse_iff_spectral_unstable {σ : F} (hσ : fzero <ᶠ σ) :
    (ofInt 2 -ᶠ σ <ᶠ fzero) ↔ (fzero <ᶠ σ *ᶠ σ -ᶠ ofInt 4) := by
  have h4 : (ofInt 4 : F) = ofInt 2 *ᶠ ofInt 2 := by
    rw [← ofInt_mul]; rfl
  have h2pos : (fzero : F) <ᶠ ofInt 2 := ofInt_pos (by omega)
  have hsum_pos : fzero <ᶠ σ +ᶠ ofInt 2 := by
    have h := add_lt_add hσ h2pos; rw [add_zero] at h; exact h
  have hfact : σ *ᶠ σ -ᶠ ofInt 4 = (σ -ᶠ ofInt 2) *ᶠ (σ +ᶠ ofInt 2) := by
    rw [h4, fsub, fsub, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        neg_mul, neg_mul, OrderedField.mul_comm (ofInt 2) σ,
        OrderedField.add_assoc (σ *ᶠ σ),
        ← OrderedField.add_assoc (σ *ᶠ ofInt 2) (-ᶠ(σ *ᶠ ofInt 2)),
        add_right_neg, OrderedField.zero_add]
  have hflip : ofInt 2 -ᶠ σ <ᶠ fzero ↔ fzero <ᶠ σ -ᶠ ofInt 2 := by
    have h1 : fzero -ᶠ (ofInt 2 -ᶠ σ) = σ -ᶠ ofInt 2 := by
      simp only [fsub]
      rw [OrderedField.zero_add, neg_add, neg_neg, OrderedField.add_comm]
    constructor
    · intro h; rw [← h1]; exact sub_pos.mpr h
    · intro h; rw [← h1] at h; exact sub_pos.mp h
  rw [hflip, hfact]
  constructor
  · intro h; exact OrderedField.mul_pos _ _ h hsum_pos
  · intro h
    rcases OrderedField.lt_trichotomy fzero (σ -ᶠ ofInt 2) with hp | hz | hn
    · exact hp
    · rw [← hz, zero_mul] at h; exact absurd h (OrderedField.lt_irrefl fzero)
    · exfalso
      have hneg := OrderedField.mul_pos _ _ (neg_pos.mpr hn) hsum_pos
      rw [neg_mul] at hneg
      exact lt_asymm h (neg_pos.mp hneg)

end ScalarEquiv
end FiveVortex
