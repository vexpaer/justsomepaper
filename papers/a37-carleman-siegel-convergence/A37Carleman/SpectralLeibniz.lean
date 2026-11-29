import A37Carleman.ForestBlocks
import Mathlib.Algebra.BigOperators.Fin

/-!
# Spectral commutators of concrete tensor blocks

The commutator against the additive spectrum acts as a derivation of ordered
tensor products. This is the local algebraic identity needed for the forest
expansion of the Carleman intertwining relation.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

def wordEigenvalue (lam : Fin N → ℂ) {a : ℕ} (i : Fin a → Fin N) : ℂ :=
  ∑ p : Fin a, lam (i p)

theorem wordEigenvalue_split (lam : Fin N → ℂ) (a b : ℕ)
    (w : Fin (a + b) → Fin N) :
    wordEigenvalue lam w =
      wordEigenvalue lam (tupleSplitEquiv a b w).1 +
        wordEigenvalue lam (tupleSplitEquiv a b w).2 := by
  exact Fin.sum_univ_add (fun p => lam (w p))

theorem tensorMat_entry {a b c d : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (B : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ)
    (i : Fin (a + c) → Fin N) (j : Fin (b + d) → Fin N) :
    tensorMat A B i j =
      A (tupleSplitEquiv a c i).1 (tupleSplitEquiv b d j).1 *
      B (tupleSplitEquiv a c i).2 (tupleSplitEquiv b d j).2 := by
  rfl

/-- Spectral difference acting entrywise on a rectangular matrix. -/
def spectralDifference (lam : Fin N → ℂ) {a b : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ :=
  Matrix.of fun i j => (wordEigenvalue lam i - wordEigenvalue lam j) * A i j

/-- The entrywise operator is exactly the rectangular spectral commutator. -/
theorem spectralDifference_eq (lam : Fin N → ℂ) {a b : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    spectralDifference lam A = spectralBlock lam a * A - A * spectralBlock lam b := by
  classical
  ext i j
  simp only [spectralDifference, Matrix.of_apply, Matrix.sub_apply, spectralBlock,
    Matrix.diagonal_mul, Matrix.mul_diagonal, wordEigenvalue]
  ring

/-- Product rule for spectral differences, with no restrictions on the
rectangular matrices, tensor degrees or eigenvalues. -/
theorem spectralDifference_tensorMat (lam : Fin N → ℂ) {a b c d : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (B : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ) :
    spectralDifference lam (tensorMat A B) =
      tensorMat (spectralDifference lam A) B +
        tensorMat A (spectralDifference lam B) := by
  ext i j
  simp only [spectralDifference, Matrix.of_apply, Matrix.add_apply, tensorMat_entry]
  rw [wordEigenvalue_split lam a c i, wordEigenvalue_split lam b d j]
  ring

/-- Linearity of the spectral commutator across a finite list of blocks. -/
theorem spectralDifference_listSum (lam : Fin N → ℂ) {a b : ℕ}
    (L : List (Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)) :
    spectralDifference lam L.sum = (L.map (spectralDifference lam)).sum := by
  induction L with
  | nil =>
    ext i j
    simp [spectralDifference]
  | cons A L ih =>
    simp only [List.sum_cons, List.map_cons, ← ih]
    ext i j
    simp only [spectralDifference, Matrix.of_apply, Matrix.add_apply]
    ring

/-- Specialization of the verified Sylvester equation to the one-output
coefficient in the forest basis. -/
theorem spectralDifference_psiEntry {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (n : ℕ)
    (i : Fin 1 → Fin N) (w : Fin (n + 2) → Fin N) :
    spectralDifference lam (oneOutputBlock (psiCoefficient lam F (n + 2))) i w =
      psiSource F (psiCoefficient lam F) n (i 0) w := by
  have h := congrArg (fun A : Matrix (Fin N) (Fin (n + 2) → Fin N) ℂ => A (i 0) w)
    (psiCoefficient_sylvester hD F n)
  rw [spectralSylvester_entry] at h
  change (wordEigenvalue lam i - wordEigenvalue lam w) *
    psiCoefficient lam F (n + 2) (i 0) w = _
  simpa [wordEigenvalue, Fin.sum_univ_one] using h

/-- The commutator respects canonical degree transport. -/
theorem spectralDifference_transportBlock (lam : Fin N → ℂ)
    {a b c d : ℕ} (ha : a = c) (hb : b = d)
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    spectralDifference lam (transportBlock ha hb A) =
      transportBlock ha hb (spectralDifference lam A) := by
  subst c
  subst d
  ext i j
  rfl

/-- The commutator of a nonempty forest is the sum of the root contribution
and the commutator of the tail, with canonical degree transport. -/
theorem spectralDifference_forest_cons (lam : Fin N → ℂ)
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (m : ℕ) (c : List ℕ) :
    spectralDifference lam (forestBlock P (m :: c)) =
      transportBlock (by omega : 1 + c.length = c.length + 1)
        (rfl : m + c.sum = m + c.sum)
        (tensorMat (spectralDifference lam (oneOutputBlock (P m))) (forestBlock P c) +
         tensorMat (oneOutputBlock (P m)) (spectralDifference lam (forestBlock P c))) := by
  change spectralDifference lam
      (transportBlock (by omega : 1 + c.length = c.length + 1)
        (rfl : m + c.sum = m + c.sum)
        (tensorMat (oneOutputBlock (P m)) (forestBlock P c))) = _
  rw [spectralDifference_transportBlock, spectralDifference_tensorMat]

/-- The linear coefficient has zero spectral commutator. -/
theorem spectralDifference_psiOne (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    spectralDifference lam (oneOutputBlock (psiCoefficient lam F 1)) = 0 := by
  classical
  ext i w
  change (wordEigenvalue lam i - wordEigenvalue lam w) *
    psiCoefficient lam F 1 (i 0) w = 0
  rw [psiCoefficient_one]
  simp only [wordEigenvalue, Fin.sum_univ_one]
  split_ifs with h
  · rw [h, sub_self, zero_mul]
  · exact mul_zero _

end A37Carleman
