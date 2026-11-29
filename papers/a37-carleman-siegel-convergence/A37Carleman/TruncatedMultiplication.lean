import A37Carleman.ForestBlocks

/-!
# Entrywise multiplication for the concrete truncated matrices

The finite matrix is indexed by a sigma type of positive tensor degrees.
Its multiplication involves only the diagonal and immediate successor degree.
This reduces the finite intertwining equation to a concrete block identity.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

set_option maxHeartbeats 2000000

variable {N k : ℕ}

/-- Eigenvalue sum at a concrete finite tensor coordinate. -/
def truncatedEigenvalue (lam : Fin N → ℂ) (i : TruncatedIndex N k) : ℂ :=
  ∑ r : Fin (i.1.val + 1), lam (i.2 r)

/-- Multiplication of assembled blocks is precisely the sum of rectangular
block products over the intermediate positive degree. -/
theorem assembleBlocks_mul_apply
    (P Q : (a b : ℕ) → Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (i j : TruncatedIndex N k) :
    (assembleBlocks (k := k) P * assembleBlocks Q) i j =
      ∑ l : Fin k, (P (i.1.val + 1) (l.val + 1) *
        Q (l.val + 1) (j.1.val + 1)) i.2 j.2 := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  rfl

/-- The upper diagonal part of a product has only one possibly nonzero
degree in its intermediate sum. -/
theorem truncatedCarleman_mul_apply {J : Type*}
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (V : Matrix (TruncatedIndex N k) J ℂ) (i : TruncatedIndex N k) (j : J) :
    (truncatedCarlemanMatrix lam F k * V) i j =
      truncatedEigenvalue lam i * V i j +
        if h : i.1.val + 1 < k then
          ∑ w : Fin (i.1.val + 2) → Fin N,
            quadraticBlock F (i.1.val + 1) i.2 w *
              V ⟨⟨i.1.val + 1, h⟩, w⟩ j
        else 0 := by
  classical
  unfold truncatedCarlemanMatrix
  rw [Matrix.add_mul, Matrix.add_apply]
  unfold truncatedSpectralMatrix truncatedEigenvalue
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_sigma]
  congr 1
  by_cases h : i.1.val + 1 < k
  · rw [dif_pos h]
    let l : Fin k := ⟨i.1.val + 1, h⟩
    rw [Finset.sum_eq_single l]
    · change (∑ w : Fin (l.val + 1) → Fin N,
          (if hs : i.1.val + 2 = l.val + 1 then
            quadraticBlock F (i.1.val + 1) i.2 (fun r => w (Fin.cast hs r))
           else 0) * V ⟨l, w⟩ j) = _
      apply Finset.sum_congr rfl
      intro w _
      have hs : i.1.val + 2 = l.val + 1 := rfl
      rw [dif_pos hs]
      rfl
    · intro l' _ hn
      apply Finset.sum_eq_zero
      intro w _
      have hs : i.1.val + 2 ≠ l'.val + 1 := by
        intro he
        apply hn
        apply Fin.ext
        change l'.val = i.1.val + 1
        omega
      change (if hs' : i.1.val + 2 = l'.val + 1 then
        quadraticBlock F (i.1.val + 1) i.2 (fun r => w (Fin.cast hs' r))
        else 0) * V ⟨l', w⟩ j = 0
      rw [dif_neg hs, zero_mul]
    · intro hn
      exact False.elim (hn (Finset.mem_univ l))
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro w _
    have hs : i.1.val + 2 ≠ l.val + 1 := by
      have hl := l.isLt
      omega
    change (if hs' : i.1.val + 2 = l.val + 1 then
      quadraticBlock F (i.1.val + 1) i.2 (fun r => w (Fin.cast hs' r))
      else 0) * V ⟨l, w⟩ j = 0
    rw [dif_neg hs, zero_mul]

/-- Multiplication on the right by the spectral diagonal matrix is entrywise
multiplication by the column eigenvalue sum. -/
theorem mul_truncatedSpectral_apply {I : Type*}
    (lam : Fin N → ℂ) (V : Matrix I (TruncatedIndex N k) ℂ)
    (i : I) (j : TruncatedIndex N k) :
    (V * truncatedSpectralMatrix lam k) i j = V i j * truncatedEigenvalue lam j := by
  classical
  exact Matrix.mul_diagonal _ _ _ _

/-- Exact reduction of the finite intertwining identity to the local recurrence.
The recurrence remains to be established for the concrete forward matrix. -/
theorem truncated_intertwining_iff
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (V : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ) :
    truncatedCarlemanMatrix lam F k * V = V * truncatedSpectralMatrix lam k ↔
      ∀ i j,
        (truncatedEigenvalue lam i - truncatedEigenvalue lam j) * V i j =
          -(if h : i.1.val + 1 < k then
            ∑ w : Fin (i.1.val + 2) → Fin N,
              quadraticBlock F (i.1.val + 1) i.2 w * V ⟨⟨i.1.val + 1, h⟩, w⟩ j
            else 0) := by
  constructor
  · intro h i j
    have hh := congrArg (fun M : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ =>
      M i j) h
    rw [truncatedCarleman_mul_apply, mul_truncatedSpectral_apply] at hh
    linear_combination hh
  · intro h
    ext i j
    rw [truncatedCarleman_mul_apply, mul_truncatedSpectral_apply]
    linear_combination h i j

end A37Carleman
