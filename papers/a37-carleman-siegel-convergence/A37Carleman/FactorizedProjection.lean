import A37Carleman.FactorizedBound
import A37Carleman.BlockSupport
import A37Carleman.TruncatedMultiplication

/-!
# First-to-last block of the actual factorized finite matrix

The finite spectral factorization and the independently bounded rectangular
kernel use the same entries. This module proves their equality by enumerating
the positive tensor degrees and the words of each degree.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- The diagonal exponential on the actual finite index set. -/
noncomputable def truncatedExpDiagonal (lam : Fin N → ℂ) (k : ℕ) (τ : ℝ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  Matrix.diagonal (fun j => Complex.exp (truncatedEigenvalue lam j * (τ : ℂ)))

/-- The complete finite factorized propagation matrix, without assuming that
it equals the exponential of the truncated Carleman matrix. -/
noncomputable def truncatedFactorizedMatrix (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) (τ : ℝ) :
    Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ :=
  truncatedForwardMatrix lam F k * truncatedExpDiagonal lam k τ *
    truncatedInverseMatrix lam F k

def firstTensorIndex (n : ℕ) (i : Fin N) : TruncatedIndex N (n + 1) :=
  ⟨⟨0, Nat.zero_lt_succ n⟩, fun _ => i⟩

def lastTensorIndex (n : ℕ) (w : Fin (n + 1) → Fin N) : TruncatedIndex N (n + 1) :=
  ⟨⟨n, Nat.lt_succ_self n⟩, w⟩

theorem sum_fin_positive_degrees {A : Type*} [AddCommMonoid A]
    (k : ℕ) (f : ℕ → A) :
    (∑ j : Fin k, f (j.val + 1)) = ∑ j ∈ Finset.Icc 1 k, f j := by
  classical
  refine Finset.sum_bij (fun (j : Fin k) _ => j.val + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩
  · intro j hj q hq h
    exact Fin.ext (by omega)
  · intro j hj
    have h := Finset.mem_Icc.mp hj
    refine ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change j - 1 + 1 = j
    omega
  · intro j _
    rfl

/-- Exact equality between the first-to-last block of the finite factorized
matrix and the rectangular kernel whose norm was proved previously. -/
theorem truncatedFactorizedMatrix_first_last
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (τ : ℝ) (i : Fin N) (w : Fin (n + 1) → Fin N) :
    truncatedFactorizedMatrix lam F (n + 1) τ (firstTensorIndex n i) (lastTensorIndex n w) =
      factorizedPropagatorBlock lam F (n + 1) τ i w := by
  classical
  unfold truncatedFactorizedMatrix
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [truncatedExpDiagonal, Matrix.mul_diagonal]
  unfold factorizedPropagatorBlock
  simp only [Matrix.sum_apply]
  rw [← sum_fin_positive_degrees (n + 1)
    (fun j => (psiCoefficient lam F j * expDiagBlock lam j τ *
      compositionBlock (inverseCoefficient (psiCoefficient lam F)) j (n + 1)) i w)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply]
  simp only [expDiagBlock, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro v _
  have hf := truncatedForwardMatrix_first lam F (Nat.zero_lt_succ n)
    (fun _ : Fin 1 => i) (⟨j, v⟩ : TruncatedIndex N (n + 1))
  change truncatedForwardMatrix lam F (n + 1) (firstTensorIndex n i) ⟨j, v⟩ = _ at hf
  rw [hf]
  rfl

/-- Embed a top-degree forcing vector in the finite index space. -/
def embedLastTensor {n : ℕ} (g : (Fin (n + 1) → Fin N) → ℂ) :
    TruncatedIndex N (n + 1) → ℂ :=
  fun j => if h : j.1.val = n then
    g (fun r => j.2 (Fin.cast (congrArg (· + 1) h.symm) r))
  else 0

/-- Only the last tensor degree contributes to the action on this embedded
forcing. -/
theorem mulVec_embedLastTensor
    {n : ℕ} (A : Matrix (TruncatedIndex N (n + 1)) (TruncatedIndex N (n + 1)) ℂ)
    (g : (Fin (n + 1) → Fin N) → ℂ) (i : TruncatedIndex N (n + 1)) :
    A.mulVec (embedLastTensor g) i =
      ∑ w : Fin (n + 1) → Fin N, A i (lastTensorIndex n w) * g w := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  let top : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  rw [Finset.sum_eq_single top]
  · apply Finset.sum_congr rfl
    intro w _
    change A i (lastTensorIndex n w) *
      (if h : n = n then g (fun r => w (Fin.cast (congrArg (· + 1) h.symm) r)) else 0) = _
    rw [dif_pos rfl]
    rfl
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro v _
    have h : j.val ≠ n := by
      intro he
      exact hj (Fin.ext he)
    change A i ⟨j, v⟩ *
      (if h' : j.val = n then g (fun r => v (Fin.cast (congrArg (· + 1) h'.symm) r)) else 0) = 0
    rw [dif_neg h, mul_zero]
  · simp

theorem truncatedFactorizedMatrix_mulVec_last
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (τ : ℝ) (g : (Fin (n + 1) → Fin N) → ℂ) (i : Fin N) :
    (truncatedFactorizedMatrix lam F (n + 1) τ).mulVec (embedLastTensor g) (firstTensorIndex n i) =
      (factorizedPropagatorBlock lam F (n + 1) τ).mulVec g i := by
  rw [mulVec_embedLastTensor, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro w _
  rw [truncatedFactorizedMatrix_first_last]

end A37Carleman
