import A37Carleman.FactorizedProjection
import A37Carleman.InverseCancellation
import A37Carleman.UnitSubstitution

/-!
# First row of the finite inverse product

This upgrades the coefficient-level substitution cancellation to a
statement about the actual finite matrices. The higher tensor rows still
require the full composition law.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

theorem forwardInverse_first_sum
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (i : Fin N) (j : TruncatedIndex N (n + 1)) :
    (truncatedForwardMatrix lam F (n + 1) * truncatedInverseMatrix lam F (n + 1))
      (firstTensorIndex n i) j =
      (∑ r ∈ Finset.Icc 1 (j.1.val + 1),
        psiCoefficient lam F r *
          compositionBlock (inverseCoefficient (psiCoefficient lam F)) r (j.1.val + 1)) i j.2 := by
  classical
  let H := fun r : ℕ => psiCoefficient lam F r *
    compositionBlock (inverseCoefficient (psiCoefficient lam F)) r (j.1.val + 1)
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have he : (∑ l : Fin (n + 1), ∑ v : Fin (l.val + 1) → Fin N,
      truncatedForwardMatrix lam F (n + 1) (firstTensorIndex n i) ⟨l, v⟩ *
        truncatedInverseMatrix lam F (n + 1) ⟨l, v⟩ j) =
      ∑ l : Fin (n + 1), H (l.val + 1) i j.2 := by
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [H]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro v _
    have hf := truncatedForwardMatrix_first lam F (Nat.zero_lt_succ n)
      (fun _ : Fin 1 => i) (⟨l, v⟩ : TruncatedIndex N (n + 1))
    change truncatedForwardMatrix lam F (n + 1) (firstTensorIndex n i) ⟨l, v⟩ =
      psiCoefficient lam F (l.val + 1) i v at hf
    rw [hf]
    rfl
  rw [he, sum_fin_positive_degrees (n + 1) (fun r => H r i j.2)]
  simp only [Matrix.sum_apply]
  change (∑ r ∈ Finset.Icc 1 (n + 1), H r i j.2) =
    ∑ r ∈ Finset.Icc 1 (j.1.val + 1), H r i j.2
  symm
  apply Finset.sum_subset
  · intro r hr
    have hr' := Finset.mem_Icc.mp hr
    have hj := j.1.isLt
    exact Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩
  · intro r hr hnot
    have hr' := Finset.mem_Icc.mp hr
    have hlt : j.1.val + 1 < r := by
      by_contra! hle
      exact hnot (Finset.mem_Icc.mpr ⟨hr'.1, hle⟩)
    dsimp only [H]
    rw [compositionBlock_zero_of_lt _ hlt, Matrix.mul_zero]
    rfl

theorem truncatedForwardInverse_first_nonlinear
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (i : Fin N) (j : TruncatedIndex N (n + 1)) (hj : 0 < j.1.val) :
    (truncatedForwardMatrix lam F (n + 1) * truncatedInverseMatrix lam F (n + 1))
      (firstTensorIndex n i) j = 0 := by
  rw [forwardInverse_first_sum]
  rw [forwardInverse_first_nonlinear_zero lam F _ (by omega)]
  rfl

/-- Every column in the actual first row has the corresponding identity entry. -/
theorem truncatedForwardInverse_first_identity
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (i : Fin N) (j : TruncatedIndex N (n + 1)) :
    (truncatedForwardMatrix lam F (n + 1) * truncatedInverseMatrix lam F (n + 1))
      (firstTensorIndex n i) j =
      (1 : Matrix (TruncatedIndex N (n + 1)) (TruncatedIndex N (n + 1)) ℂ)
        (firstTensorIndex n i) j := by
  classical
  obtain ⟨r, w⟩ := j
  by_cases hr : r.val = 0
  · have hre : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr
    subst r
    rw [forwardInverse_first_sum]
    change (∑ r ∈ Finset.Icc 1 1, psiCoefficient lam F r *
      compositionBlock (inverseCoefficient (psiCoefficient lam F)) r 1) i w = _
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [psiOne_mul_compositionBlock lam F _ (by omega),
      inverseCoefficient_one_apply]
    simp only [Matrix.one_apply]
    have h : firstTensorIndex n i = (⟨⟨0, Nat.zero_lt_succ n⟩, w⟩ : TruncatedIndex N (n + 1)) ↔
        i = w 0 := by
      constructor
      · intro h
        have hw : (fun _ : Fin 1 => i) = w := by
          exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
        exact congrFun hw 0
      · intro h
        have hw : (fun _ : Fin 1 => i) = w := by
          funext p
          have hp : p = 0 := Subsingleton.elim _ _
          simpa [hp] using h
        unfold firstTensorIndex
        rw [hw]
    by_cases hi : i = w 0
    · rw [if_pos hi, if_pos (h.mpr hi)]
    · rw [if_neg hi, if_neg (fun e => hi (h.mp e))]
  · have hpos : 0 < r.val := by omega
    rw [truncatedForwardInverse_first_nonlinear lam F n i ⟨r,w⟩ hpos]
    have hne : firstTensorIndex n i ≠ (⟨r,w⟩ : TruncatedIndex N (n + 1)) := by
      intro he
      apply hr
      have h := congrArg (fun j : TruncatedIndex N (n + 1) => j.1.val) he
      exact h.symm
    simp [Matrix.one_apply, hne]

end A37Carleman
