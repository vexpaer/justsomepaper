import A37Carleman.BlockSupport
import A37Carleman.ConcreteInverse

/-!
# First-output inverse cancellation

The inverse recursion cancels all nonlinear terms in the first output of the
composition. Lifting this identity to every tensor output remains a separate
composition law.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

theorem psiOne_mul_compositionBlock
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    psiCoefficient lam F 1 * compositionBlock P 1 m = P m := by
  classical
  ext i w
  rw [Matrix.mul_apply]
  simp_rw [psiCoefficient_one, compositionBlock_one_apply P hm]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => i)]
  · simp
  · intro v _ hv
    have hne : i ≠ v 0 := by
      intro he
      apply hv
      funext z
      have hz : z = 0 := Subsingleton.elim _ _
      rw [hz, he]
    simp [hne]
  · simp

/-- Cancellation of the first-output nonlinear coefficients of the
concrete forward-after-inverse substitution. -/
theorem forwardInverse_first_nonlinear_zero
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (m : ℕ) (hm : 2 ≤ m) :
    (∑ r ∈ Finset.Icc 1 m, psiCoefficient lam F r *
      compositionBlock (inverseCoefficient (psiCoefficient lam F)) r m) = 0 := by
  classical
  let P := psiCoefficient lam F
  let H := fun r : ℕ => P r * compositionBlock (inverseCoefficient P) r m
  have hset : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  change (∑ r ∈ Finset.Icc 1 m, H r) = 0
  rw [hset, Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 m)]
  have hfirst : H 1 = inverseCoefficient P m :=
    psiOne_mul_compositionBlock lam F _ (by omega)
  rw [hfirst, inverseCoefficient_rec P m hm]
  change -(∑ r ∈ Finset.Icc 2 m, H r) + (∑ r ∈ Finset.Icc 2 m, H r) = 0
  exact neg_add_cancel _

end A37Carleman
