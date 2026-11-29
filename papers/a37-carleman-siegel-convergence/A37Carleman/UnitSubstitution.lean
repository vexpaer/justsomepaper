import A37Carleman.DiagonalBlocks
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Invertibility of the concrete finite substitution matrix

Strict increase in tensor degree forces powers of the strictly upper block
part to vanish after k factors. The resulting unit proof does not assume
the proposed inverse substitution law.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N k : ℕ}

theorem assembled_substitution_sameDegree
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : ∀ i w, P 1 i w = if i = w 0 then 1 else 0)
    (i j : TruncatedIndex N k) (h : i.1 = j.1) :
    assembleBlocks (k := k) (compositionBlock P) i j =
      (1 : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ) i j := by
  classical
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  change a = b at h
  subst b
  change compositionBlock P (a.val + 1) (a.val + 1) i j = _
  rw [compositionBlock_diagonal_identity P hP]
  simp only [Matrix.one_apply]
  congr 1 <;> simp

theorem assembled_substitution_sub_one_zero
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : ∀ i w, P 1 i w = if i = w 0 then 1 else 0)
    (i j : TruncatedIndex N k) (h : j.1.val ≤ i.1.val) :
    (assembleBlocks (k := k) (compositionBlock P) -
      (1 : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ)) i j = 0 := by
  classical
  rw [Matrix.sub_apply]
  by_cases he : i.1 = j.1
  · rw [assembled_substitution_sameDegree P hP i j he, sub_self]
  · have hlt : j.1.val < i.1.val := by
      have hn : i.1.val ≠ j.1.val := fun h => he (Fin.ext h)
      omega
    have hij : i ≠ j := fun e => he (congrArg Sigma.fst e)
    have hz : assembleBlocks (k := k) (compositionBlock P) i j = 0 := by
      change compositionBlock P (i.1.val + 1) (j.1.val + 1) i.2 j.2 = 0
      rw [compositionBlock_zero_of_lt P (by omega)]
      rfl
    simp [hz, Matrix.one_apply, hij]

/-- A power of a strictly degree-increasing matrix has a gap at least the
power exponent. This also covers empty index types. -/
theorem strictly_degreeIncreasing_pow_zero
    (A : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ)
    (hA : ∀ i j, j.1.val ≤ i.1.val → A i j = 0) (n : ℕ)
    (i j : TruncatedIndex N k) (h : j.1.val < i.1.val + n) :
    (A ^ n) i j = 0 := by
  classical
  induction n generalizing i j with
  | zero =>
    have hij : i ≠ j := by
      intro e
      subst j
      omega
    simp [Matrix.one_apply, hij]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.1.val < i.1.val + n
    · rw [ih i l hl, zero_mul]
    · have hlj : j.1.val ≤ l.1.val := by omega
      rw [hA l j hlj, mul_zero]

theorem strictly_degreeIncreasing_nilpotent
    (A : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ)
    (hA : ∀ i j, j.1.val ≤ i.1.val → A i j = 0) :
    IsNilpotent A := by
  refine ⟨k, ?_⟩
  ext i j
  rw [Matrix.zero_apply]
  exact strictly_degreeIncreasing_pow_zero A hA k i j (by have := j.1.isLt; omega)

/-- Every concrete substitution with identity linear part is invertible. -/
theorem assembled_substitution_isUnit
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : ∀ i w, P 1 i w = if i = w 0 then 1 else 0) :
    IsUnit (assembleBlocks (k := k) (compositionBlock P)) := by
  let V := assembleBlocks (k := k) (compositionBlock P)
  have hnil : IsNilpotent (V - 1) :=
    strictly_degreeIncreasing_nilpotent _ (assembled_substitution_sub_one_zero P hP)
  have hu := hnil.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact hu

theorem truncatedForwardMatrix_isUnit (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    IsUnit (truncatedForwardMatrix lam F k) :=
  assembled_substitution_isUnit (psiCoefficient lam F) (psiCoefficient_one lam F)

theorem inverseCoefficient_one_apply
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (i : Fin N) (w : Fin 1 → Fin N) :
    inverseCoefficient P 1 i w = if i = w 0 then 1 else 0 := by
  rw [inverseCoefficient] <;> rfl

theorem truncatedInverseMatrix_isUnit (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    IsUnit (truncatedInverseMatrix lam F k) :=
  assembled_substitution_isUnit _ (inverseCoefficient_one_apply (psiCoefficient lam F))

/-- A right inverse of the actual forward matrix is automatically also its
left inverse, by the independently proved unit property. -/
theorem truncated_inverse_left_of_right (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ)
    (h : truncatedForwardMatrix lam F k * truncatedInverseMatrix lam F k = 1) :
    truncatedInverseMatrix lam F k * truncatedForwardMatrix lam F k = 1 := by
  obtain ⟨u, hu⟩ := truncatedForwardMatrix_isUnit lam F k
  rw [← hu] at h ⊢
  have he : truncatedInverseMatrix lam F k = ↑u⁻¹ := by
    calc
      _ = (↑u⁻¹ : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ) *
          ((↑u : Matrix (TruncatedIndex N k) (TruncatedIndex N k) ℂ) *
            truncatedInverseMatrix lam F k) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h, mul_one]
  rw [he, Units.inv_mul]

end A37Carleman
