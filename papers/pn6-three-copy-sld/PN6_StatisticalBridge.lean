import PN6_Model
import PN6_Physical

open Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace PN6ThreeCopySLD
namespace StatisticalBridge

noncomputable section

open Model MeasurementBridge

abbrev BaseIndex := Fin 4 ⊕ Fin 12
abbrev BaseMatrix := Matrix BaseIndex BaseIndex ℂ

/-- One common three-parameter family, with the same factor as the POVM certificates. -/
def generator (C : Matrix (Fin 12) (Fin 12) ℝ) (θ : Fin 3 → ℝ) : BaseMatrix :=
  ∑ i : Fin 3, θ i • blockGenerator (oneCopyBlock C) i

def family (C : Matrix (Fin 12) (Fin 12) ℝ) (θ : Fin 3 → ℝ) : BaseMatrix :=
  exp (generator C θ) * supportState 4 * exp (-generator C θ)

def axis (i : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  fun j => if j = i then t else 0

theorem generator_axis (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (t : ℝ) :
    generator C (axis i t) = t • blockGenerator (oneCopyBlock C) i := by
  classical
  unfold generator axis
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem family_axis_derivative (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) :
    HasDerivAt (fun t : ℝ => family C (axis i t))
      (sldTangent 4 (oneCopyBlock C) i) 0 := by
  have h : (fun t : ℝ => family C (axis i t)) =
      (fun t : ℝ => exp (t • blockGenerator (oneCopyBlock C) i) *
        supportState 4 * exp (t • (-blockGenerator (oneCopyBlock C) i))) := by
    funext t
    simp [family, generator_axis, smul_neg]
  rw [h]
  exact blockModel_hasSLD_derivative 4 (oneCopyBlock C) i

theorem family_zero (C : Matrix (Fin 12) (Fin 12) ℝ) :
    family C (fun _ => 0) = supportState 4 := by
  simp [family, generator]

theorem family_axis_zero (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) :
    family C (axis i 0) = supportState 4 := by
  have h : axis i 0 = (fun _ => (0 : ℝ)) := by
    funext j
    simp [axis]
  rw [h, family_zero]

/-- The full one-copy SLD Fisher matrix, not just its trace. -/
theorem one_copy_fisher (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) (i j : Fin 3) :
    ((family C (fun _ => 0) *
      (blockSLD (oneCopyBlock C) i * blockSLD (oneCopyBlock C) j)).trace).re =
      (19 / 20 : ℝ) * (if i = j then 1 else 0) := by
  rw [family_zero, blockSLD_fisher_eq_partialTrace]
  simp_rw [oneCopyBlock_gram_re C hC]
  rw [oneCopyGram_partialTrace]
  ring

theorem family_axis_entry_derivative (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (a b : BaseIndex) :
    HasDerivAt (fun t : ℝ => family C (axis i t) a b)
      (sldTangent 4 (oneCopyBlock C) i a b) 0 := by
  exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp
    (family_axis_derivative C i)) a)) b

/-- Entrywise Kronecker squares and cubes in the ordinary tensor-product basis. -/
def tensorTwo (A : BaseMatrix) :
    Matrix (BaseIndex × BaseIndex) (BaseIndex × BaseIndex) ℂ :=
  fun a b => A a.1 b.1 * A a.2 b.2

def tensorThree (A : BaseMatrix) :
    Matrix (BaseIndex × BaseIndex × BaseIndex)
      (BaseIndex × BaseIndex × BaseIndex) ℂ :=
  fun a b => A a.1 b.1 * A a.2.1 b.2.1 * A a.2.2 b.2.2

/-- Product-rule derivative of the true two-copy family. -/
theorem tensorTwo_axis_entry_derivative
    (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3)
    (a b : BaseIndex × BaseIndex) :
    HasDerivAt (fun t : ℝ => tensorTwo (family C (axis i t)) a b)
      (sldTangent 4 (oneCopyBlock C) i a.1 b.1 * supportState 4 a.2 b.2 +
       supportState 4 a.1 b.1 * sldTangent 4 (oneCopyBlock C) i a.2 b.2) 0 := by
  have h := (family_axis_entry_derivative C i a.1 b.1).mul
    (family_axis_entry_derivative C i a.2 b.2)
  simpa [tensorTwo, family_axis_zero, add_comm] using h

/-- Product-rule derivative of the true three-copy family. -/
theorem tensorThree_axis_entry_derivative
    (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3)
    (a b : BaseIndex × BaseIndex × BaseIndex) :
    HasDerivAt (fun t : ℝ => tensorThree (family C (axis i t)) a b)
      ((sldTangent 4 (oneCopyBlock C) i a.1 b.1 * supportState 4 a.2.1 b.2.1 +
        supportState 4 a.1 b.1 * sldTangent 4 (oneCopyBlock C) i a.2.1 b.2.1) *
        supportState 4 a.2.2 b.2.2 +
        supportState 4 a.1 b.1 * supportState 4 a.2.1 b.2.1 *
          sldTangent 4 (oneCopyBlock C) i a.2.2 b.2.2) 0 := by
  have h := ((family_axis_entry_derivative C i a.1 b.1).mul
    (family_axis_entry_derivative C i a.2.1 b.2.1)).mul
    (family_axis_entry_derivative C i a.2.2 b.2.2)
  simpa [tensorThree, family_axis_zero, add_comm] using h

end

end StatisticalBridge
end PN6ThreeCopySLD
