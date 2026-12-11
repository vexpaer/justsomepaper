import Mathlib
import PN6_Sectors
import PN6_Lift

open Matrix
open scoped BigOperators Kronecker

namespace PN6ThreeCopySLD

noncomputable section

namespace MeasurementBridge

/-! ## 5. Concrete one-copy factor and three-copy single-excitation block -/

section
open scoped MatrixOrder

/-- A real square factor of the single-copy Gram, supplied by the
positive square-root theorem for finite real matrices. -/
theorem exists_baseSLDFactor :
    ∃ C : Matrix (Fin 12) (Fin 12) ℝ,
      C * Cᴴ = (1 / 20 : ℝ) • h20Explicit := by
  have hp : ((1 / 20 : ℝ) • h20Explicit).PosDef :=
    h20Explicit_posDef.smul (by norm_num : (0 : ℝ) < 1/20)
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  refine ⟨Xᴴ, ?_⟩
  simpa [star_eq_conjTranspose] using hX.symm
end

/-- The one-complement-excitation columns of the three-copy SLD block.
The other two tensor factors stay in their support spaces. -/
abbrev ExcitationIndex := Fin 3 × Fin 12 × Fin 16

abbrev ComplementIndex := ExcitationIndex ⊕ Fin 3456

def excitationEntry (C : Matrix (Fin 12) (Fin 12) ℝ)
    (k : Fin 3) (r : Fin 3 × Fin 64) (q : Fin 12) (d : Fin 16) : ℝ :=
  C (copyIndex k r).1 q * (if d = (copyIndex k r).2 then 1 else 0)

def physicalBlockEntry (C : Matrix (Fin 12) (Fin 12) ℝ)
    (r : Fin 3 × Fin 64) (l : ComplementIndex) : ℝ :=
  match l with
  | Sum.inl (k,q,d) => excitationEntry C k r q d
  | Sum.inr _ => 0

def complementIndexEquiv : Fin 4032 ≃ ComplementIndex :=
  (Fintype.equivFinOfCardEq (show Fintype.card ComplementIndex = 4032 by decide)).symm

def threeCopySLDBlock (C : Matrix (Fin 12) (Fin 12) ℝ) :
    Fin 3 → Fin 64 → Fin 4032 → ℝ :=
  fun i a l => physicalBlockEntry C (i,a) (complementIndexEquiv l)

theorem excitation_inner_sum (C : Matrix (Fin 12) (Fin 12) ℝ)
    (k : Fin 3) (r c : Fin 3 × Fin 64) (q : Fin 12) :
    (∑ d : Fin 16, excitationEntry C k r q d * excitationEntry C k c q d) =
      C (copyIndex k r).1 q * C (copyIndex k c).1 q *
        (if (copyIndex k r).2 = (copyIndex k c).2 then 1 else 0) := by
  rw [Finset.sum_eq_single (copyIndex k r).2]
  · simp [excitationEntry]
  · intro d _ hd
    simp [excitationEntry, hd]
  · simp

theorem excitation_copy_gram (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    (k : Fin 3) (r c : Fin 3 × Fin 64) :
    (∑ q : Fin 12, ∑ d : Fin 16,
      excitationEntry C k r q d * excitationEntry C k c q d) =
      (1 / 20 : ℝ) * copyBlock k r c := by
  simp_rw [excitation_inner_sum]
  rw [← Finset.sum_mul]
  have h := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℝ =>
    A (copyIndex k r).1 (copyIndex k c).1) hC
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Matrix.smul_apply, smul_eq_mul] at h
  rw [h]
  simp [copyBlock, Matrix.submatrix, Matrix.kronecker_apply, Matrix.one_apply]
  <;> ring

set_option trace.profiler true in
/-- The physical three-copy block uses one-complement excitations of the
same one-copy block C. Its Gram is exactly the already-certified operator. -/
theorem threeCopySLDBlock_gram (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    stackedSLDBlock (threeCopySLDBlock C) *
      (stackedSLDBlock (threeCopySLDBlock C))ᴴ = threeCopyGram := by
  ext r c
  rw [threeCopyGram_eq_sum_copyBlocks]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    stackedSLDBlock, threeCopySLDBlock]
  rw [Equiv.sum_comp complementIndexEquiv, Fintype.sum_sum_type]
  simp only [physicalBlockEntry, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  have hsum : (∑ k : Fin 3, ∑ qd : Fin 12 × Fin 16,
      excitationEntry C k r qd.1 qd.2 *
      excitationEntry C k c qd.1 qd.2) =
      ∑ k : Fin 3, (1 / 20 : ℝ) * copyBlock k r c := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    exact excitation_copy_gram C hC k r c
  rw [hsum]
  norm_num [Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  <;> ring


set_option trace.profiler true in
/-- Unconditional existence of the real finite-dimensional three-copy
construction with a common one-copy SLD factor. This states the positive
normalized measurement and the exact local derivative/covariance identities.
The connection to a smooth complex density-matrix model and the smaller-copy
unattainability argument are separate statistical-model obligations. -/
theorem exists_concrete_threeCopy_saturation :
    ∃ (C : Matrix (Fin 12) (Fin 12) ℝ) (M : ℕ)
      (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
      (k : Fin M → Fin 4032 → ℝ),
      C * Cᴴ = (1 / 20 : ℝ) • h20Explicit ∧
      IsDouglasLift (threeCopySLDBlock C) u v k ∧
      HasPN6GramTrace u v ∧
      (∀ m sign, (FiniteMeasurement.pairedEffect
        (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k) m sign).PosSemidef) ∧
      (FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k)).PosSemidef ∧
      FiniteMeasurement.pairedTotal (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k) +
      FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k) = 1 ∧
      (∀ i, (∑ m : Fin M,
        (estimatorPositive u m i * outcomeProbability v m +
         estimatorNegative u m i * outcomeProbability v m)) = 0) ∧
      (∀ i j, (∑ m : Fin M,
        (estimatorPositive u m i * rawPositiveDerivative (threeCopySLDBlock C) v k m j +
         estimatorNegative u m i * rawNegativeDerivative (threeCopySLDBlock C) v k m j)) =
        if i = j then 1 else 0) ∧
      (∀ i j, (∑ m : Fin M,
        (estimatorPositive u m i * estimatorPositive u m j * outcomeProbability v m +
         estimatorNegative u m i * estimatorNegative u m j * outcomeProbability v m)) =
        (20 / 57 : ℝ) * (if i = j then 1 else 0)) := by
  obtain ⟨C, hC⟩ := exists_baseSLDFactor
  obtain ⟨M, u, v, hX⟩ := exists_threeCopy_productFactorization
  obtain ⟨u', v', k, hLift, hTrace, hEffects, hResidual, hComplete, hLocal, hCov⟩ :=
    exists_saturating_paired_measurement_of_gram (threeCopySLDBlock C) u v hX
      (threeCopySLDBlock_gram C hC)
  exact ⟨C, M, u', v', k, hC, hLift, hTrace, hEffects, hResidual,
    hComplete, estimator_centered u' v', hLocal, hCov⟩

end MeasurementBridge

end

end PN6ThreeCopySLD
