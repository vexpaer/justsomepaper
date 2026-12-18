import Mathlib
import PN6_Sectors
import PN6_Lift
import PN6_Witness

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
  (Fintype.equivFinOfCardEq (show Fintype.card ComplementIndex = 4032 by
    simp only [ComplementIndex, ExcitationIndex, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin])).symm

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
  simp [copyBlock, Matrix.submatrix, Matrix.one_apply]

/-- The physical three-copy block uses one-complement excitations of the
same one-copy block C. Its Gram is exactly the already-certified operator. -/
theorem threeCopySLDBlock_gram (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    stackedSLDBlock (threeCopySLDBlock C) *
      (stackedSLDBlock (threeCopySLDBlock C))ᴴ = threeCopyGram := by
  ext r c
  rw [threeCopyGram_eq_sum_copyBlocks]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    stackedSLDBlock, threeCopySLDBlock, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply]
  rw [Equiv.sum_comp complementIndexEquiv
    (fun l => physicalBlockEntry C (r.1, r.2) l * physicalBlockEntry C (c.1, c.2) l),
    Fintype.sum_sum_type]
  simp only [physicalBlockEntry, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  have hsum : (∑ k : Fin 3, ∑ qd : Fin 12 × Fin 16,
      excitationEntry C k (r.1, r.2) qd.1 qd.2 *
      excitationEntry C k (c.1, c.2) qd.1 qd.2) =
      ∑ k : Fin 3, (1 / 20 : ℝ) * copyBlock k r c := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    exact excitation_copy_gram C hC k r c
  rw [hsum]
  simp only [Fin.sum_univ_three]
  ring


/-- Unconditional existence of the real finite-dimensional three-copy
construction with a common one-copy SLD factor. This states the positive
normalized measurement and the exact local derivative/covariance identities.
The connection to the smooth complex density-matrix family and the smaller-copy
unattainability argument are established in `PN6_StatisticalBridge.lean`,
by `PN6ThreeCopySLD.StatisticalBridge.pn6_physical_main`. -/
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


/-! ## Concrete smaller-copy blocks of the same base model

The one- and two-copy support/complement dimensions are 4/12 and 16/240.
For two copies the complement is split into the two single-excitation
sectors and the double-excitation sector. The latter contributes zero to
the support-to-complement SLD block.
-/

section
open scoped ComplexOrder MatrixOrder

def baseRow (i : Fin 3) (a : Fin 4) : Fin 12 :=
  ⟨4 * i.val + a.val, by have := i.isLt; have := a.isLt; omega⟩

def oneCopyBlock (C : Matrix (Fin 12) (Fin 12) ℝ) :
    Matrix (Fin 3 × Fin 4) (Fin 12) ℂ :=
  fun r q => (C (baseRow r.1 r.2) q : ℂ)

abbrev TwoCopySupport := Fin 4 × Fin 4
abbrev TwoCopyComplement :=
  (Fin 12 × Fin 4) ⊕ ((Fin 12 × Fin 4) ⊕ Fin 144)

theorem twoCopyComplement_card : Fintype.card TwoCopyComplement = 240 := by
  simp only [TwoCopyComplement, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

def twoCopyBlock (C : Matrix (Fin 12) (Fin 12) ℝ) :
    Matrix (Fin 3 × TwoCopySupport) TwoCopyComplement ℂ :=
  fun r l =>
    match l with
    | Sum.inl (q,d) =>
        if d = r.2.2 then oneCopyBlock C (r.1,r.2.1) q else 0
    | Sum.inr (Sum.inl (q,d)) =>
        if d = r.2.1 then oneCopyBlock C (r.1,r.2.2) q else 0
    | Sum.inr (Sum.inr _) => 0

def oneCopyGram (i j : Fin 3) (a b : Fin 4) : ℝ :=
  (H20 (4*i.val+a.val) (4*j.val+b.val) : ℝ) / 20

def twoCopyGram (i j : Fin 3) (a b : TwoCopySupport) : ℝ :=
  (if a.2 = b.2 then oneCopyGram i j a.1 b.1 else 0) +
  (if a.1 = b.1 then oneCopyGram i j a.2 b.2 else 0)

/-- The complex Gram of the real base factor has the exact prescribed real
part. The factor C is precisely the one used in threeCopySLDBlock. -/
theorem oneCopyBlock_gram_re (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    (i j : Fin 3) (a b : Fin 4) :
    ((oneCopyBlock C * (oneCopyBlock C)ᴴ) (i,a) (j,b)).re =
      oneCopyGram i j a b := by
  have h := congrArg (fun X : Matrix (Fin 12) (Fin 12) ℝ =>
    X (baseRow i a) (baseRow j b)) hC
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Matrix.smul_apply, smul_eq_mul, h20Explicit, baseRow] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    oneCopyBlock, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    mul_zero, sub_zero]
  unfold oneCopyGram
  simpa [baseRow, div_eq_mul_inv, mul_comm] using h

/-- Orthogonality of spectator basis vectors. -/
theorem spectator_sum (x y : ℂ) (a b : Fin 4) :
    (∑ d : Fin 4, (if d = a then x else 0) *
      star (if d = b then y else 0)) =
      if a = b then x * star y else 0 := by
  classical
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro d _ hd
    simp [hd]
  · simp

theorem spectator_gram_sum (X Y : Fin 12 → ℂ) (a b : Fin 4) :
    (∑ q : Fin 12, ∑ d : Fin 4,
      (if d = a then X q else 0) * star (if d = b then Y q else 0)) =
      if a = b then ∑ q : Fin 12, X q * star (Y q) else 0 := by
  simp_rw [spectator_sum]
  by_cases h : a = b <;> simp [h]

/-- Independent single-excitation sectors add, with no cross terms. -/
theorem twoCopyBlock_gram_re (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    (i j : Fin 3) (a b : TwoCopySupport) :
    ((twoCopyBlock C * (twoCopyBlock C)ᴴ) (i,a) (j,b)).re =
      twoCopyGram i j a b := by
  have hGram :
      (twoCopyBlock C * (twoCopyBlock C)ᴴ) (i,a) (j,b) =
        (if a.2 = b.2 then
          (oneCopyBlock C * (oneCopyBlock C)ᴴ) (i,a.1) (j,b.1) else 0) +
        (if a.1 = b.1 then
          (oneCopyBlock C * (oneCopyBlock C)ᴴ) (i,a.2) (j,b.2) else 0) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, twoCopyBlock, star_zero,
      mul_zero, Finset.sum_const_zero, add_zero]
    rw [spectator_gram_sum, spectator_gram_sum]
  rw [hGram, Complex.add_re]
  unfold twoCopyGram
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;>
    simp [h1, h2, oneCopyBlock_gram_re C hC]

/-- The partial trace of the original Gram is (19/5) I. -/
theorem oneCopyGram_partialTrace (i j : Fin 3) :
    (∑ a : Fin 4, oneCopyGram i j a a) =
      (19 / 5 : ℝ) * (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [oneCopyGram, H20, Fin.sum_univ_succ]

theorem twoCopyGram_partialTrace (i j : Fin 3) :
    (∑ a : TwoCopySupport, twoCopyGram i j a a) =
      (152 / 5 : ℝ) * (if i = j then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [twoCopyGram, ↓reduceIte]
  have h₁ : (∑ a : Fin 4, ∑ b : Fin 4, oneCopyGram i j a a) =
      4 * (∑ a : Fin 4, oneCopyGram i j a a) := by
    simp [Finset.sum_const, ← Finset.mul_sum]
  have h₂ : (∑ a : Fin 4, ∑ b : Fin 4, oneCopyGram i j b b) =
      4 * (∑ b : Fin 4, oneCopyGram i j b b) := by
    simp [Finset.sum_const]
  simp only [Finset.sum_add_distrib]
  rw [h₁, h₂, oneCopyGram_partialTrace]
  split_ifs <;> norm_num

theorem oneCopyBlock_trace (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    (∑ r : Fin 3 × Fin 4, ((oneCopyBlock C * (oneCopyBlock C)ᴴ) r r).re) =
      4 * (19 / 20 : ℝ) * (Fintype.card (Fin 3) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [oneCopyBlock_gram_re C hC, oneCopyGram_partialTrace]
  norm_num

theorem twoCopyBlock_trace (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    (∑ r : Fin 3 × TwoCopySupport, ((twoCopyBlock C * (twoCopyBlock C)ᴴ) r r).re) =
      16 * (19 / 10 : ℝ) * (Fintype.card (Fin 3) : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [twoCopyBlock_gram_re C hC, twoCopyGram_partialTrace]
  norm_num

def activeEmbed (a : Fin 3) : Fin 4 := ⟨a.val, by have := a.isLt; omega⟩
def activeWithSpectator (a : Fin 3) : TwoCopySupport := (activeEmbed a, 3)

theorem oneCopyBlock_compression (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    (fun (r a : Fin 3 × Fin 3) =>
      ((oneCopyBlock C * (oneCopyBlock C)ᴴ)
        (r.1,activeEmbed r.2) (a.1,activeEmbed a.2)).re :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH1 := by
  ext r a
  rw [oneCopyBlock_gram_re C hC]
  rfl

theorem twoCopyBlock_compression (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    (fun (r a : Fin 3 × Fin 3) =>
      ((twoCopyBlock C * (twoCopyBlock C)ᴴ)
        (r.1,activeWithSpectator r.2) (a.1,activeWithSpectator a.2)).re :
        Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH2 := by
  ext r a
  rw [twoCopyBlock_gram_re C hC]
  by_cases h : r.2 = a.2
  · simp [twoCopyGram, oneCopyGram, compressedH2, compressedH2Int,
      compressedH1Int, activeWithSpectator, activeEmbed, h,
      Int.cast_add]
    ring
  · simp [twoCopyGram, oneCopyGram, compressedH2, compressedH2Int,
      compressedH1Int, activeWithSpectator, activeEmbed, h,
      Fin.val_ne_of_ne h]

/-- For the same C that supplies the three-copy construction, every finite
one-copy POVM with diagonal local unbiasedness fails to attain trace 60/19.
The probability and derivative are the normalized block-model statistics. -/
theorem oneCopy_finitePOVM_not_saturating
    (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    {m : Type*} [Fintype m]
    (E : m → Matrix (Fin 4 ⊕ Fin 12) (Fin 4 ⊕ Fin 12) ℂ)
    (theta : m → Fin 3 → ℝ)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1)
    (hLocal : ∀ i : Fin 3,
      (∑ k : m, theta k i *
        (Refinement.rawDerivative (oneCopyBlock C) i (E k) / 4)) = 1) :
    (∑ k : m, ∑ i : Fin 3, (theta k i)^2 *
      (Refinement.rawProbability (E k) / 4)) ≠ 60/19 := by
  have h := smallerCopy_finitePOVM_trace_saturation_impossible
    (oneCopyBlock C) E theta 4 (19/20) (by norm_num) (by norm_num)
    hE hComplete (oneCopyBlock_trace C hC) hLocal activeEmbed
    (Or.inl (oneCopyBlock_compression C hC))
  convert h using 1; norm_num

/-- For the same base factor, all finite two-copy POVMs fail to attain
trace 30/19 under diagonal local unbiasedness. -/
theorem twoCopy_finitePOVM_not_saturating
    (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    {m : Type*} [Fintype m]
    (E : m → Matrix (TwoCopySupport ⊕ TwoCopyComplement)
      (TwoCopySupport ⊕ TwoCopyComplement) ℂ)
    (theta : m → Fin 3 → ℝ)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1)
    (hLocal : ∀ i : Fin 3,
      (∑ k : m, theta k i *
        (Refinement.rawDerivative (twoCopyBlock C) i (E k) / 16)) = 1) :
    (∑ k : m, ∑ i : Fin 3, (theta k i)^2 *
      (Refinement.rawProbability (E k) / 16)) ≠ 30/19 := by
  have h := smallerCopy_finitePOVM_trace_saturation_impossible
    (twoCopyBlock C) E theta 16 (19/10) (by norm_num) (by norm_num)
    hE hComplete (twoCopyBlock_trace C hC) hLocal activeWithSpectator
    (Or.inr (twoCopyBlock_compression C hC))
  convert h using 1; norm_num

end


/-! ## Unified finite-measurement main theorem

The existential quantifier over C is outside both universal smaller-copy
obstructions and the constructive three-copy measurement. Thus different
base factors cannot be used for the three claims.
-/

section
open scoped ComplexOrder MatrixOrder

def OneCopyNoEquality (C : Matrix (Fin 12) (Fin 12) ℝ) : Prop :=
  ∀ (N : ℕ)
    (E : Fin N → Matrix (Fin 4 ⊕ Fin 12) (Fin 4 ⊕ Fin 12) ℂ)
    (theta : Fin N → Fin 3 → ℝ),
    (∀ k, (E k).PosSemidef) → (∑ k, E k) = 1 →
    (∀ i : Fin 3, (∑ k : Fin N, theta k i *
      (Refinement.rawDerivative (oneCopyBlock C) i (E k) / 4)) = 1) →
    (∑ k : Fin N, ∑ i : Fin 3, (theta k i)^2 *
      (Refinement.rawProbability (E k) / 4)) ≠ 60 / 19

def TwoCopyNoEquality (C : Matrix (Fin 12) (Fin 12) ℝ) : Prop :=
  ∀ (N : ℕ)
    (E : Fin N → Matrix (TwoCopySupport ⊕ TwoCopyComplement)
      (TwoCopySupport ⊕ TwoCopyComplement) ℂ)
    (theta : Fin N → Fin 3 → ℝ),
    (∀ k, (E k).PosSemidef) → (∑ k, E k) = 1 →
    (∀ i : Fin 3, (∑ k : Fin N, theta k i *
      (Refinement.rawDerivative (twoCopyBlock C) i (E k) / 16)) = 1) →
    (∑ k : Fin N, ∑ i : Fin 3, (theta k i)^2 *
      (Refinement.rawProbability (E k) / 16)) ≠ 30 / 19

/-- All entries of the covariance, all derivatives of the estimator mean,
and the trace equality are part of the conclusion, alongside POVM
positivity and completeness. The residual outcome has estimator zero. -/
def ThreeCopyPairedEquality (C : Matrix (Fin 12) (Fin 12) ℝ) : Prop :=
  ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ),
    IsDouglasLift (threeCopySLDBlock C) u v k ∧
    HasPN6GramTrace u v ∧
    (∀ m sign, (FiniteMeasurement.pairedEffect
      (FiniteMeasurement.supportEmbed v) (FiniteMeasurement.complementEmbed k)
      m sign).PosSemidef) ∧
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
      (20 / 57 : ℝ) * (if i = j then 1 else 0)) ∧
    (∑ i : Fin 3, ∑ m : Fin M,
      (estimatorPositive u m i * estimatorPositive u m i * outcomeProbability v m +
       estimatorNegative u m i * estimatorNegative u m i * outcomeProbability v m)) =
      (20 / 19 : ℝ)

theorem covariance_trace_eq_twenty_over_nineteen {M : ℕ}
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (hCov : ∀ i j, (∑ m : Fin M,
      (estimatorPositive u m i * estimatorPositive u m j * outcomeProbability v m +
       estimatorNegative u m i * estimatorNegative u m j * outcomeProbability v m)) =
      (20 / 57 : ℝ) * (if i = j then 1 else 0)) :
    (∑ i : Fin 3, ∑ m : Fin M,
      (estimatorPositive u m i * estimatorPositive u m i * outcomeProbability v m +
       estimatorNegative u m i * estimatorNegative u m i * outcomeProbability v m)) =
      (20 / 19 : ℝ) := by
  have hd (i : Fin 3) :
      (∑ m : Fin M,
        (estimatorPositive u m i * estimatorPositive u m i * outcomeProbability v m +
         estimatorNegative u m i * estimatorNegative u m i * outcomeProbability v m)) =
        (20 / 57 : ℝ) := by simpa using hCov i i
  simp_rw [hd]
  norm_num

/-- No extra mathematical hypothesis beyond the base Gram factorization:
any such C gives all three finite-measurement assertions. -/
theorem all_copy_finite_measurement_assertions
    (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    OneCopyNoEquality C ∧ TwoCopyNoEquality C ∧ ThreeCopyPairedEquality C := by
  refine ⟨?_, ?_, ?_⟩
  · intro N E theta hE hComplete hLocal
    exact oneCopy_finitePOVM_not_saturating C hC E theta hE hComplete hLocal
  · intro N E theta hE hComplete hLocal
    exact twoCopy_finitePOVM_not_saturating C hC E theta hE hComplete hLocal
  · obtain ⟨M, u, v, hX⟩ := exists_threeCopy_productFactorization
    obtain ⟨u', v', k, hLift, hTrace, hEffects, hResidual, hComplete, hLocal, hCov⟩ :=
      exists_saturating_paired_measurement_of_gram (threeCopySLDBlock C) u v hX
        (threeCopySLDBlock_gram C hC)
    exact ⟨M, u', v', k, hLift, hTrace, hEffects, hResidual, hComplete,
      estimator_centered u' v', hLocal, hCov, covariance_trace_eq_twenty_over_nineteen u' v' hCov⟩

/-- Unconditional finite-dimensional PN6 matrix/measurement theorem.
The identification with the tensor powers of a smooth density-matrix
family is established in `PN6_StatisticalBridge.lean`, by
`PN6ThreeCopySLD.StatisticalBridge.pn6_physical_main`. -/
theorem pn6_common_factor_finite_measurement :
    ∃ C : Matrix (Fin 12) (Fin 12) ℝ,
      C * Cᴴ = (1 / 20 : ℝ) • h20Explicit ∧
      OneCopyNoEquality C ∧ TwoCopyNoEquality C ∧ ThreeCopyPairedEquality C := by
  obtain ⟨C, hC⟩ := exists_baseSLDFactor
  exact ⟨C, hC, all_copy_finite_measurement_assertions C hC⟩

end

end MeasurementBridge

end

end PN6ThreeCopySLD

#print axioms PN6ThreeCopySLD.MeasurementBridge.oneCopy_finitePOVM_not_saturating
#print axioms PN6ThreeCopySLD.MeasurementBridge.twoCopy_finitePOVM_not_saturating

#print axioms PN6ThreeCopySLD.MeasurementBridge.pn6_common_factor_finite_measurement
