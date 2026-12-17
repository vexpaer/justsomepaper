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
  first
  | simpa [tensorTwo, family_axis_zero, add_comm] using h
  | convert h using 1 <;> first | rfl | simp [tensorTwo, family_axis_zero, add_comm] | (funext t; rfl)
  | with_unfolding_all simpa [tensorTwo, family_axis_zero, add_comm] using h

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
  first
  | simpa [tensorThree, family_axis_zero, add_comm] using h
  | convert h using 1 <;> first | rfl | simp [tensorThree, family_axis_zero, add_comm] | (funext t; rfl)
  | with_unfolding_all simpa [tensorThree, family_axis_zero, add_comm] using h

/-! ## Physical density-family obligations -/

open scoped ComplexOrder MatrixOrder

theorem generator_skew (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) : (generator C θ)ᴴ = -generator C θ := by
  ext a b
  simp [generator, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib,
    blockGenerator]
  apply Finset.sum_congr rfl
  intro k _
  rcases a with a | a <;> rcases b with b | b <;> simp [blockGenerator] <;> ring

theorem family_rank_constant (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) :
    (family C θ).rank = (supportState 4 : BaseMatrix).rank :=
  conjugation_preserves_rank (generator C θ) (supportState 4)

theorem family_positive (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) : (family C θ).PosSemidef := by
  have h : (exp (generator C θ))ᴴ = exp (-generator C θ) := by
    rw [← Matrix.exp_conjTranspose, generator_skew]
  unfold family
  rw [← h]
  exact (supportState_positive (s := Fin 4) (c := Fin 12) 4
    (by norm_num)).mul_mul_conjTranspose_same _

theorem family_trace_one (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) : (family C θ).trace = 1 := by
  unfold family
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute (-generator C θ) (generator C θ)
      (Commute.refl (generator C θ)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero, one_mul]
  exact supportState_trace_one (s := Fin 4) (c := Fin 12) (by decide)

/-! ## Two-copy support/complement coordinates.

The explicit permutation keeps the support-support sector first, then the
two single-excitation sectors, then the double-excitation sector. -/

abbrev TwoIndex := TwoCopySupport ⊕ TwoCopyComplement

def doubleExcitationEquiv : Fin 144 ≃ (Fin 12 × Fin 12) :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Fin 12 × Fin 12) = 144 by
    simp)).symm

def twoIndexEquiv : TwoIndex ≃ (BaseIndex × BaseIndex) where
  toFun
    | Sum.inl (a,b) => (Sum.inl a, Sum.inl b)
    | Sum.inr (Sum.inl (q,d)) => (Sum.inr q, Sum.inl d)
    | Sum.inr (Sum.inr (Sum.inl (q,d))) => (Sum.inl d, Sum.inr q)
    | Sum.inr (Sum.inr (Sum.inr l)) =>
        (Sum.inr (doubleExcitationEquiv l).1, Sum.inr (doubleExcitationEquiv l).2)
  invFun
    | (Sum.inl a, Sum.inl b) => Sum.inl (a,b)
    | (Sum.inr q, Sum.inl d) => Sum.inr (Sum.inl (q,d))
    | (Sum.inl d, Sum.inr q) => Sum.inr (Sum.inr (Sum.inl (q,d)))
    | (Sum.inr q, Sum.inr r) =>
        Sum.inr (Sum.inr (Sum.inr (doubleExcitationEquiv.symm (q,r))))
  left_inv := by
    intro x
    rcases x with ⟨a,b⟩ | (⟨q,d⟩ | (⟨q,d⟩ | l)) <;> simp
  right_inv := by
    rintro ⟨a,b⟩
    rcases a with a | a <;> rcases b with b | b <;> simp

def familyTwo (C : Matrix (Fin 12) (Fin 12) ℝ) (θ : Fin 3 → ℝ) :
    Matrix TwoIndex TwoIndex ℂ :=
  fun a b => tensorTwo (family C θ) (twoIndexEquiv a) (twoIndexEquiv b)

theorem familyTwo_zero (C : Matrix (Fin 12) (Fin 12) ℝ) :
    familyTwo C (fun _ => 0) = supportState 16 := by
  ext a b
  rw [show familyTwo C (fun _ => 0) a b =
      tensorTwo (family C (fun _ => 0)) (twoIndexEquiv a) (twoIndexEquiv b) by rfl,
    family_zero]
  rcases a with ⟨a₁,a₂⟩ | (⟨a₁,a₂⟩ | (⟨a₁,a₂⟩ | a₁)) <;>
    rcases b with ⟨b₁,b₂⟩ | (⟨b₁,b₂⟩ | (⟨b₁,b₂⟩ | b₁)) <;>
    simp [tensorTwo, twoIndexEquiv, supportState, Prod.mk.injEq] <;>
    split_ifs <;> norm_num <;> tauto

/-- In the reordered physical basis, the two-copy product-rule tangent
is exactly the SLD tangent of the block used in the finite-POVM obstruction. -/
theorem twoCopy_tangent_identity (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (a b : TwoIndex) :
    sldTangent 4 (oneCopyBlock C) i (twoIndexEquiv a).1 (twoIndexEquiv b).1 *
      supportState 4 (twoIndexEquiv a).2 (twoIndexEquiv b).2 +
    supportState 4 (twoIndexEquiv a).1 (twoIndexEquiv b).1 *
      sldTangent 4 (oneCopyBlock C) i (twoIndexEquiv a).2 (twoIndexEquiv b).2 =
    sldTangent 16 (twoCopyBlock C) i a b := by
  rcases a with ⟨a₁,a₂⟩ | (⟨a₁,a₂⟩ | (⟨a₁,a₂⟩ | a₁)) <;>
    rcases b with ⟨b₁,b₂⟩ | (⟨b₁,b₂⟩ | (⟨b₁,b₂⟩ | b₁)) <;>
    simp [twoIndexEquiv, supportState, twoCopyBlock,
      sldTangent_inl_inl, sldTangent_inl_inr, sldTangent_inr_inl,
      sldTangent_inr_inr] <;>
    split_ifs <;> norm_num <;> first | contradiction | tauto | ring

theorem familyTwo_axis_entry_derivative
    (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) (a b : TwoIndex) :
    HasDerivAt (fun t : ℝ => familyTwo C (axis i t) a b)
      (sldTangent 16 (twoCopyBlock C) i a b) 0 := by
  rw [← twoCopy_tangent_identity C i a b]
  exact tensorTwo_axis_entry_derivative C i (twoIndexEquiv a) (twoIndexEquiv b)

/-! ## Actual Born statistics and the smaller-copy obstruction -/

def born {H : Type*} [Fintype H] (R E : Matrix H H ℂ) : ℝ :=
  (R * E).trace.re

/-- Differentiating the finite trace term by term transfers entrywise
tensor-family derivatives to the physical Born probabilities. -/
theorem born_hasDerivAt {H : Type*} [Fintype H]
    (R : ℝ → Matrix H H ℂ) (D E : Matrix H H ℂ)
    (h : ∀ a b, HasDerivAt (fun t => R t a b) (D a b) 0) :
    HasDerivAt (fun t => born (R t) E) (born D E) 0 := by
  classical
  have hterm (a b : H) :
      HasDerivAt (fun t => (R t a b * E b a).re)
        (D a b * E b a).re 0 := by
    have hm := (h a b).mul_const (E b a)
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hm
    first
    | simpa using hr
    | convert hr using 1 <;> simp
  have hs (a : H) : HasDerivAt
      (fun t => ∑ b : H, (R t a b * E b a).re)
      (∑ b : H, (D a b * E b a).re) 0 :=
    HasDerivAt.fun_sum (fun b _ => hterm a b)
  have ht : HasDerivAt
      (fun t => ∑ a : H, ∑ b : H, (R t a b * E b a).re)
      (∑ a : H, ∑ b : H, (D a b * E b a).re) 0 :=
    HasDerivAt.fun_sum (fun a _ => hs a)
  simpa [born, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.re_sum] using ht

theorem oneCopy_born_at_zero (C : Matrix (Fin 12) (Fin 12) ℝ)
    (E : BaseMatrix) :
    born (family C (fun _ => 0)) E = Refinement.rawProbability E / 4 := by
  rw [family_zero]
  exact supportState_bornProbability 4 E

theorem twoCopy_born_at_zero (C : Matrix (Fin 12) (Fin 12) ℝ)
    (E : Matrix TwoIndex TwoIndex ℂ) :
    born (familyTwo C (fun _ => 0)) E = Refinement.rawProbability E / 16 := by
  rw [familyTwo_zero]
  exact supportState_bornProbability 16 E

theorem oneCopy_born_hasDerivAt (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (E : BaseMatrix) (hE : Eᴴ = E) :
    HasDerivAt (fun t => born (family C (axis i t)) E)
      (Refinement.rawDerivative (oneCopyBlock C) i E / 4) 0 := by
  have h := born_hasDerivAt (fun t => family C (axis i t))
    (sldTangent 4 (oneCopyBlock C) i) E (family_axis_entry_derivative C i)
  rw [show born (sldTangent 4 (oneCopyBlock C) i) E =
      Refinement.rawDerivative (oneCopyBlock C) i E / 4 from
    sldTangent_bornDerivative 4 (oneCopyBlock C) i E hE] at h
  exact h

theorem twoCopy_born_hasDerivAt (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (E : Matrix TwoIndex TwoIndex ℂ) (hE : Eᴴ = E) :
    HasDerivAt (fun t => born (familyTwo C (axis i t)) E)
      (Refinement.rawDerivative (twoCopyBlock C) i E / 16) 0 := by
  have h := born_hasDerivAt (fun t => familyTwo C (axis i t))
    (sldTangent 16 (twoCopyBlock C) i) E (familyTwo_axis_entry_derivative C i)
  rw [show born (sldTangent 16 (twoCopyBlock C) i) E =
      Refinement.rawDerivative (twoCopyBlock C) i E / 16 from
    sldTangent_bornDerivative 16 (twoCopyBlock C) i E hE] at h
  exact h

/-- Finite-POVM impossibility phrased using derivatives of actual
one-copy Born probabilities instead of independent algebraic data. -/
theorem oneCopy_physical_noEquality
    (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    {m : Type*} [Fintype m] (E : m → BaseMatrix)
    (est : m → Fin 3 → ℝ)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1)
    (hLocal : ∀ i : Fin 3, (∑ k, est k i *
      deriv (fun t => born (family C (axis i t)) (E k)) 0) = 1) :
    (∑ k, ∑ i : Fin 3, (est k i)^2 *
      born (family C (fun _ => 0)) (E k)) ≠ 60 / 19 := by
  simp_rw [oneCopy_born_at_zero]
  apply oneCopy_finitePOVM_not_saturating C hC E est hE hComplete
  intro i
  have h := hLocal i
  have hd (k : m) : deriv (fun t => born (family C (axis i t)) (E k)) 0 =
      Refinement.rawDerivative (oneCopyBlock C) i (E k) / 4 :=
    (oneCopy_born_hasDerivAt C i (E k) (hE k).isHermitian).deriv
  simpa only [hd] using h

theorem twoCopy_physical_noEquality
    (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    {m : Type*} [Fintype m] (E : m → Matrix TwoIndex TwoIndex ℂ)
    (est : m → Fin 3 → ℝ)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1)
    (hLocal : ∀ i : Fin 3, (∑ k, est k i *
      deriv (fun t => born (familyTwo C (axis i t)) (E k)) 0) = 1) :
    (∑ k, ∑ i : Fin 3, (est k i)^2 *
      born (familyTwo C (fun _ => 0)) (E k)) ≠ 30 / 19 := by
  simp_rw [twoCopy_born_at_zero]
  apply twoCopy_finitePOVM_not_saturating C hC E est hE hComplete
  intro i
  have h := hLocal i
  have hd (k : m) : deriv (fun t => born (familyTwo C (axis i t)) (E k)) 0 =
      Refinement.rawDerivative (twoCopyBlock C) i (E k) / 16 :=
    (twoCopy_born_hasDerivAt C i (E k) (hE k).isHermitian).deriv
  simpa only [hd] using h

end

end StatisticalBridge
end PN6ThreeCopySLD
