import PN6_Model
import PN6_Physical

open Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Operator

set_option maxRecDepth 10000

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

set_option maxHeartbeats 2000000 in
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
    Matrix.smul_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h := congrArg (fun M : BaseMatrix => M a b)
    (blockGenerator_skewHermitian (oneCopyBlock C) k)
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
  change (θ k : ℂ) * star (blockGenerator (oneCopyBlock C) k b a) =
    -((θ k : ℂ) * blockGenerator (oneCopyBlock C) k a b)
  rw [h]
  ring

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
    | convert hr using 1 <;> first | rfl | (funext t; rfl) | simp [Function.comp_def]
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

/-! ## Three-copy physical basis -/

abbrev TripleBase := BaseIndex × BaseIndex × BaseIndex
abbrev ThreeIndex := Fin 64 ⊕ Fin 4032
abbrev ExpandedThreeIndex := Fin 64 ⊕ ComplementIndex

def supportPair : Fin 16 ≃ (Fin 4 × Fin 4) where
  toFun a := (⟨a.val / 4, by omega⟩, ⟨a.val % 4, by omega⟩)
  invFun a := ⟨4 * a.1.val + a.2.val, by
    have h₁ := a.1.isLt
    have h₂ := a.2.isLt
    omega⟩
  left_inv := by
    intro a
    apply Fin.ext
    change 4 * (a.val / 4) + a.val % 4 = a.val
    omega
  right_inv := by
    rintro ⟨a,b⟩
    have ha := a.isLt
    have hb := b.isLt
    apply Prod.ext <;> apply Fin.ext
    · change (4 * a.val + b.val) / 4 = a.val
      omega
    · change (4 * a.val + b.val) % 4 = b.val
      omega

def supportTriple : Fin 64 ≃ (Fin 4 × Fin 4 × Fin 4) where
  toFun a := (⟨a.val / 16, by omega⟩,
    ⟨a.val / 4 % 4, by omega⟩, ⟨a.val % 4, by omega⟩)
  invFun a := ⟨16 * a.1.val + 4 * a.2.1.val + a.2.2.val, by
    have h₁ := a.1.isLt
    have h₂ := a.2.1.isLt
    have h₃ := a.2.2.isLt
    omega⟩
  left_inv := by
    intro a
    apply Fin.ext
    change 16 * (a.val / 16) + 4 * (a.val / 4 % 4) + a.val % 4 = a.val
    omega
  right_inv := by
    rintro ⟨a,b,c⟩
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    apply Prod.ext
    · apply Fin.ext
      change (16 * a.val + 4 * b.val + c.val) / 16 = a.val
      omega
    · apply Prod.ext
      · apply Fin.ext
        change (16 * a.val + 4 * b.val + c.val) / 4 % 4 = b.val
        omega
      · apply Fin.ext
        change (16 * a.val + 4 * b.val + c.val) % 4 = c.val
        omega

abbrev MultiExcitation :=
  (Fin 12 × Fin 12 × Fin 4) ⊕
  ((Fin 12 × Fin 4 × Fin 12) ⊕
  ((Fin 4 × Fin 12 × Fin 12) ⊕ (Fin 12 × Fin 12 × Fin 12)))

def multiDecode : Fin 3456 ≃ MultiExcitation :=
  (Fintype.equivFinOfCardEq (show Fintype.card MultiExcitation = 3456 by
    simp [MultiExcitation])).symm

def tripleSupportEmbed (a : Fin 64) : TripleBase :=
  (Sum.inl (supportTriple a).1, Sum.inl (supportTriple a).2.1,
    Sum.inl (supportTriple a).2.2)

def tripleSingleEmbed (k : Fin 3) (q : Fin 12) (d : Fin 16) : TripleBase :=
  if k = 0 then (Sum.inr q, Sum.inl (supportPair d).1, Sum.inl (supportPair d).2)
  else if k = 1 then (Sum.inl (supportPair d).1, Sum.inr q, Sum.inl (supportPair d).2)
  else (Sum.inl (supportPair d).1, Sum.inl (supportPair d).2, Sum.inr q)

def tripleMultiEmbed : MultiExcitation → TripleBase
  | Sum.inl (q,r,d) => (Sum.inr q, Sum.inr r, Sum.inl d)
  | Sum.inr (Sum.inl (q,d,r)) => (Sum.inr q, Sum.inl d, Sum.inr r)
  | Sum.inr (Sum.inr (Sum.inl (d,q,r))) => (Sum.inl d, Sum.inr q, Sum.inr r)
  | Sum.inr (Sum.inr (Sum.inr (q,r,s))) => (Sum.inr q, Sum.inr r, Sum.inr s)

def expandedThreeEquiv : ExpandedThreeIndex ≃ TripleBase where
  toFun
    | Sum.inl a => tripleSupportEmbed a
    | Sum.inr (Sum.inl (k,q,d)) => tripleSingleEmbed k q d
    | Sum.inr (Sum.inr l) => tripleMultiEmbed (multiDecode l)
  invFun
    | (Sum.inl a, Sum.inl b, Sum.inl c) => Sum.inl (supportTriple.symm (a,b,c))
    | (Sum.inr q, Sum.inl b, Sum.inl c) =>
        Sum.inr (Sum.inl (0,q,supportPair.symm (b,c)))
    | (Sum.inl a, Sum.inr q, Sum.inl c) =>
        Sum.inr (Sum.inl (1,q,supportPair.symm (a,c)))
    | (Sum.inl a, Sum.inl b, Sum.inr q) =>
        Sum.inr (Sum.inl (2,q,supportPair.symm (a,b)))
    | (Sum.inr q, Sum.inr r, Sum.inl d) =>
        Sum.inr (Sum.inr (multiDecode.symm (Sum.inl (q,r,d))))
    | (Sum.inr q, Sum.inl d, Sum.inr r) =>
        Sum.inr (Sum.inr (multiDecode.symm (Sum.inr (Sum.inl (q,d,r)))))
    | (Sum.inl d, Sum.inr q, Sum.inr r) =>
        Sum.inr (Sum.inr (multiDecode.symm (Sum.inr (Sum.inr (Sum.inl (d,q,r))))))
    | (Sum.inr q, Sum.inr r, Sum.inr s) =>
        Sum.inr (Sum.inr (multiDecode.symm (Sum.inr (Sum.inr (Sum.inr (q,r,s))))))
  left_inv := by
    rintro (a | (⟨k,q,d⟩ | l))
    · simp [tripleSupportEmbed]
    · fin_cases k <;> simp [tripleSingleEmbed]
    · obtain ⟨x,rfl⟩ := multiDecode.symm.surjective l
      simp only [Equiv.apply_symm_apply]
      rcases x with ⟨q,r,d⟩ | (⟨q,d,r⟩ | (⟨d,q,r⟩ | ⟨q,r,s⟩)) <;>
        simp [tripleMultiEmbed]
  right_inv := by
    rintro ⟨a,b,c⟩
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp [tripleSupportEmbed, tripleSingleEmbed, tripleMultiEmbed]

def expandThree : ThreeIndex ≃ ExpandedThreeIndex :=
  Equiv.sumCongr (Equiv.refl _) complementIndexEquiv

def threeIndexEquiv : ThreeIndex ≃ TripleBase :=
  expandThree.trans expandedThreeEquiv

def familyThree (C : Matrix (Fin 12) (Fin 12) ℝ) (θ : Fin 3 → ℝ) :
    Matrix ThreeIndex ThreeIndex ℂ :=
  fun a b => tensorThree (family C θ) (threeIndexEquiv a) (threeIndexEquiv b)

def expandedBlock (C : Matrix (Fin 12) (Fin 12) ℝ) :
    Matrix (Fin 3 × Fin 64) ComplementIndex ℂ :=
  fun r l => (physicalBlockEntry C r l : ℂ)

def threeBlock (C : Matrix (Fin 12) (Fin 12) ℝ) :
    Matrix (Fin 3 × Fin 64) (Fin 4032) ℂ :=
  fun r l => (threeCopySLDBlock C r.1 r.2 l : ℂ)

def tripleTangent (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3)
    (a b : TripleBase) : ℂ :=
  (sldTangent 4 (oneCopyBlock C) i a.1 b.1 * supportState 4 a.2.1 b.2.1 +
    supportState 4 a.1 b.1 * sldTangent 4 (oneCopyBlock C) i a.2.1 b.2.1) *
    supportState 4 a.2.2 b.2.2 +
    supportState 4 a.1 b.1 * supportState 4 a.2.1 b.2.1 *
      sldTangent 4 (oneCopyBlock C) i a.2.2 b.2.2

set_option maxHeartbeats 0 in
theorem expandedThree_zero (a b : ExpandedThreeIndex) :
    tensorThree (supportState 4 : BaseMatrix)
      (expandedThreeEquiv a) (expandedThreeEquiv b) =
    supportState 64 a b := by
  rcases a with a | (⟨k,q,d⟩ | l) <;>
    rcases b with b | (⟨j,r,e⟩ | m)
  all_goals try
    obtain ⟨x,hx⟩ := multiDecode.symm.surjective l
    subst l
    rcases x with ⟨l₁,l₂,l₃⟩ | (⟨l₁,l₂,l₃⟩ | (⟨l₁,l₂,l₃⟩ | ⟨l₁,l₂,l₃⟩))
  all_goals try
    obtain ⟨x,hx⟩ := multiDecode.symm.surjective m
    subst m
    rcases x with ⟨m₁,m₂,m₃⟩ | (⟨m₁,m₂,m₃⟩ | (⟨m₁,m₂,m₃⟩ | ⟨m₁,m₂,m₃⟩))
  all_goals try fin_cases k
  all_goals try fin_cases j
  all_goals
    simp [tensorThree, expandedThreeEquiv, tripleSupportEmbed, tripleSingleEmbed,
      tripleMultiEmbed, supportState, supportTriple, Fin.ext_iff, -Fin.val_eq_zero_iff]
    <;> split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 0 in
theorem expandedThree_tangent (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (a b : ExpandedThreeIndex) :
    tripleTangent C i (expandedThreeEquiv a) (expandedThreeEquiv b) =
    sldTangent 64 (expandedBlock C) i a b := by
  rcases a with a | (⟨k,q,d⟩ | l) <;>
    rcases b with b | (⟨j,r,e⟩ | m)
  all_goals try
    obtain ⟨x,hx⟩ := multiDecode.symm.surjective l
    subst l
    rcases x with ⟨l₁,l₂,l₃⟩ | (⟨l₁,l₂,l₃⟩ | (⟨l₁,l₂,l₃⟩ | ⟨l₁,l₂,l₃⟩))
  all_goals try
    obtain ⟨x,hx⟩ := multiDecode.symm.surjective m
    subst m
    rcases x with ⟨m₁,m₂,m₃⟩ | (⟨m₁,m₂,m₃⟩ | (⟨m₁,m₂,m₃⟩ | ⟨m₁,m₂,m₃⟩))
  all_goals try fin_cases k
  all_goals try fin_cases j
  all_goals
    simp [tripleTangent, expandedThreeEquiv, tripleSupportEmbed, tripleSingleEmbed,
      tripleMultiEmbed, supportState, supportTriple, supportPair, expandedBlock, physicalBlockEntry, excitationEntry, copyIndex,
      copyDigit, copyRest, oneCopyBlock, baseRow, Fin.ext_iff, -Fin.val_eq_zero_iff,
      sldTangent_inl_inl, sldTangent_inl_inr, sldTangent_inr_inl, sldTangent_inr_inr]
    <;> split_ifs <;> norm_num
  all_goals first | omega | ring

theorem familyThree_zero (C : Matrix (Fin 12) (Fin 12) ℝ) :
    familyThree C (fun _ => 0) = supportState 64 := by
  ext a b
  change tensorThree (family C (fun _ => 0))
      (expandedThreeEquiv (expandThree a)) (expandedThreeEquiv (expandThree b)) = _
  rw [family_zero, expandedThree_zero]
  rcases a with a | a <;> rcases b with b | b <;> rfl

theorem threeCopy_tangent_identity (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (a b : ThreeIndex) :
    tripleTangent C i (threeIndexEquiv a) (threeIndexEquiv b) =
    sldTangent 64 (threeBlock C) i a b := by
  change tripleTangent C i (expandedThreeEquiv (expandThree a))
      (expandedThreeEquiv (expandThree b)) = _
  rw [expandedThree_tangent]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [expandThree, expandedBlock, threeBlock, threeCopySLDBlock,
      sldTangent_inl_inl, sldTangent_inl_inr, sldTangent_inr_inl, sldTangent_inr_inr]

theorem familyThree_axis_entry_derivative
    (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) (a b : ThreeIndex) :
    HasDerivAt (fun t : ℝ => familyThree C (axis i t) a b)
      (sldTangent 64 (threeBlock C) i a b) 0 := by
  rw [← threeCopy_tangent_identity C i a b]
  exact tensorThree_axis_entry_derivative C i (threeIndexEquiv a) (threeIndexEquiv b)

theorem threeCopy_born_at_zero (C : Matrix (Fin 12) (Fin 12) ℝ)
    (E : Matrix ThreeIndex ThreeIndex ℂ) :
    born (familyThree C (fun _ => 0)) E = Refinement.rawProbability E / 64 := by
  rw [familyThree_zero]
  exact supportState_bornProbability 64 E

theorem threeCopy_born_hasDerivAt (C : Matrix (Fin 12) (Fin 12) ℝ)
    (i : Fin 3) (E : Matrix ThreeIndex ThreeIndex ℂ) (hE : Eᴴ = E) :
    HasDerivAt (fun t => born (familyThree C (axis i t)) E)
      (Refinement.rawDerivative (threeBlock C) i E / 64) 0 := by
  have h := born_hasDerivAt (fun t => familyThree C (axis i t))
    (sldTangent 64 (threeBlock C) i) E (familyThree_axis_entry_derivative C i)
  rw [show born (sldTangent 64 (threeBlock C) i) E =
      Refinement.rawDerivative (threeBlock C) i E / 64 from
    sldTangent_bornDerivative 64 (threeBlock C) i E hE] at h
  exact h

/-! ## Smoothness and physical statistics of the constructed paired POVM -/

theorem family_smooth (C : Matrix (Fin 12) (Fin 12) ℝ) :
    ContDiff ℝ ⊤ (family C) := by
  have hg : ContDiff ℝ ⊤ (generator C) := by
    unfold generator
    fun_prop
  have he : ContDiff ℝ ⊤ (exp : BaseMatrix → BaseMatrix) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have h₁ := he.comp hg
  have h₂ := he.comp hg.neg
  exact (h₁.mul contDiff_const).mul h₂

def complexify {H : Type*} (A : Matrix H H ℝ) : Matrix H H ℂ :=
  fun a b => (A a b : ℂ)

theorem complexify_positive {H : Type*} [Fintype H] [DecidableEq H]
    (A : Matrix H H ℝ) (hA : A.PosSemidef) : (complexify A).PosSemidef := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix H H ℝ, A = star Y * Y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have he : complexify A = (complexify Y)ᴴ * complexify Y := by
    rw [hY]
    ext i j
    simp [complexify, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_eq_conjTranspose]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def pairedComplex {M : ℕ} (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ) (m : Fin M) (sign : Bool) :
    Matrix ThreeIndex ThreeIndex ℂ :=
  complexify (FiniteMeasurement.pairedEffect
    (FiniteMeasurement.supportEmbed v) (FiniteMeasurement.complementEmbed k)
    m sign)

def residualComplex {M : ℕ} (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ) : Matrix ThreeIndex ThreeIndex ℂ :=
  complexify (FiniteMeasurement.residualEffect
    (FiniteMeasurement.supportEmbed v) (FiniteMeasurement.complementEmbed k))

theorem paired_complex_complete {M : ℕ}
    (v : Fin M → Fin 64 → ℝ) (k : Fin M → Fin 4032 → ℝ)
    (h : FiniteMeasurement.pairedTotal (FiniteMeasurement.supportEmbed v)
      (FiniteMeasurement.complementEmbed k) +
      FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v)
      (FiniteMeasurement.complementEmbed k) = 1) :
    (∑ m, (pairedComplex v k m true + pairedComplex v k m false)) +
      residualComplex v k = 1 := by
  ext a b
  have hh := congrArg (fun X : Matrix ThreeIndex ThreeIndex ℝ => X a b) h
  simp only [FiniteMeasurement.pairedTotal, Matrix.add_apply, Matrix.sum_apply,
    Matrix.one_apply] at hh
  simp [pairedComplex, residualComplex, complexify, Matrix.sum_apply,
    Matrix.add_apply, Matrix.one_apply, ← Complex.ofReal_add, ← Complex.ofReal_sum,
    hh]
  split_ifs <;> norm_num

theorem paired_born_probability {M : ℕ} (C : Matrix (Fin 12) (Fin 12) ℝ)
    (v : Fin M → Fin 64 → ℝ) (k : Fin M → Fin 4032 → ℝ)
    (m : Fin M) (sign : Bool) :
    born (familyThree C (fun _ => 0)) (pairedComplex v k m sign) =
      outcomeProbability v m := by
  rw [threeCopy_born_at_zero]
  unfold outcomeProbability supportNormSq
  cases sign <;>
    simp [Refinement.rawProbability, pairedComplex, complexify,
      FiniteMeasurement.pairedEffect, FiniteMeasurement.supportEmbed,
      FiniteMeasurement.complementEmbed, Matrix.vecMulVec, pow_two,
      Finset.mul_sum]
  all_goals
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem paired_born_derivative {M : ℕ} (C : Matrix (Fin 12) (Fin 12) ℝ)
    (v : Fin M → Fin 64 → ℝ) (k : Fin M → Fin 4032 → ℝ)
    (m : Fin M) (j : Fin 3) (sign : Bool) :
    deriv (fun t => born (familyThree C (axis j t)) (pairedComplex v k m sign)) 0 =
      if sign then rawPositiveDerivative (threeCopySLDBlock C) v k m j
      else rawNegativeDerivative (threeCopySLDBlock C) v k m j := by
  have hp := complexify_positive _ (FiniteMeasurement.pairedEffect_posSemidef
    (FiniteMeasurement.supportEmbed v) (FiniteMeasurement.complementEmbed k) m sign)
  have hd := (threeCopy_born_hasDerivAt C j (pairedComplex v k m sign)
    hp.isHermitian).deriv
  rw [hd]
  cases sign <;>
    simp [Refinement.rawDerivative, threeBlock, pairedComplex, complexify,
      FiniteMeasurement.pairedEffect, FiniteMeasurement.supportEmbed,
      FiniteMeasurement.complementEmbed, Matrix.vecMulVec, Complex.mul_re,
      rawPositiveDerivative, rawNegativeDerivative, div_eq_mul_inv,
      Finset.mul_sum, Finset.sum_mul] <;>
    apply Finset.sum_congr rfl <;> intro a _ <;>
    apply Finset.sum_congr rfl <;> intro l _ <;> ring

/-- Physical attainment: the paired outcomes and one residual outcome
(with estimator zero) form a finite complex POVM, and the actual Born
probabilities and their derivatives give a centered unbiased estimator
and the target covariance. -/
def ThreePhysicalEquality (C : Matrix (Fin 12) (Fin 12) ℝ) : Prop :=
  ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
      (k : Fin M → Fin 4032 → ℝ),
    (∀ m sign, (pairedComplex v k m sign).PosSemidef) ∧
    (residualComplex v k).PosSemidef ∧
    (∑ m, (pairedComplex v k m true + pairedComplex v k m false)) +
      residualComplex v k = 1 ∧
    (∀ i, (∑ m, (estimatorPositive u m i *
      born (familyThree C (fun _ => 0)) (pairedComplex v k m true) +
      estimatorNegative u m i *
      born (familyThree C (fun _ => 0)) (pairedComplex v k m false))) = 0) ∧
    (∀ i j, (∑ m, (estimatorPositive u m i *
      deriv (fun t => born (familyThree C (axis j t)) (pairedComplex v k m true)) 0 +
      estimatorNegative u m i *
      deriv (fun t => born (familyThree C (axis j t)) (pairedComplex v k m false)) 0)) =
      if i = j then 1 else 0) ∧
    (∀ i j, (∑ m, (estimatorPositive u m i * estimatorPositive u m j *
      born (familyThree C (fun _ => 0)) (pairedComplex v k m true) +
      estimatorNegative u m i * estimatorNegative u m j *
      born (familyThree C (fun _ => 0)) (pairedComplex v k m false))) =
      (20 / 57 : ℝ) * (if i = j then 1 else 0))

theorem threeCopy_physical_equality (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    ThreePhysicalEquality C := by
  obtain ⟨M,u,v,k,_,_,hEffects,hResidual,hComplete,hMean,hLocal,hCov,_⟩ :=
    (all_copy_finite_measurement_assertions C hC).2.2
  refine ⟨M,u,v,k, ?_, ?_, paired_complex_complete v k hComplete, ?_, ?_, ?_⟩
  · intro m sign
    exact complexify_positive _ (hEffects m sign)
  · exact complexify_positive _ hResidual
  · intro i
    simpa only [paired_born_probability] using hMean i
  · intro i j
    simp_rw [paired_born_derivative]
    simpa using hLocal i j
  · intro i j
    simpa only [paired_born_probability] using hCov i j


/-! ## Exact rank and copy-dependent SLD information -/

theorem base_rank_four : (supportState 4 : BaseMatrix).rank = 4 := by
  rw [supportState_eq_diagonal, Matrix.rank_diagonal, ← Nat.card_eq_fintype_card]
  have h : Nat.card (Fin 4) = 4 := by simp
  refine Eq.trans ?_ h
  apply Nat.card_congr
  refine {
    toFun := ?_
    invFun := ?_
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨a,ha⟩
    rcases a with a | a
    · exact a
    · exact False.elim (ha rfl)
  · intro a
    exact ⟨Sum.inl a, by norm_num⟩
  · rintro ⟨a,ha⟩
    rcases a with a | a
    · rfl
    · exact False.elim (ha rfl)
  · intro a
    rfl

theorem family_rank_four (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) : (family C θ).rank = 4 := by
  rw [family_rank_constant, base_rank_four]

theorem two_copy_fisher (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) (i j : Fin 3) :
    ((familyTwo C (fun _ => 0) *
      (blockSLD (twoCopyBlock C) i * blockSLD (twoCopyBlock C) j)).trace).re =
      (19 / 10 : ℝ) * (if i = j then 1 else 0) := by
  rw [familyTwo_zero, blockSLD_fisher_eq_partialTrace]
  simp_rw [twoCopyBlock_gram_re C hC]
  rw [twoCopyGram_partialTrace]
  ring

theorem threeBlock_gram_re (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    (i j : Fin 3) (a b : Fin 64) :
    ((threeBlock C * (threeBlock C)ᴴ) (i,a) (j,b)).re =
      threeCopyGram (i,a) (j,b) := by
  have h := congrArg (fun X : Matrix (Fin 3 × Fin 64) (Fin 3 × Fin 64) ℝ =>
    X (i,a) (j,b)) (threeCopySLDBlock_gram C hC)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    stackedSLDBlock] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    threeBlock, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    mul_zero, sub_zero]
  exact h

theorem three_copy_fisher (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) (i j : Fin 3) :
    ((familyThree C (fun _ => 0) *
      (blockSLD (threeBlock C) i * blockSLD (threeBlock C) j)).trace).re =
      (57 / 20 : ℝ) * (if i = j then 1 else 0) := by
  rw [familyThree_zero, blockSLD_fisher_eq_partialTrace]
  simp_rw [threeBlock_gram_re C hC]
  rw [threeCopyGram_partialTrace]
  ring


/-! ## The tensor powers are normalized positive states -/

open scoped Kronecker

theorem familyTwo_eq_kronecker (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) :
    familyTwo C θ = (family C θ ⊗ₖ family C θ).submatrix twoIndexEquiv twoIndexEquiv := by
  rfl

theorem familyThree_eq_kronecker (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) :
    familyThree C θ = (family C θ ⊗ₖ (family C θ ⊗ₖ family C θ)).submatrix
      threeIndexEquiv threeIndexEquiv := by
  ext a b
  let x := threeIndexEquiv a
  let y := threeIndexEquiv b
  change (family C θ x.1 y.1 * family C θ x.2.1 y.2.1) * family C θ x.2.2 y.2.2 =
    family C θ x.1 y.1 * (family C θ x.2.1 y.2.1 * family C θ x.2.2 y.2.2)
  exact mul_assoc _ _ _

theorem trace_submatrix_equiv_self {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix J J ℂ) (e : I ≃ J) :
    (A.submatrix e e).trace = A.trace := by
  change (∑ i : I, A (e i) (e i)) = ∑ j : J, A j j
  exact Equiv.sum_comp e (fun j => A j j)

theorem familyTwo_density (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) :
    (familyTwo C θ).PosSemidef ∧ (familyTwo C θ).trace = 1 := by
  rw [familyTwo_eq_kronecker]
  constructor
  · exact ((family_positive C θ).kronecker (family_positive C θ)).submatrix twoIndexEquiv
  · rw [trace_submatrix_equiv_self, Matrix.trace_kronecker, family_trace_one, one_mul]

theorem familyThree_density (C : Matrix (Fin 12) (Fin 12) ℝ)
    (θ : Fin 3 → ℝ) :
    (familyThree C θ).PosSemidef ∧ (familyThree C θ).trace = 1 := by
  rw [familyThree_eq_kronecker]
  constructor
  · exact ((family_positive C θ).kronecker
      ((family_positive C θ).kronecker (family_positive C θ))).submatrix threeIndexEquiv
  · rw [trace_submatrix_equiv_self, Matrix.trace_kronecker, Matrix.trace_kronecker,
      family_trace_one, one_mul, one_mul]


/-! ## Actual SLD equations for the tensor families at zero -/

theorem one_copy_sld_equation (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) :
    (blockSLD (oneCopyBlock C) i)ᴴ = blockSLD (oneCopyBlock C) i ∧
    HasDerivAt (fun t : ℝ => family C (axis i t))
      ((1 / 2 : ℂ) • (family C (fun _ => 0) * blockSLD (oneCopyBlock C) i +
        blockSLD (oneCopyBlock C) i * family C (fun _ => 0))) 0 := by
  refine ⟨blockSLD_hermitian _ _, ?_⟩
  rw [family_zero]
  exact family_axis_derivative C i

theorem two_copy_sld_equation (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) :
    (blockSLD (twoCopyBlock C) i)ᴴ = blockSLD (twoCopyBlock C) i ∧
    HasDerivAt (fun t : ℝ => familyTwo C (axis i t))
      ((1 / 2 : ℂ) • (familyTwo C (fun _ => 0) * blockSLD (twoCopyBlock C) i +
        blockSLD (twoCopyBlock C) i * familyTwo C (fun _ => 0))) 0 := by
  refine ⟨blockSLD_hermitian _ _, ?_⟩
  rw [familyTwo_zero]
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  exact familyTwo_axis_entry_derivative C i a b

theorem three_copy_sld_equation (C : Matrix (Fin 12) (Fin 12) ℝ) (i : Fin 3) :
    (blockSLD (threeBlock C) i)ᴴ = blockSLD (threeBlock C) i ∧
    HasDerivAt (fun t : ℝ => familyThree C (axis i t))
      ((1 / 2 : ℂ) • (familyThree C (fun _ => 0) * blockSLD (threeBlock C) i +
        blockSLD (threeBlock C) i * familyThree C (fun _ => 0))) 0 := by
  refine ⟨blockSLD_hermitian _ _, ?_⟩
  rw [familyThree_zero]
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  exact familyThree_axis_entry_derivative C i a b

/-- Unified physical PN6 statement at the common zero parameter.
Every occurrence of a Born probability refers to the same smooth
one-copy family or one of its two reindexed Kronecker powers. -/
theorem pn6_physical_main :
    ∃ C : Matrix (Fin 12) (Fin 12) ℝ,
      C * Cᴴ = (1 / 20 : ℝ) • h20Explicit ∧
      ContDiff ℝ ⊤ (family C) ∧
      (∀ θ, (family C θ).PosSemidef ∧ (family C θ).trace = 1 ∧
        (family C θ).rank = 4) ∧
      (∀ θ, (familyTwo C θ).PosSemidef ∧ (familyTwo C θ).trace = 1) ∧
      (∀ θ, (familyThree C θ).PosSemidef ∧ (familyThree C θ).trace = 1) ∧
      (∀ θ, familyTwo C θ =
        (family C θ ⊗ₖ family C θ).submatrix twoIndexEquiv twoIndexEquiv) ∧
      (∀ θ, familyThree C θ =
        (family C θ ⊗ₖ (family C θ ⊗ₖ family C θ)).submatrix threeIndexEquiv threeIndexEquiv) ∧
      (∀ i : Fin 3, (blockSLD (oneCopyBlock C) i)ᴴ = blockSLD (oneCopyBlock C) i ∧
        HasDerivAt (fun t : ℝ => family C (axis i t))
          ((1 / 2 : ℂ) • (family C (fun _ => 0) * blockSLD (oneCopyBlock C) i +
            blockSLD (oneCopyBlock C) i * family C (fun _ => 0))) 0) ∧
      (∀ i : Fin 3, (blockSLD (twoCopyBlock C) i)ᴴ = blockSLD (twoCopyBlock C) i ∧
        HasDerivAt (fun t : ℝ => familyTwo C (axis i t))
          ((1 / 2 : ℂ) • (familyTwo C (fun _ => 0) * blockSLD (twoCopyBlock C) i +
            blockSLD (twoCopyBlock C) i * familyTwo C (fun _ => 0))) 0) ∧
      (∀ i : Fin 3, (blockSLD (threeBlock C) i)ᴴ = blockSLD (threeBlock C) i ∧
        HasDerivAt (fun t : ℝ => familyThree C (axis i t))
          ((1 / 2 : ℂ) • (familyThree C (fun _ => 0) * blockSLD (threeBlock C) i +
            blockSLD (threeBlock C) i * familyThree C (fun _ => 0))) 0) ∧
      (∀ i j : Fin 3, ((family C (fun _ => 0) *
        (blockSLD (oneCopyBlock C) i * blockSLD (oneCopyBlock C) j)).trace).re =
        (19 / 20 : ℝ) * (if i = j then 1 else 0)) ∧
      (∀ i j : Fin 3, ((familyTwo C (fun _ => 0) *
        (blockSLD (twoCopyBlock C) i * blockSLD (twoCopyBlock C) j)).trace).re =
        (19 / 10 : ℝ) * (if i = j then 1 else 0)) ∧
      (∀ i j : Fin 3, ((familyThree C (fun _ => 0) *
        (blockSLD (threeBlock C) i * blockSLD (threeBlock C) j)).trace).re =
        (57 / 20 : ℝ) * (if i = j then 1 else 0)) ∧
      (∀ (N : ℕ) (E : Fin N → BaseMatrix) (est : Fin N → Fin 3 → ℝ),
        (∀ k, (E k).PosSemidef) → (∑ k, E k) = 1 →
        (∀ i : Fin 3, (∑ k, est k i *
          deriv (fun t => born (family C (axis i t)) (E k)) 0) = 1) →
        (∑ k, ∑ i : Fin 3, (est k i)^2 *
          born (family C (fun _ => 0)) (E k)) ≠ 60 / 19) ∧
      (∀ (N : ℕ) (E : Fin N → Matrix TwoIndex TwoIndex ℂ)
          (est : Fin N → Fin 3 → ℝ),
        (∀ k, (E k).PosSemidef) → (∑ k, E k) = 1 →
        (∀ i : Fin 3, (∑ k, est k i *
          deriv (fun t => born (familyTwo C (axis i t)) (E k)) 0) = 1) →
        (∑ k, ∑ i : Fin 3, (est k i)^2 *
          born (familyTwo C (fun _ => 0)) (E k)) ≠ 30 / 19) ∧
      ThreePhysicalEquality C := by
  obtain ⟨C,hC⟩ := exists_baseSLDFactor
  refine ⟨C,hC,family_smooth C, ?_, familyTwo_density C, familyThree_density C,
    familyTwo_eq_kronecker C, familyThree_eq_kronecker C,
    one_copy_sld_equation C, two_copy_sld_equation C, three_copy_sld_equation C,
    one_copy_fisher C hC,
    two_copy_fisher C hC, three_copy_fisher C hC, ?_, ?_,
    threeCopy_physical_equality C hC⟩
  · intro θ
    exact ⟨family_positive C θ, family_trace_one C θ, family_rank_four C θ⟩
  · intro N E est hE hComplete hLocal
    exact oneCopy_physical_noEquality C hC E est hE hComplete hLocal
  · intro N E est hE hComplete hLocal
    exact twoCopy_physical_noEquality C hC E est hE hComplete hLocal

end

end StatisticalBridge
end PN6ThreeCopySLD
