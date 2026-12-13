import Mathlib
import PN6_Refinement
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace PN6ThreeCopySLD.Model

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem matrix_op_top_eq_pi :
    (Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :
      TopologicalSpace (Matrix n n ℂ)) = instTopologicalSpaceMatrix := by
  apply le_antisymm
  · exact continuous_id_iff_le.mp
      (LinearMap.continuous_of_finiteDimensional
        (LinearMap.id : Matrix n n ℂ →ₗ[ℝ] (n → n → ℂ)))
  · letI : TopologicalSpace (Matrix n n ℂ) :=
      Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact continuous_id_iff_le.mp
      (LinearMap.continuous_of_finiteDimensional
        (LinearMap.id : (n → n → ℂ) →ₗ[ℝ] Matrix n n ℂ))

theorem exp_directional_derivative_at_zero (A : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  have h : @HasDerivAt ℝ _ (Matrix n n ℂ) _ _
      Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using (hasDerivAt_exp_smul_const A (0 : ℝ))
  rwa [matrix_op_top_eq_pi (n := n)] at h

theorem exp_fderiv_at_zero :
    HasFDerivAt (exp : Matrix n n ℂ → Matrix n n ℂ)
      (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 0 := by
  exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)

/-- Along each real parameter ray, the unitary-conjugation model has the
commutator derivative at zero. -/
theorem conjugation_derivative_at_zero (A rho : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • A) * rho * exp (t • (-A)))
      (A * rho - rho * A) 0 := by
  have hA : @HasDerivAt ℝ _ (Matrix n n ℂ) _ _
      Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using (hasDerivAt_exp_smul_const A (0 : ℝ))
  have hN : @HasDerivAt ℝ _ (Matrix n n ℂ) _ _
      Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (fun t : ℝ => exp (t • (-A))) (-A) 0 := by
    simpa using (hasDerivAt_exp_smul_const (-A) (0 : ℝ))
  have h : @HasDerivAt ℝ _ (Matrix n n ℂ) _ _
      Matrix.linftyOpNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (fun t : ℝ => exp (t • A) * rho * exp (t • (-A))) (A * rho - rho * A) 0 := by
    simpa [sub_eq_add_neg] using (hA.mul_const rho).mul hN
  rwa [matrix_op_top_eq_pi (n := n)] at h

/-- Conjugation by the matrix exponential and its inverse preserves rank. -/
theorem conjugation_preserves_rank (A rho : Matrix n n ℂ) :
    (exp A * rho * exp (-A)).rank = rho.rank := by
  have hA := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)
  have hN := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (-A))
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hN,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hA]

/-- The exponential of a skew-Hermitian generator is unitary. -/
theorem exp_skewHermitian_unitary (A : Matrix n n ℂ) (hA : Aᴴ = -A) :
    (exp A) * (exp A)ᴴ = 1 := by
  rw [← Matrix.exp_conjTranspose, hA, ← Matrix.exp_add_of_commute A (-A)
    (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]


/-! ## Concrete block state, SLD, and unitary generator -/

noncomputable section
open scoped BigOperators

variable {p s c : Type*} [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c]

/-- Uniform state on the support, with zero complement. -/
def supportState (d : ℝ) : Matrix (s ⊕ c) (s ⊕ c) ℂ
  | Sum.inl a, Sum.inl b => if a = b then (d : ℂ)⁻¹ else 0
  | _, _ => 0

/-- Hermitian off-diagonal SLD, with the complement block chosen zero. -/
def blockSLD (B : Matrix (p × s) c ℂ) (i : p) :
    Matrix (s ⊕ c) (s ⊕ c) ℂ
  | Sum.inl a, Sum.inr l => B (i,a) l
  | Sum.inr l, Sum.inl a => star (B (i,a) l)
  | _, _ => 0

/-- Skew-Hermitian generator giving the SLD tangent under exp(tA). -/
def blockGenerator (B : Matrix (p × s) c ℂ) (i : p) :
    Matrix (s ⊕ c) (s ⊕ c) ℂ
  | Sum.inl a, Sum.inr l => -(B (i,a) l) / 2
  | Sum.inr l, Sum.inl a => star (B (i,a) l) / 2
  | _, _ => 0

omit [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c] in
theorem blockSLD_hermitian (B : Matrix (p × s) c ℂ) (i : p) :
    (blockSLD B i)ᴴ = blockSLD B i := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [blockSLD, Matrix.conjTranspose_apply]

omit [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c] in
theorem blockGenerator_skewHermitian (B : Matrix (p × s) c ℂ) (i : p) :
    (blockGenerator B i)ᴴ = -blockGenerator B i := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [blockGenerator, Matrix.conjTranspose_apply] <;> ring

omit [DecidableEq c] in
theorem supportState_mul (d : ℝ) (X : Matrix (s ⊕ c) (s ⊕ c) ℂ)
    (a b : s ⊕ c) :
    (supportState (s := s) (c := c) d * X) a b =
      match a with
      | Sum.inl _ => (d : ℂ)⁻¹ * X a b
      | Sum.inr _ => 0 := by
  rcases a with a | a <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState, ite_mul]

omit [DecidableEq c] in
theorem mul_supportState (d : ℝ) (X : Matrix (s ⊕ c) (s ⊕ c) ℂ)
    (a b : s ⊕ c) :
    (X * supportState (s := s) (c := c) d) a b =
      match b with
      | Sum.inl _ => X a b * (d : ℂ)⁻¹
      | Sum.inr _ => 0 := by
  rcases b with b | b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState, mul_ite]

/-- The SLD equation is an identity of actual complex matrices. -/
omit [DecidableEq c] in
theorem blockGenerator_commutator_eq_SLD (d : ℝ)
    (B : Matrix (p × s) c ℂ) (i : p) :
    blockGenerator B i * supportState d -
      supportState d * blockGenerator B i =
      (1 / 2 : ℂ) •
        (supportState d * blockSLD B i + blockSLD B i * supportState d) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState,
      blockGenerator, blockSLD, ite_mul, mul_ite] <;> ring

/-- The actual unitary density-matrix ray has the SLD tangent at zero. -/
theorem blockModel_hasSLD_derivative (d : ℝ)
    (B : Matrix (p × s) c ℂ) (i : p) :
    HasDerivAt
      (fun t : ℝ => exp (t • blockGenerator B i) * supportState d *
        exp (t • (-blockGenerator B i)))
      ((1 / 2 : ℂ) •
        (supportState d * blockSLD B i + blockSLD B i * supportState d)) 0 := by
  rw [← blockGenerator_commutator_eq_SLD d B i]
  exact conjugation_derivative_at_zero (blockGenerator B i) (supportState d)

/-- Born probability for the uniform support state is precisely the raw
probability divided by the support dimension. -/
omit [DecidableEq c] in
theorem supportState_bornProbability (d : ℝ)
    (E : Matrix (s ⊕ c) (s ⊕ c) ℂ) :
    ((supportState d * E).trace).re = Refinement.rawProbability E / d := by
  have hInl (a : s) :
      (supportState (s := s) (c := c) d * E) (Sum.inl a) (Sum.inl a) =
        ((d⁻¹ : ℝ) : ℂ) * E (Sum.inl a) (Sum.inl a) := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState, ite_mul,
      Complex.ofReal_inv]
  have hInr (l : c) :
      (supportState (s := s) (c := c) d * E) (Sum.inr l) (Sum.inr l) = 0 := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    hInl, hInr, Finset.sum_const_zero, add_zero, Complex.re_sum]
  simp [Refinement.rawProbability, Complex.mul_re, div_eq_mul_inv,
    Finset.mul_sum, mul_comm]


/-! ## Born derivative and Fisher information of the actual matrices -/

open scoped ComplexOrder MatrixOrder

omit [Fintype s] [Fintype c] in
theorem supportState_eq_diagonal (d : ℝ) :
    (supportState d : Matrix (s ⊕ c) (s ⊕ c) ℂ) =
      Matrix.diagonal (fun x : s ⊕ c =>
        match x with
        | Sum.inl _ => ((d⁻¹ : ℝ) : ℂ)
        | Sum.inr _ => 0) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [supportState, Matrix.diagonal, Complex.ofReal_inv]

omit [Fintype s] [Fintype c] in
theorem supportState_positive (d : ℝ) (hd : 0 < d) :
    (supportState d : Matrix (s ⊕ c) (s ⊕ c) ℂ).PosSemidef := by
  rw [supportState_eq_diagonal]
  rw [Matrix.posSemidef_diagonal_iff]
  intro a
  rcases a with a | a
  · exact RCLike.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hd.le, by simp⟩
  · exact le_refl 0

theorem supportState_trace_one (hs : 0 < Fintype.card s) :
    (supportState (Fintype.card s : ℝ) :
      Matrix (s ⊕ c) (s ⊕ c) ℂ).trace = 1 := by
  rw [supportState_eq_diagonal]
  have h : ((Fintype.card s : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  simp [Matrix.trace, Fintype.sum_sum_type, Complex.ofReal_inv, h]

/-- The SLD Fisher information is the normalized partial trace of the
support-to-complement Gram, with no abstract statistical assumptions. -/
theorem blockSLD_fisher_eq_partialTrace (d : ℝ)
    (B : Matrix (p × s) c ℂ) (i j : p) :
    ((supportState d * (blockSLD B i * blockSLD B j)).trace).re =
      (∑ a : s, ((B * Bᴴ) (i,a) (j,a)).re) / d := by
  rw [supportState_bornProbability]
  unfold Refinement.rawProbability
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, blockSLD]

def sldTangent (d : ℝ) (B : Matrix (p × s) c ℂ) (i : p) :
    Matrix (s ⊕ c) (s ⊕ c) ℂ :=
  (1 / 2 : ℂ) • (supportState d * blockSLD B i + blockSLD B i * supportState d)

omit [DecidableEq c] in
theorem sldTangent_inl_inl (d : ℝ) (B : Matrix (p × s) c ℂ)
    (i : p) (a b : s) :
    sldTangent d B i (Sum.inl a) (Sum.inl b) = 0 := by
  simp [sldTangent, Matrix.mul_apply, Fintype.sum_sum_type, supportState,
    blockSLD, mul_ite]

omit [DecidableEq c] in
theorem sldTangent_inr_inr (d : ℝ) (B : Matrix (p × s) c ℂ)
    (i : p) (a b : c) :
    sldTangent d B i (Sum.inr a) (Sum.inr b) = 0 := by
  simp [sldTangent, Matrix.mul_apply, supportState, blockSLD]

omit [DecidableEq c] in
theorem sldTangent_inl_inr (d : ℝ) (B : Matrix (p × s) c ℂ)
    (i : p) (a : s) (l : c) :
    sldTangent d B i (Sum.inl a) (Sum.inr l) =
      ((d⁻¹ / 2 : ℝ) : ℂ) * B (i,a) l := by
  simp [sldTangent, Matrix.mul_apply, Fintype.sum_sum_type, supportState,
    blockSLD, ite_mul, Complex.ofReal_inv, Complex.ofReal_div]
  ring

omit [DecidableEq c] in
theorem sldTangent_inr_inl (d : ℝ) (B : Matrix (p × s) c ℂ)
    (i : p) (l : c) (a : s) :
    sldTangent d B i (Sum.inr l) (Sum.inl a) =
      ((d⁻¹ / 2 : ℝ) : ℂ) * star (B (i,a) l) := by
  simp [sldTangent, Matrix.mul_apply, Fintype.sum_sum_type, supportState,
    blockSLD, mul_ite, Complex.ofReal_inv, Complex.ofReal_div]
  ring

theorem ofReal_mul_re (x : ℝ) (z : ℂ) :
    ((x : ℂ) * z).re = x * z.re := by
  simp [Complex.mul_re]

/-- The trace of the actual SLD tangent against any Hermitian effect is
the normalized raw derivative used by the finite POVM obstruction. -/
theorem sldTangent_bornDerivative (d : ℝ)
    (B : Matrix (p × s) c ℂ) (i : p)
    (E : Matrix (s ⊕ c) (s ⊕ c) ℂ) (hE : Eᴴ = E) :
    ((sldTangent d B i * E).trace).re =
      Refinement.rawDerivative B i E / d := by
  classical
  let t : ℝ := d⁻¹ / 2
  have hEntry (a : s) (l : c) :
      E (Sum.inl a) (Sum.inr l) = star (E (Sum.inr l) (Sum.inl a)) := by
    have h := congrArg (fun X : Matrix (s ⊕ c) (s ⊕ c) ℂ =>
      X (Sum.inl a) (Sum.inr l)) hE
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hLeft (a : s) :
      ((sldTangent d B i * E) (Sum.inl a) (Sum.inl a)).re =
        ∑ l : c, t * (B (i,a) l * E (Sum.inr l) (Sum.inl a)).re := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, sldTangent_inl_inl,
      sldTangent_inl_inr, zero_mul, Finset.sum_const_zero, zero_add, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_assoc, ofReal_mul_re]
  have hRight (l : c) :
      ((sldTangent d B i * E) (Sum.inr l) (Sum.inr l)).re =
        ∑ a : s, t * (B (i,a) l * E (Sum.inr l) (Sum.inl a)).re := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, sldTangent_inr_inl,
      sldTangent_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_assoc, ofReal_mul_re, hEntry a l]
    have h : (star (B (i,a) l) * star (E (Sum.inr l) (Sum.inl a))).re =
        (B (i,a) l * E (Sum.inr l) (Sum.inl a)).re := by
      simp [Complex.mul_re]
    rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Complex.add_re, Complex.re_sum, hLeft, hRight]
  have hSwap :
      (∑ l : c, ∑ a : s, t * (B (i,a) l * E (Sum.inr l) (Sum.inl a)).re) =
      ∑ a : s, ∑ l : c, t * (B (i,a) l * E (Sum.inr l) (Sum.inl a)).re :=
    Finset.sum_comm
  rw [hSwap]
  simp_rw [← Finset.mul_sum]
  unfold Refinement.rawDerivative
  dsimp [t]
  ring

end

end PN6ThreeCopySLD.Model

#print axioms PN6ThreeCopySLD.Model.supportState_positive
#print axioms PN6ThreeCopySLD.Model.supportState_trace_one
#print axioms PN6ThreeCopySLD.Model.blockSLD_fisher_eq_partialTrace
#print axioms PN6ThreeCopySLD.Model.sldTangent_bornDerivative
