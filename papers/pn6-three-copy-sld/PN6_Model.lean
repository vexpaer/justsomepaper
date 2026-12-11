import Mathlib
import PN6_Refinement
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace PN6ThreeCopySLD.Model

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exp_directional_derivative_at_zero (A : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  simpa using (hasDerivAt_exp_smul_const A (0 : ℝ))

theorem exp_fderiv_at_zero :
    HasFDerivAt (exp : Matrix n n ℂ → Matrix n n ℂ)
      (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 0 := by
  exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)

/-- Along each real parameter ray, the unitary-conjugation model has the
commutator derivative at zero. -/
theorem conjugation_derivative_at_zero (A rho : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • A) * rho * exp (t • (-A)))
      (A * rho - rho * A) 0 := by
  have h := ((exp_directional_derivative_at_zero A).mul_const rho).mul
    (exp_directional_derivative_at_zero (-A))
  simpa [sub_eq_add_neg] using h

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

theorem blockSLD_hermitian (B : Matrix (p × s) c ℂ) (i : p) :
    (blockSLD B i)ᴴ = blockSLD B i := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [blockSLD, Matrix.conjTranspose_apply]

theorem blockGenerator_skewHermitian (B : Matrix (p × s) c ℂ) (i : p) :
    (blockGenerator B i)ᴴ = -blockGenerator B i := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [blockGenerator, Matrix.conjTranspose_apply]

theorem supportState_mul (d : ℝ) (X : Matrix (s ⊕ c) (s ⊕ c) ℂ)
    (a b : s ⊕ c) :
    (supportState d * X) a b =
      match a with
      | Sum.inl _ => (d : ℂ)⁻¹ * X a b
      | Sum.inr _ => 0 := by
  classical
  rcases a with a | a <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState, ite_mul]

theorem mul_supportState (d : ℝ) (X : Matrix (s ⊕ c) (s ⊕ c) ℂ)
    (a b : s ⊕ c) :
    (X * supportState d) a b =
      match b with
      | Sum.inl _ => X a b * (d : ℂ)⁻¹
      | Sum.inr _ => 0 := by
  classical
  rcases b with b | b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, supportState, mul_ite]

/-- The SLD equation is an identity of actual complex matrices. -/
theorem blockGenerator_commutator_eq_SLD (d : ℝ)
    (B : Matrix (p × s) c ℂ) (i : p) :
    blockGenerator B i * supportState d -
      supportState d * blockGenerator B i =
      (1 / 2 : ℂ) •
        (supportState d * blockSLD B i + blockSLD B i * supportState d) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    mul_supportState, supportState_mul]
  rcases a with a | a <;> rcases b with b | b <;>
    simp [blockGenerator, blockSLD] <;> ring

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
theorem supportState_bornProbability (d : ℝ)
    (E : Matrix (s ⊕ c) (s ⊕ c) ℂ) :
    ((supportState d * E).trace).re = Refinement.rawProbability E / d := by
  classical
  simp only [Matrix.trace, Complex.re_sum, Fintype.sum_sum_type, supportState_mul]
  simp [Refinement.rawProbability, ← Complex.ofReal_inv, Complex.mul_re,
    div_eq_mul_inv, Finset.mul_sum, mul_comm]

end

end PN6ThreeCopySLD.Model
