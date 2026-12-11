import Mathlib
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

end PN6ThreeCopySLD.Model
