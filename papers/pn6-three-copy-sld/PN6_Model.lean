import Mathlib
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix
open NormedSpace
open scoped Matrix

namespace PN6ThreeCopySLD.Model

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Directional derivative of the matrix exponential at the origin. -/
theorem exp_directional_derivative_at_zero (A : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
  simpa using (hasDerivAt_exp_smul_const A (0 : ℝ))

/-- Fréchet derivative of the matrix exponential at the origin, viewed over ℝ. -/
theorem exp_fderiv_at_zero (A : Matrix n n ℂ) :
    HasFDerivAt Matrix.exp
      (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 0 := by
  exact hasFDerivAt_exp_zero

end PN6ThreeCopySLD.Model
