module

public import C1HopfPhysicalHomological
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace KiteDynamics
open MvPolynomial

/-- The angularly resonant polynomial is exactly radial on the whole
zero-momentum plane, including the origin. Its coefficient in these
coordinates is its value at the first normalized basis vector. -/
theorem c1_hopf_resonant_quartic_radial {R : C1Poly}
    (hR : R.IsHomogeneous 4) (hrot : c1HopfRotationD ℝ R = 0) (a b : ℝ) :
    eval (![a,b,0,0] : C1Phase) R =
      eval (![1,0,0,0] : C1Phase) R * (a^2+b^2)^2 := by
  let z : ℂ := ⟨a,b⟩
  have hz : ‖z‖ • c1HopfUnitCircle z.arg = (![a,b,0,0] : C1Phase) := by
    funext i
    fin_cases i
    · exact Complex.norm_mul_cos_arg z
    · exact Complex.norm_mul_sin_arg z
    · simp [c1HopfUnitCircle]
    · simp [c1HopfUnitCircle]
  have hc : eval (c1HopfUnitCircle z.arg) R = eval (![1,0,0,0] : C1Phase) R := by
    rw [c1_hopf_resonant_circle_constant hrot z.arg]
    simp [c1HopfUnitCircle]
  have hn : ‖z‖^2 = a^2+b^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a*a+b*b = a^2+b^2
    ring
  rw [←hz,hR.eval_smul,hc,show ‖z‖^4 = (a^2+b^2)^2 by rw [←hn]; ring]
  ring

end KiteDynamics
