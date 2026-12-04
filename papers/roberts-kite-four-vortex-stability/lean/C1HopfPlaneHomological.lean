module

public import Mathlib.Tactic

@[expose] public section

namespace KiteDynamics

/-- Angular mean of a real binary quartic on the Euclidean unit circle. -/
noncomputable def c1BinaryAngularMean (a c e : ℝ) : ℝ := (3*a+c+3*e)/8

/-- The angular derivative of the binary quartic with coefficients
ordered from the first coordinate's fourth power to the second's. -/
noncomputable def c1BinaryAngularDerivative (a b c d e x y : ℝ) : ℝ :=
  -y*(4*a*x^3+3*b*x^2*y+2*c*x*y^2+d*y^3) +
    x*(b*x^3+2*c*x^2*y+3*d*x*y^2+4*e*y^3)

/-- Removing nonconstant angular components needs no division by a coefficient
of the quartic itself. Only the fixed Fourier frequencies 2 and 4 occur. -/
theorem c1_binary_quartic_remove_angle (a b c d e x y : ℝ) :
    let μ := c1BinaryAngularMean a c e
    a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4-μ*(x^2+y^2)^2 =
      c1BinaryAngularDerivative (-b/4) (a-μ) 0 (μ-e) (d/4) x y := by
  dsimp [c1BinaryAngularMean,c1BinaryAngularDerivative]
  ring

/-- A gradient shear of the momentum can be chosen so that the restriction
of the actual quartic to the kernel plane is radial. Its contribution
comes from the cross term of the physical quadratic Hamiltonian. -/
theorem c1_hopf_shear_radial_quartic {ω : ℝ} (hω : ω ≠ 0) (a b c d e x y : ℝ) :
    let μ := c1BinaryAngularMean a c e
    let A := b/(4*ω)
    let B := (μ-a)/ω
    let D := (e-μ)/ω
    let E := -d/(4*ω)
    let sx := 4*A*x^3+3*B*x^2*y+D*y^3
    let sy := B*x^3+3*D*x*y^2+4*E*y^3
    a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4+ω*(x*sy-y*sx) =
      μ*(x^2+y^2)^2 := by
  dsimp [c1BinaryAngularMean]
  field_simp
  ring


/-- The linearization of a gradient momentum shear preserves the canonical
form. The same mixed second derivative occurs in both off-diagonal entries. -/
theorem c1_hopf_gradient_shear_form (sxx sxy syy x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℝ) :
    x₁*(v₁+sxx*u₁+sxy*u₂)+x₂*(v₂+sxy*u₁+syy*u₂) -
      (y₁+sxx*x₁+sxy*x₂)*u₁-(y₂+sxy*x₁+syy*x₂)*u₂ =
        x₁*v₁+x₂*v₂-y₁*u₁-y₂*u₂ := by
  ring

end KiteDynamics
