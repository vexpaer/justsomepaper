module

public import C1HopfQuarticDerivation

@[expose] public section

namespace KiteDynamics
open MvPolynomial

noncomputable section

abbrev C1SymplecticPoly := MvPolynomial (Fin 4) ℝ

def c1HopfRadialX : C1SymplecticPoly := X 0 ^ 2 + X 1 ^ 2
def c1HopfRadialY : C1SymplecticPoly := X 2 ^ 2 + X 3 ^ 2
def c1HopfDotXY : C1SymplecticPoly := X 0 * X 2 + X 1 * X 3
def c1HopfAngularJ : C1SymplecticPoly := X 0 * X 3 - X 1 * X 2

theorem c1_hopf_invariant_relation :
    c1HopfRadialX*c1HopfRadialY = c1HopfDotXY^2 + c1HopfAngularJ^2 := by
  unfold c1HopfRadialX c1HopfRadialY c1HopfDotXY c1HopfAngularJ
  ring

theorem c1_hopf_quadratic_invariants_rotation :
    c1HopfRotationD ℝ c1HopfRadialX = 0 ∧
    c1HopfRotationD ℝ c1HopfRadialY = 0 ∧
    c1HopfRotationD ℝ c1HopfDotXY = 0 ∧
    c1HopfRotationD ℝ c1HopfAngularJ = 0 := by
  simp [c1HopfRotationD,c1HopfRadialX,c1HopfRadialY,c1HopfDotXY,c1HopfAngularJ,
    Derivation.leibniz,smul_eq_mul,pow_two] <;> ring_nf <;> simp

theorem c1_hopf_quadratic_invariants_kinetic :
    c1HopfKineticD ℝ c1HopfRadialX = 2*c1HopfDotXY ∧
    c1HopfKineticD ℝ c1HopfRadialY = 0 ∧
    c1HopfKineticD ℝ c1HopfDotXY = c1HopfRadialY ∧
    c1HopfKineticD ℝ c1HopfAngularJ = 0 := by
  simp [c1HopfKineticD,c1HopfRadialX,c1HopfRadialY,c1HopfDotXY,c1HopfAngularJ,
    Derivation.leibniz,smul_eq_mul,pow_two] <;> ring_nf <;> simp

/-- For quartics represented as a quadratic in the rotation invariants,
an explicit rotation-invariant generator removes all but the three
normal-form monomials. This is a polynomial identity, not a claim that
every invariant quartic has yet been represented in this basis. -/
theorem c1_hopf_invariant_kinetic_remove (A B Cc d e f g h i : ℝ) :
    let r := c1HopfRadialX
    let p := c1HopfRadialY
    let s := c1HopfDotXY
    let j := c1HopfAngularJ
    let Q := C A*r^2 + C B*r*j + C Cc*j^2 +
      C d*r*s + C e*s^2 + C f*s*p + C g*s*j + C h*p^2 + C i*p*j
    let G := C (d/4)*r^2 + C (e/3)*(r*s) + C (f/2)*(r*p) +
      C (g/2)*(r*j) + C h*(s*p) + C i*(s*j)
    c1HopfRotationD ℝ G = 0 ∧ c1HopfKineticD ℝ G =
      Q - (C A*r^2 + C B*r*j + C (Cc-e/3)*j^2) := by
  dsimp only
  obtain ⟨hr,hp,hs,hj⟩ := c1_hopf_quadratic_invariants_rotation
  refine ⟨?_,?_⟩
  · simp [Derivation.leibniz,derivation_C,smul_eq_mul,pow_two,hr,hp,hs,hj]
  obtain ⟨kr,kp,ks,kj⟩ := c1_hopf_quadratic_invariants_kinetic
  simp only [map_add,Derivation.leibniz,derivation_C,smul_eq_mul,pow_two,kr,kp,ks,kj,
    mul_zero,zero_mul,add_zero,zero_add]
  have hd (c : ℝ) {n : ℕ} (hn : 0 < n) :
      C (c/(n:ℝ)) * (n:C1SymplecticPoly) = C c := by
    rw [←map_natCast C n,←map_mul,div_mul_cancel₀ c (by positivity)]
  rw [map_sub]
  have hd₄ := hd d (n := 4) (by decide)
  have he₃ := hd e (n := 3) (by decide)
  have hf₂ := hd f (n := 2) (by decide)
  have hg₂ := hd g (n := 2) (by decide)
  norm_num at hd₄ he₃ hf₂ hg₂
  linear_combination hd₄ * (c1HopfRadialX*c1HopfDotXY) +
    he₃ * c1HopfDotXY^2 + hf₂ * (c1HopfDotXY*c1HopfRadialY) +
    hg₂ * (c1HopfDotXY*c1HopfAngularJ) +
    C (e/3) * c1_hopf_invariant_relation

/-- Quantitative local coercivity of the integrable reduced quartic
after subtracting the conserved angular term. This bounds the truncated
Hamiltonian; it is not a trapping statement for a non-invariant remainder. -/
theorem c1_hopf_truncated_reduced_coercive {a b c r p j : ℝ}
    (ha : 0 < a) (hp : 0 ≤ p) (hj : j^2 ≤ r*p)
    (hsmall : (b^2/(2*a)+|c|)*r ≤ 1/4) :
    (a/2)*r^2+p/4 ≤ p/2+a*r^2+b*r*j+c*j^2 := by
  let K := b^2/(2*a)+|c|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hprod : 0 ≤ (2*a)*(a/2*r^2+b*r*j+(b^2/(2*a))*j^2) := by
    have he : (2*a)*(a/2*r^2+b*r*j+(b^2/(2*a))*j^2) = (a*r+b*j)^2 := by
      field_simp
      ring
    rw [he]
    positivity
  have hy := nonneg_of_mul_nonneg_right hprod (by positivity : 0 < 2*a)
  have hz := mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg j)
  have h₁ := mul_le_mul_of_nonneg_left hj hK
  have h₂ := mul_le_mul_of_nonneg_right hsmall hp
  change (K*r)*p ≤ (1/4)*p at h₂
  have h₃ : K*j^2 ≤ p/4 := by
    calc
      _ ≤ K*(r*p) := h₁
      _ = (K*r)*p := by ring
      _ ≤ (1/4)*p := h₂
      _ = p/4 := by ring
  dsimp [K] at h₃
  nlinarith only [hy,hz,h₃]

end
end KiteDynamics
