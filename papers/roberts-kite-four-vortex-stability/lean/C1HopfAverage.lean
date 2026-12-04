module

public import C1HopfNormalPlane
public import C1MidpointQuartic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace KiteDynamics
open Finset MvPolynomial MeasureTheory intervalIntegral Matrix
open scoped Real BigOperators Topology

noncomputable section

private theorem int_cos_four : (∫ t in 0..2*π, Real.cos t ^ 4) = 3*π/4 := by
  rw [show (4:ℕ) = 2+2 by decide, integral_cos_pow]
  simp
  ring

private theorem int_sin_four : (∫ t in 0..2*π, Real.sin t ^ 4) = 3*π/4 := by
  rw [show (4:ℕ) = 2+2 by decide, integral_sin_pow]
  simp
  ring

private theorem int_cos_three_sin : (∫ t in 0..2*π, Real.cos t ^ 3 * Real.sin t) = 0 := by
  conv_lhs => arg 1; ext t; rw [mul_comm]
  simpa using (@integral_sin_pow_odd_mul_cos_pow 0 (2*π) 0 3)

private theorem int_cos_sin_three : (∫ t in 0..2*π, Real.cos t * Real.sin t ^ 3) = 0 := by
  conv_lhs => arg 1; ext t; rw [mul_comm]
  simpa using (@integral_sin_pow_mul_cos_pow_odd 0 (2*π) 3 0)

private theorem int_cos_sq_sin_sq : (∫ t in 0..2*π, Real.cos t ^ 2 * Real.sin t ^ 2) = π/4 := by
  conv_lhs => arg 1; ext t; rw [mul_comm]
  rw [integral_sin_sq_mul_cos_sq]
  rw [show (4:ℝ)*(2*π) = (↑(8:ℕ):ℝ)*π by push_cast; ring, Real.sin_nat_mul_pi]
  simp
  ring

private theorem int_add_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in 0..2*π, f t + g t) = (∫ t in 0..2*π, f t) + ∫ t in 0..2*π, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- A product of four linear combinations of the two circle coordinates has
the three-pairing fourth moment, with exact normalization. -/
theorem c1_circle_four_moment (a b c d p q r s : ℝ) :
    (∫ t in 0..2*π, (a*Real.cos t+p*Real.sin t)*(b*Real.cos t+q*Real.sin t)*
      (c*Real.cos t+r*Real.sin t)*(d*Real.cos t+s*Real.sin t)) =
      (2*π)/8 * ((a*b+p*q)*(c*d+r*s)+(a*c+p*r)*(b*d+q*s)+(a*d+p*s)*(b*c+q*r)) := by
  let C := Real.cos
  let S := Real.sin
  have hfun (t : ℝ) :
      (a*C t+p*S t)*(b*C t+q*S t)*(c*C t+r*S t)*(d*C t+s*S t) =
      (a*b*c*d)*(C t^4) + (p*b*c*d+a*q*c*d+a*b*r*d+a*b*c*s)*(C t^3*S t) +
      (p*q*c*d+p*b*r*d+p*b*c*s+a*q*r*d+a*q*c*s+a*b*r*s)*(C t^2*S t^2) +
      (a*q*r*s+p*b*r*s+p*q*c*s+p*q*r*d)*(C t*S t^3) +
      (p*q*r*s)*(S t^4) := by ring
  change (∫ t in 0..2*π, (a*C t+p*S t)*(b*C t+q*S t)*
    (c*C t+r*S t)*(d*C t+s*S t)) = _
  simp_rw [hfun]
  have hc : Continuous C := Real.continuous_cos
  have hs : Continuous S := Real.continuous_sin
  have h1 : Continuous (fun t => (a*b*c*d)*(C t^4)) := by fun_prop
  have h2 : Continuous (fun t => (p*b*c*d+a*q*c*d+a*b*r*d+a*b*c*s)*(C t^3*S t)) := by fun_prop
  have h3 : Continuous (fun t =>
      (p*q*c*d+p*b*r*d+p*b*c*s+a*q*r*d+a*q*c*s+a*b*r*s)*(C t^2*S t^2)) := by fun_prop
  have h4 : Continuous (fun t => (a*q*r*s+p*b*r*s+p*q*c*s+p*q*r*d)*(C t*S t^3)) := by fun_prop
  have h5 : Continuous (fun t => (p*q*r*s)*(S t^4)) := by fun_prop
  erw [int_add_cont (((h1.add h2).add h3).add h4) h5,
    int_add_cont ((h1.add h2).add h3) h4,int_add_cont (h1.add h2) h3,int_add_cont h1 h2]
  simp only [intervalIntegral.integral_const_mul,C,S,int_cos_four,int_sin_four,int_cos_three_sin,
    int_cos_sin_three,int_cos_sq_sin_sq]
  ring

/-- The fourth partial derivatives divided by 4!, for coordinate contraction. -/
def c1QuarticTensor (Q : C1Poly) (i j k l : Fin 4) : ℝ :=
  (24:ℝ)⁻¹ * (pderiv l (pderiv k (pderiv j (pderiv i Q)))).coeff 0

/-- A quartic homogeneous polynomial is the exact contraction of its
constant fourth-derivative tensor. -/
theorem c1_quartic_tensor_eval {Q : C1Poly} (h : Q.IsHomogeneous 4) (z : C1Phase) :
    eval z Q =
      ∑ i, ∑ j, ∑ k, ∑ l, c1QuarticTensor Q i j k l * (z i*z j*z k*z l) := by
  have h₃ (i : Fin 4) : (pderiv i Q).IsHomogeneous 3 := h.pderiv
  have h₂ (i j : Fin 4) : (pderiv j (pderiv i Q)).IsHomogeneous 2 := (h₃ i).pderiv
  have h₁ (i j k : Fin 4) : (pderiv k (pderiv j (pderiv i Q))).IsHomogeneous 1 :=
    (h₂ i j).pderiv
  have h₀ (i j k l : Fin 4) :
      (pderiv l (pderiv k (pderiv j (pderiv i Q)))).IsHomogeneous 0 :=
    (h₁ i j k).pderiv
  simp_rw [c1_eval_euler (d := 3) h,fun i => c1_eval_euler (d := 2) (h₃ i),
    fun i j => c1_eval_euler (d := 1) (h₂ i j),fun i j k => c1_eval_euler (d := 0) (h₁ i j k),
    fun i j k l => c1_degree_zero_eval (h₀ i j k l),mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold c1QuarticTensor
  push_cast
  ring


/-- Parameterized critical ellipse, in angular rather than physical time. -/
def c1HopfEllipse (s : ℝ) (v w : C1Phase) (t : ℝ) : C1Phase :=
  Real.cos t • v + (Real.sin t / Real.sqrt s) • w

/-- The exact rational covariance used by the coefficient certificate. -/
def c1HopfCovariance (s : ℝ) (v w : C1Phase) (i j : Fin 4) : ℝ :=
  v i*v j + w i*w j/s

theorem c1_hopf_four_moment {s : ℝ} (hs : 0 < s) (v w : C1Phase) (i j k l : Fin 4) :
    let E := c1HopfEllipse s v w
    let G := c1HopfCovariance s v w
    (∫ t in 0..2*π, E t i*E t j*E t k*E t l) =
      (2*π)/8 * (G i j * G k l + G i k * G j l + G i l * G j k) := by
  dsimp only
  let ω := Real.sqrt s
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsquare : ω*ω = s := by simpa [ω,pow_two] using Real.sq_sqrt hs.le
  have he (t : ℝ) (i : Fin 4) :
      c1HopfEllipse s v w t i = v i * Real.cos t + (w i/ω) * Real.sin t := by
    simp [c1HopfEllipse,ω,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  have hg (i j : Fin 4) :
      v i*v j + w i/ω * (w j/ω) = c1HopfCovariance s v w i j := by
    rw [div_mul_div_comm,hsquare]
    rfl
  simp_rw [he,c1_circle_four_moment,hg]

private theorem int_finsetSum_cont {ι : Type*} {u : Finset ι} {F : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (F i)) :
    (∫ t in 0..2*π, ∑ i ∈ u, F i t) = ∑ i ∈ u, ∫ t in 0..2*π, F i t :=
  integral_finsetSum fun i _ => (hf i).intervalIntegrable _ _

/-- Actual normalized period average, with no square roots in its coefficient
formula. This is the same contraction as the three pairings of circle
moments used by the rational certificate. -/
theorem c1_hopf_quartic_average {Q : C1Poly} (h : Q.IsHomogeneous 4) {s : ℝ} (hs : 0 < s)
    (v w : C1Phase) :
    let G := c1HopfCovariance s v w
    (∫ t in 0..2*π, eval (c1HopfEllipse s v w t) Q) / (2*π) =
      ∑ i, ∑ j, ∑ k, ∑ l, c1QuarticTensor Q i j k l *
        ((G i j * G k l + G i k * G j l + G i l * G j k)/8) := by
  dsimp only
  have hE (i : Fin 4) : Continuous (fun t => c1HopfEllipse s v w t i) := by
    simp only [c1HopfEllipse,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  simp_rw [c1_quartic_tensor_eval h]
  let E := c1HopfEllipse s v w
  let F (i j k l : Fin 4) (t : ℝ) := c1QuarticTensor Q i j k l * (E t i*E t j*E t k*E t l)
  have hF (i j k l : Fin 4) : Continuous (F i j k l) := by dsimp only [F,E]; fun_prop
  change (∫ t in 0..2*π, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, F i j k l t) / (2*π) = _
  have he : (∫ t in 0..2*π, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, F i j k l t) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∫ t in 0..2*π, F i j k l t := by
    rw [int_finsetSum_cont (F := fun i t => ∑ j, ∑ k, ∑ l, F i j k l t)
      (fun i => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        continuous_finsetSum _ fun l _ => hF i j k l)]
    refine sum_congr rfl fun i _ => ?_
    rw [int_finsetSum_cont (F := fun j t => ∑ k, ∑ l, F i j k l t)
      (fun j => continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => hF i j k l)]
    refine sum_congr rfl fun j _ => ?_
    rw [int_finsetSum_cont (F := fun k t => ∑ l, F i j k l t)
      (fun k => continuous_finsetSum _ fun l _ => hF i j k l)]
    refine sum_congr rfl fun k _ => ?_
    exact int_finsetSum_cont (F := fun l t => F i j k l t) (hF i j k)
  rw [he]
  dsimp only [F,E]
  simp_rw [intervalIntegral.integral_const_mul,c1_hopf_four_moment hs]
  simp_rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  field_simp [Real.pi_ne_zero]


/-- Rescaling the angle by the physical frequency gives a solution of the
real linearized ODE, not a formal parametrization of unrelated vectors. -/
theorem c1_hopf_ellipse_solves {A : C1RealMatrix} {s : ℝ} (hs : 0 < s)
    (h : Matrix.charpoly A = (Polynomial.X^2+Polynomial.C s)^2)
    (e : C1Phase) (t : ℝ) :
    let v := c1HopfNilpotent A s *ᵥ e
    let w := A *ᵥ v
    let γ := fun u : ℝ => c1HopfEllipse s v w (Real.sqrt s * u)
    HasDerivAt γ (A *ᵥ γ t) t := by
  dsimp only
  let ω := Real.sqrt s
  let v := c1HopfNilpotent A s *ᵥ e
  let w := A *ᵥ v
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsquare : ω^2 = s := Real.sq_sqrt hs.le
  have ha : A *ᵥ w = (-s) • v := (c1_hopf_nilpotent_plane_dynamics hs.ne' h e).2.2
  have ht : HasDerivAt (fun u : ℝ => ω*u) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hder := (ht.cos.smul_const v).add ((ht.sin.div_const ω).smul_const w)
  convert hder using 1
  · rfl
  change A *ᵥ (Real.cos (ω*t) • v + (Real.sin (ω*t)/ω) • w) = _
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,ha,smul_smul]
  change Real.cos (ω*t) • w + (Real.sin (ω*t)/ω * -s) • v = _
  have hsimp : Real.sin (ω*t) / ω * -s = -Real.sin (ω*t)*ω := by
    field_simp [hω]
    rw [← hsquare]
    ring
  rw [hsimp, mul_div_cancel_right₀ _ hω, add_comm]

/-- For the physical Hopf vector the algebraic quartic that is actually
realized by the exact symplectic pullback admits the rational pairing formula. -/
theorem c1_hopf_physical_quartic_average {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) (hm : kiteCirculation k l+3 ≠ 0) (hm₀ : kiteCirculation k l ≠ 0)
    (hs : 0 < c1ReducedTrace k l / 2) :
    let m := kiteCirculation k l
    let H := c1EnergyHomogeneous m k l
    let A : C1RealMatrix := c1PhysicalMatrix k l
    let s := c1ReducedTrace k l / 2
    let v := c1HopfNilpotent A s *ᵥ c1Basis 0
    let w := A *ᵥ v
    let G := c1HopfCovariance s v w
    ∃ χ : C1Poly, χ.IsHomogeneous 3 ∧ c1ReflectionSubst χ = -χ ∧
      c1Bracket m χ (H 2) = H 3 ∧
      ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
        fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ x in nhds (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = c1SectionTwoForm m u v) ∧
        let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
        C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
          (eval x (H 0) + eval x (H 2) + eval x Q)) 5 ∧
        (∫ t in 0..2*π, eval (c1HopfEllipse s v w t) Q) / (2*π) =
          ∑ i, ∑ j, ∑ k, ∑ l, c1QuarticTensor Q i j k l *
            ((G i j * G k l + G i k * G j l + G i l * G j k)/8) := by
  dsimp only
  let m := kiteCirculation k l
  let H := c1EnergyHomogeneous m k l
  obtain ⟨χ,hχ,hr,hb,Φ,h0,ha,hd,hform,hjet⟩ := c1_midpoint_quartic_on_window hk hl hF hm hm₀
  have hh (d : ℕ) : (H d).IsHomogeneous d := c1_energy_component_homogeneous m k l d
  have hbr : (c1Bracket m (H 3) χ).IsHomogeneous 4 := c1_bracket_homogeneous (hh 3) hχ
  have hQ : (H 4 + C (1/2) * c1Bracket m (H 3) χ).IsHomogeneous 4 :=
    (hh 4).add (by simpa using (isHomogeneous_C (σ := Fin 4) (1/2:ℝ)).mul hbr)
  exact ⟨χ,hχ,hr,hb,Φ,h0,ha,hd,hform,hjet,c1_hopf_quartic_average hQ hs _ _⟩

end
end KiteDynamics
