module

public import C1HopfCanonicalPlane

@[expose] public section

namespace KiteDynamics
open Matrix MvPolynomial

private theorem form_smul_both (m a b : ℝ) (u v : C1Phase) :
    c1SectionTwoForm m (a • u) (b • v) = (a*b) * c1SectionTwoForm m u v := by
  simp [c1SectionTwoForm, Pi.smul_apply, smul_eq_mul]
  ring

/-- Real, normalized Darboux frame for the positive nonsemisimple elliptic block.
The action on the columns uses positive unit kinetic term. -/
theorem c1_hopf_normalized_frame {m s : ℝ} {A : C1RealMatrix}
    (hs : 0 < s) (hA : ∀ u v : C1Phase, c1SectionTwoForm m (A *ᵥ u) v =
      -c1SectionTwoForm m u (A *ᵥ v))
    (hc : A.charpoly = (Polynomial.X^2+Polynomial.C s)^2)
    (e : C1Phase) (hα : 0 < c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ e) e) :
    let B := c1SectionTwoForm m
    let v := c1HopfNilpotent A s *ᵥ e
    let a := Real.sqrt (B v e)
    let ω := Real.sqrt s
    let x₁ := a⁻¹ • v
    let x₂ := (a*ω)⁻¹ • (A *ᵥ v)
    ∃ y₁ y₂ : C1Phase,
      B x₁ x₂ = 0 ∧ B y₁ y₂ = 0 ∧
      B x₁ y₁ = 1 ∧ B x₂ y₂ = 1 ∧ B x₁ y₂ = 0 ∧ B x₂ y₁ = 0 ∧
      A *ᵥ x₁ = ω • x₂ ∧ A *ᵥ x₂ = (-ω) • x₁ ∧
      A *ᵥ y₁ = x₁ + ω • y₂ ∧ A *ᵥ y₂ = x₂ + (-ω) • y₁ := by
  dsimp only
  let B := c1SectionTwoForm m
  let N := c1HopfNilpotent A s
  let J := A-N
  let v := N *ᵥ e
  let α := B v e
  let a := Real.sqrt α
  let ω := Real.sqrt s
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hα₂ : a^2 = α := Real.sq_sqrt hα.le
  have hs₂ : ω^2 = s := Real.sq_sqrt hs.le
  obtain ⟨f,hf,hjf,hxx,hyy,hxy,hjj,hxj,hjx⟩ := c1_hopf_positive_jordan_frame hs hA hc e hα
  change N *ᵥ f = v at hf
  change N *ᵥ (J *ᵥ f) = J *ᵥ v at hjf
  change B v (J *ᵥ v) = 0 at hxx
  change B f (J *ᵥ f) = 0 at hyy
  change B v f = α at hxy
  change B (J *ᵥ v) (J *ᵥ f) = s*α at hjj
  change B v (J *ᵥ f) = 0 at hxj
  change B (J *ᵥ v) f = 0 at hjx
  obtain ⟨hn,_,hjs,_⟩ := c1_hopf_jordan_split hs.ne' hc
  change N*N = 0 at hn
  change J*J = (-s) • 1 at hjs
  have hvj : J *ᵥ v = A *ᵥ v := by
    simp [J,sub_mulVec,show N *ᵥ v = 0 by simp [v,mulVec_mulVec,hn]]
  have hvv : A *ᵥ (A *ᵥ v) = (-s) • v :=
    (c1_hopf_nilpotent_plane_dynamics hs.ne' hc e).2.2
  have hAf : A *ᵥ f = v + J *ᵥ f := by
    rw [show A = N + J by simp [J]]
    rw [add_mulVec]
    exact congrArg (fun p : C1Phase => p + J *ᵥ f) hf
  have hJjf : J *ᵥ (J *ᵥ f) = (-s) • f := by
    rw [mulVec_mulVec,hjs,smul_mulVec,one_mulVec]
  have hAjf : A *ᵥ (J *ᵥ f) = A *ᵥ v + (-s) • f := by
    calc
      A *ᵥ (J *ᵥ f) = N *ᵥ (J *ᵥ f) + J *ᵥ (J *ᵥ f) := by
        rw [←add_mulVec,show N + J = A by simp [J]]
      _ = _ := by rw [hjf,hvj,hJjf]
  let x₁ : C1Phase := a⁻¹ • v
  let x₂ : C1Phase := (a*ω)⁻¹ • (A *ᵥ v)
  let p : C1Phase := a⁻¹ • f
  let q : C1Phase := (a*ω)⁻¹ • (J *ᵥ f)
  change ∃ y₁ y₂ : C1Phase,
    B x₁ x₂ = 0 ∧ B y₁ y₂ = 0 ∧
    B x₁ y₁ = 1 ∧ B x₂ y₂ = 1 ∧ B x₁ y₂ = 0 ∧ B x₂ y₁ = 0 ∧
    A *ᵥ x₁ = ω • x₂ ∧ A *ᵥ x₂ = (-ω) • x₁ ∧
    A *ᵥ y₁ = x₁ + ω • y₂ ∧ A *ᵥ y₂ = x₂ + (-ω) • y₁
  have hB (r t : ℝ) (u w : C1Phase) : B (r • u) (t • w) = (r*t)*B u w :=
    form_smul_both m r t u w
  have hr : ω*(a*ω)⁻¹ = a⁻¹ := by field_simp
  have ht : (a*ω)⁻¹*(-s) = (-ω)*a⁻¹ := by rw [←hs₂]; field_simp
  refine ⟨p,q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [x₁,x₂,←hvj,hB,hxx,mul_zero]
  · simp only [p,q,hB,hyy,mul_zero]
  · simp only [x₁,p,hB,hxy,←hα₂]
    field_simp
  · simp only [x₂,q,←hvj,hB,hjj,←hα₂,←hs₂]
    field_simp
  · simp only [x₁,q,hB,hxj,mul_zero]
  · simp only [x₂,p,←hvj,hB,hjx,mul_zero]
  · simp only [x₁,x₂,mulVec_smul,smul_smul,hr]
  · simp only [x₂,x₁,mulVec_smul,hvv,smul_smul,ht]
  · simp only [p,q,x₁,mulVec_smul,hAf,smul_add,smul_smul,hr]
  · simp only [p,q,x₂,mulVec_smul,hAjf,smul_add,smul_smul,ht]

private theorem ce_add_left (m : ℝ) (u v w : C1Phase) :
    c1SectionTwoForm m (u+v) w = c1SectionTwoForm m u w+c1SectionTwoForm m v w := by
  simp only [c1SectionTwoForm,Pi.add_apply]
  ring

private theorem ce_add_right (m : ℝ) (u v w : C1Phase) :
    c1SectionTwoForm m u (v+w) = c1SectionTwoForm m u v+c1SectionTwoForm m u w := by
  simp only [c1SectionTwoForm,Pi.add_apply]
  ring

private theorem ce_self (m : ℝ) (u : C1Phase) : c1SectionTwoForm m u u = 0 := by
  simp only [c1SectionTwoForm]
  ring

private theorem ce_skew (m : ℝ) (u v : C1Phase) :
    c1SectionTwoForm m u v = -c1SectionTwoForm m v u := by
  simp only [c1SectionTwoForm]
  ring

noncomputable def c1HopfCoordinates (x₁ x₂ y₁ y₂ : C1Phase) (a b c d : ℝ) : C1Phase :=
  a • x₁ + b • x₂ + c • y₁ + d • y₂

/-- Normalized basis pairing, stated on arbitrary coordinates. -/
theorem c1_hopf_coordinates_symplectic (m : ℝ) (x₁ x₂ y₁ y₂ : C1Phase)
    (hxx : c1SectionTwoForm m x₁ x₂ = 0) (hyy : c1SectionTwoForm m y₁ y₂ = 0)
    (hxx₁ : c1SectionTwoForm m x₁ y₁ = 1) (hxx₂ : c1SectionTwoForm m x₂ y₂ = 1)
    (hxy : c1SectionTwoForm m x₁ y₂ = 0) (hyx : c1SectionTwoForm m x₂ y₁ = 0)
    (a b c d a' b' c' d' : ℝ) :
    c1SectionTwoForm m (c1HopfCoordinates x₁ x₂ y₁ y₂ a b c d)
      (c1HopfCoordinates x₁ x₂ y₁ y₂ a' b' c' d') =
      a*c' + b*d' - c*a' - d*b' := by
  have h₁ : c1SectionTwoForm m y₁ x₁ = -1 := by rw [ce_skew,hxx₁]
  have h₂ : c1SectionTwoForm m y₂ x₂ = -1 := by rw [ce_skew,hxx₂]
  have h₃ : c1SectionTwoForm m x₂ x₁ = 0 := by rw [ce_skew,hxx,neg_zero]
  have h₄ : c1SectionTwoForm m y₂ y₁ = 0 := by rw [ce_skew,hyy,neg_zero]
  have h₅ : c1SectionTwoForm m y₂ x₁ = 0 := by rw [ce_skew,hxy,neg_zero]
  have h₆ : c1SectionTwoForm m y₁ x₂ = 0 := by rw [ce_skew,hyx,neg_zero]
  simp only [c1HopfCoordinates,ce_add_left,ce_add_right,form_smul_both,ce_self,
    hxx,hyy,hxx₁,hxx₂,hxy,hyx,h₁,h₂,h₃,h₄,h₅,h₆]
  ring

theorem c1_hopf_coordinates_dynamics {A : C1RealMatrix} {ω : ℝ} {x₁ x₂ y₁ y₂ : C1Phase}
    (h₁ : A *ᵥ x₁ = ω • x₂) (h₂ : A *ᵥ x₂ = (-ω) • x₁)
    (h₃ : A *ᵥ y₁ = x₁ + ω • y₂) (h₄ : A *ᵥ y₂ = x₂ + (-ω) • y₁)
    (a b c d : ℝ) :
    A *ᵥ c1HopfCoordinates x₁ x₂ y₁ y₂ a b c d =
      c1HopfCoordinates x₁ x₂ y₁ y₂ (c-ω*b) (d+ω*a) (-ω*d) (ω*c) := by
  simp only [c1HopfCoordinates,mulVec_add,mulVec_smul,h₁,h₂,h₃,h₄,smul_add,smul_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Quadratic physical Hamiltonian expressed in the positive Jordan frame
used for the 1:-1 resonance. -/
theorem c1_hopf_quadratic_in_normalized_coordinates {k l : ℝ}
    (hz : CollisionFree (kite k l)) (hm : kiteCirculation k l+3 ≠ 0)
    (hm₀ : kiteCirculation k l ≠ 0) {ω : ℝ} {x₁ x₂ y₁ y₂ : C1Phase}
    (hxx : c1SectionTwoForm (kiteCirculation k l) x₁ x₂ = 0)
    (hyy : c1SectionTwoForm (kiteCirculation k l) y₁ y₂ = 0)
    (hxx₁ : c1SectionTwoForm (kiteCirculation k l) x₁ y₁ = 1)
    (hxx₂ : c1SectionTwoForm (kiteCirculation k l) x₂ y₂ = 1)
    (hxy : c1SectionTwoForm (kiteCirculation k l) x₁ y₂ = 0)
    (hyx : c1SectionTwoForm (kiteCirculation k l) x₂ y₁ = 0)
    (h₁ : c1PhysicalMatrix k l *ᵥ x₁ = ω • x₂)
    (h₂ : c1PhysicalMatrix k l *ᵥ x₂ = (-ω) • x₁)
    (h₃ : c1PhysicalMatrix k l *ᵥ y₁ = x₁ + ω • y₂)
    (h₄ : c1PhysicalMatrix k l *ᵥ y₂ = x₂ + (-ω) • y₁)
    (a b c d : ℝ) :
    eval (c1HopfCoordinates x₁ x₂ y₁ y₂ a b c d)
      (c1EnergyHomogeneous (kiteCirculation k l) k l 2) =
      (c^2+d^2)/2 + ω*(a*d-b*c) := by
  let z := c1HopfCoordinates x₁ x₂ y₁ y₂ a b c d
  have h : c1SectionTwoForm (kiteCirculation k l) (c1PhysicalMatrix k l *ᵥ z) z =
      2*eval z (c1EnergyHomogeneous (kiteCirculation k l) k l 2) := by
    rw [c1_physical_matrix_mulVec hz,c1_section_jacobian_poisson_hessian hm hm₀ hz,
      ContinuousLinearMap.comp_apply,c1_poisson_linear_apply,c1_poisson_contract hm hm₀,
      c1_hessian_quadratic_energy hz]
  change eval z _ = _
  rw [show c1PhysicalMatrix k l *ᵥ z = _ from c1_hopf_coordinates_dynamics h₁ h₂ h₃ h₄ a b c d] at h
  rw [show z = c1HopfCoordinates x₁ x₂ y₁ y₂ a b c d from rfl,
    c1_hopf_coordinates_symplectic _ _ _ _ _ hxx hyy hxx₁ hxx₂ hxy hyx] at h
  linarith only [h]


/-- A unit circle in the normalized zero-momentum plane is a rescaling
of the physical ellipse; a true quartic gains the fourth power of that scale. -/
theorem c1_hopf_normalized_avg_rescale {s a : ℝ} (hs : 0 < s)
    (v w : C1Phase) {Q : C1Poly} (hQ : Q.IsHomogeneous 4) :
    let x₁ := a⁻¹ • v
    let x₂ := (a*Real.sqrt s)⁻¹ • w
    (∫ t in 0..2*Real.pi, eval (c1HopfCoordinates x₁ x₂ 0 0 (Real.cos t) (Real.sin t) 0 0) Q) /
        (2*Real.pi) =
      (a⁻¹)^4 * ((∫ t in 0..2*Real.pi, eval (c1HopfEllipse s v w t) Q)/(2*Real.pi)) := by
  dsimp only
  have hx (t : ℝ) :
      c1HopfCoordinates (a⁻¹ • v) ((a*Real.sqrt s)⁻¹ • w) 0 0 (Real.cos t) (Real.sin t) 0 0 =
        a⁻¹ • c1HopfEllipse s v w t := by
    simp only [c1HopfCoordinates,c1HopfEllipse,zero_smul,add_zero,smul_smul,smul_add]
    congr 1
    · congr 1
      ring
    · congr 1
      rw [_root_.mul_inv_rev,div_eq_mul_inv]
      ring
  simp_rw [hx,hQ.eval_smul]
  rw [intervalIntegral.integral_const_mul]
  ring


/-- Four samples identify the radial coefficient of any binary restriction.
No information about other components of the quartic is required. -/
theorem c1_hopf_binary_angular_mean {Q : C1Poly} (hQ : Q.IsHomogeneous 4)
    (v w : C1Phase) (a b c d e : ℝ)
    (hP : ∀ x y : ℝ, eval (x • v + y • w) Q =
        a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4) :
    (∫ t in 0..2*Real.pi, eval (c1HopfEllipse 1 v w t) Q)/(2*Real.pi) =
      (3*a+c+3*e)/8 := by
  rw [c1_hopf_quartic_average_four_samples hQ (by norm_num : (0:ℝ)<1),c1HopfSampleNumerator]
  have h₁ := hP 1 0
  have h₂ := hP 0 1
  have h₃ := hP 1 1
  have h₄ := hP 1 (-1)
  simp only [one_smul,zero_smul,add_zero,zero_add,neg_one_smul,←sub_eq_add_neg] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  ring


noncomputable def c1HopfCoordinateMap (x₁ x₂ y₁ y₂ : C1Phase) : C1Phase →ₗ[ℝ] C1Phase where
  toFun u := c1HopfCoordinates x₁ x₂ y₁ y₂ (u 0) (u 1) (u 2) (u 3)
  map_add' u v := by
    ext i
    simp only [c1HopfCoordinates,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a u := by
    ext i
    simp only [c1HopfCoordinates,Pi.add_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

/-- The Darboux frame spans the entire physical four-dimensional section. -/
theorem c1_hopf_coordinate_map_bijective (m : ℝ) (x₁ x₂ y₁ y₂ : C1Phase)
    (hxx : c1SectionTwoForm m x₁ x₂ = 0) (hyy : c1SectionTwoForm m y₁ y₂ = 0)
    (hxx₁ : c1SectionTwoForm m x₁ y₁ = 1) (hxx₂ : c1SectionTwoForm m x₂ y₂ = 1)
    (hxy : c1SectionTwoForm m x₁ y₂ = 0) (hyx : c1SectionTwoForm m x₂ y₁ = 0) :
    Function.Bijective (c1HopfCoordinateMap x₁ x₂ y₁ y₂) := by
  let L := c1HopfCoordinateMap x₁ x₂ y₁ y₂
  have hs (u v : C1Phase) : c1SectionTwoForm m (L u) (L v) =
      u 0*v 2+u 1*v 3-u 2*v 0-u 3*v 1 :=
    c1_hopf_coordinates_symplectic m x₁ x₂ y₁ y₂ hxx hyy hxx₁ hxx₂ hxy hyx
      (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3)
  have hi : Function.Injective L := by
    intro u v h
    have hh (w : C1Phase) : u 0*w 2+u 1*w 3-u 2*w 0-u 3*w 1 =
        v 0*w 2+v 1*w 3-v 2*w 0-v 3*w 1 := by rw [←hs,←hs,h]
    funext i
    fin_cases i
    · simpa using hh ![0,0,1,0]
    · simpa using hh ![0,0,0,1]
    · simpa using hh ![1,0,0,0]
    · simpa using hh ![0,1,0,0]
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩


theorem c1_hopf_positive_normalized_mean {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    (v w : C1Phase) {Q : C1Poly} (hQ : Q.IsHomogeneous 4)
    (h : 0 < (∫ t in 0..2*Real.pi, eval (c1HopfEllipse s v w t) Q)/(2*Real.pi)) :
    let x₁ := (Real.sqrt α)⁻¹ • v
    let x₂ := ((Real.sqrt α)*Real.sqrt s)⁻¹ • w
    0 < (∫ t in 0..2*Real.pi, eval
      (c1HopfCoordinates x₁ x₂ 0 0 (Real.cos t) (Real.sin t) 0 0) Q)/(2*Real.pi) := by
  dsimp only
  rw [c1_hopf_normalized_avg_rescale hs v w hQ]
  exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hα)) _) h

end KiteDynamics
