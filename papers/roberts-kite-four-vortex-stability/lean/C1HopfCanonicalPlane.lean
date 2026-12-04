module

public import C1HopfFourSamples

@[expose] public section

namespace KiteDynamics
open Matrix MvPolynomial Finset MeasureTheory intervalIntegral
open scoped Real Topology BigOperators

private theorem skew_two_form (m : ℝ) (x y : C1Phase) :
    c1SectionTwoForm m x y = -c1SectionTwoForm m y x := by
  simp only [c1SectionTwoForm]
  ring

private theorem bilinear_left (m a : ℝ) (x y z : C1Phase) :
    c1SectionTwoForm m (x + a • y) z = c1SectionTwoForm m x z + a * c1SectionTwoForm m y z := by
  simp only [c1SectionTwoForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem bilinear_right (m a : ℝ) (x y z : C1Phase) :
    c1SectionTwoForm m x (y + a • z) = c1SectionTwoForm m x y + a * c1SectionTwoForm m x z := by
  rw [skew_two_form m x, bilinear_left]
  rw [skew_two_form m y x, skew_two_form m z x]
  ring

/-- The same skewness property for the real Jordan splitting, derived
directly from its odd polynomial in the physical Jacobian. -/
theorem c1_hopf_both_parts_skew {m s : ℝ} {A : C1RealMatrix}
    (hA : ∀ u v : C1Phase, c1SectionTwoForm m (A *ᵥ u) v =
      -c1SectionTwoForm m u (A *ᵥ v)) :
    let N := c1HopfNilpotent A s
    let J := A - N
    (∀ u v : C1Phase, c1SectionTwoForm m (N *ᵥ u) v = -c1SectionTwoForm m u (N *ᵥ v)) ∧
    (∀ u v : C1Phase, c1SectionTwoForm m (J *ᵥ u) v = -c1SectionTwoForm m u (J *ᵥ v)) := by
  dsimp only
  have hsmulLeft (a : ℝ) (u v : C1Phase) :
      c1SectionTwoForm m (a • u) v = a*c1SectionTwoForm m u v := by
    simp [c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]
    ring
  have hsmulRight (a : ℝ) (u v : C1Phase) :
      c1SectionTwoForm m u (a • v) = a*c1SectionTwoForm m u v := by
    simp [c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]
    ring
  have hN (u v : C1Phase) : c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ u) v =
      -c1SectionTwoForm m u (c1HopfNilpotent A s *ᵥ v) := by
    simp only [c1HopfNilpotent,c1HopfSquareShift,smul_mulVec,←mulVec_mulVec,add_mulVec,one_mulVec,
      mulVec_add,mulVec_smul,hsmulLeft,hsmulRight,bilinear_left,bilinear_right]
    simp_rw [hA]
    ring
  refine ⟨hN,?_⟩
  intro u v
  have hleft (x y z : C1Phase) : c1SectionTwoForm m (x-y) z =
      c1SectionTwoForm m x z - c1SectionTwoForm m y z := by
    simpa [sub_eq_add_neg] using bilinear_left m (-1) x y z
  have hright (x y z : C1Phase) : c1SectionTwoForm m x (y-z) =
      c1SectionTwoForm m x y - c1SectionTwoForm m x z := by
    simpa [sub_eq_add_neg] using bilinear_right m (-1) x y z
  simp only [sub_mulVec,hleft,hright,hA,hN]
  ring

theorem c1_hopf_adjusted_partner {m s : ℝ} {A : C1RealMatrix}
    (hs : 0 < s) (hA : ∀ u v : C1Phase, c1SectionTwoForm m (A *ᵥ u) v =
      -c1SectionTwoForm m u (A *ᵥ v)) (hc : A.charpoly = (Polynomial.X^2+Polynomial.C s)^2)
    (e : C1Phase) (hα : 0 < c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ e) e) :
    let N := c1HopfNilpotent A s
    let J := A-N
    let v := N *ᵥ e
    ∃ f : C1Phase, N *ᵥ f = v ∧
      c1SectionTwoForm m v f = c1SectionTwoForm m v e ∧
      c1SectionTwoForm m f (J *ᵥ f) = 0 := by
  dsimp only
  let B := c1SectionTwoForm m
  let N := c1HopfNilpotent A s
  let J := A - N
  let v := N *ᵥ e
  let α := B v e
  let c := -B e (J *ᵥ e) / (2*s*α)
  have hhα : 0 < α := hα
  obtain ⟨hn,hcomm,hj,_⟩ := c1_hopf_jordan_split hs.ne' hc
  change N*N = 0 at hn
  change A*N = N*A at hcomm
  change J*J = (-s) • 1 at hj
  obtain ⟨_,hJ⟩ := c1_hopf_both_parts_skew (s := s) hA
  change ∀ u v, B (J *ᵥ u) v = -B u (J *ᵥ v) at hJ
  have hJcomm : N*J = J*N := by
    simp only [J,mul_sub,sub_mul,←hcomm]
  have hz : N *ᵥ v = 0 := by simp [v,mulVec_mulVec,hn]
  have hvj : J *ᵥ v = N *ᵥ (J *ᵥ e) := by
    simp only [v,mulVec_mulVec,hJcomm]
  have hzero : N *ᵥ (J *ᵥ v) = 0 := by
    rw [mulVec_mulVec,hJcomm,←mulVec_mulVec,hz,mulVec_zero]
  have hvv : B v (J *ᵥ v) = 0 := by
    rw [hvj]
    exact c1_hopf_nilpotent_image_isotropic hs.ne' hc hA _ _
  have hJ2 : J *ᵥ (J *ᵥ v) = (-s) • v := by
    rw [mulVec_mulVec,hj,smul_mulVec,one_mulVec]
  have hpair : B (J *ᵥ v) (J *ᵥ e) = s * α := by
    have hJ2e : J *ᵥ (J *ᵥ e) = (-s) • e := by rw [mulVec_mulVec,hj,smul_mulVec,one_mulVec]
    rw [hJ v (J *ᵥ e),hJ2e]
    simp [B,α,c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨e+c • (J *ᵥ v),?_,?_,?_⟩
  · rw [mulVec_add,mulVec_smul,hzero,smul_zero,add_zero]
  · rw [bilinear_right]
    change B v e + c * B v (J *ᵥ v) = B v e
    rw [hvv,mul_zero,add_zero]
  · rw [mulVec_add,mulVec_smul,hJ2,bilinear_left,bilinear_right,bilinear_right]
    have hve : B e ((-s) • v) = s * α := by
      have ha : B e v = -α := skew_two_form m e v
      have hf : B e ((-s) • v) = -s * B e v := by
        simp [B,c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]
        ring
      rw [hf,ha]
      ring
    have hvj' : B (J *ᵥ v) ((-s) • v) = 0 := by
      have ha : B (J *ᵥ v) v = 0 := (skew_two_form m _ _).trans (neg_eq_zero.mpr hvv)
      have hf : B (J *ᵥ v) ((-s) • v) = -s * B (J *ᵥ v) v := by
        simp [B,c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]
        ring
      rw [hf,ha,mul_zero]
    change B e (J *ᵥ e) + c * B e ((-s) • v) +
      c * (B (J *ᵥ v) (J *ᵥ e) + c * B (J *ᵥ v) ((-s) • v)) = 0
    rw [hve,hpair,hvj']
    dsimp only [c]
    field_simp
    ring

/-- The unscaled real Jordan frame has positive diagonal symplectic
pairings and no cross pairings. Rescaling its two chains by the positive
square roots gives the standard positive kinetic term. -/
theorem c1_hopf_positive_jordan_frame {m s : ℝ} {A : C1RealMatrix}
    (hs : 0 < s) (hA : ∀ u v : C1Phase, c1SectionTwoForm m (A *ᵥ u) v =
      -c1SectionTwoForm m u (A *ᵥ v))
    (hc : A.charpoly = (Polynomial.X^2+Polynomial.C s)^2)
    (e : C1Phase) (hα : 0 < c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ e) e) :
    let N := c1HopfNilpotent A s
    let J := A-N
    let v := N *ᵥ e
    let α := c1SectionTwoForm m v e
    ∃ f : C1Phase,
      N *ᵥ f = v ∧
      N *ᵥ (J *ᵥ f) = J *ᵥ v ∧
      c1SectionTwoForm m v (J *ᵥ v) = 0 ∧
      c1SectionTwoForm m f (J *ᵥ f) = 0 ∧
      c1SectionTwoForm m v f = α ∧
      c1SectionTwoForm m (J *ᵥ v) (J *ᵥ f) = s*α ∧
      c1SectionTwoForm m v (J *ᵥ f) = 0 ∧
      c1SectionTwoForm m (J *ᵥ v) f = 0 := by
  dsimp only
  let B := c1SectionTwoForm m
  let N := c1HopfNilpotent A s
  let J := A - N
  let v := N *ᵥ e
  let α := B v e
  obtain ⟨f,hf,hvf,hff⟩ := c1_hopf_adjusted_partner hs hA hc e hα
  obtain ⟨_,hcomm,hjsq,_⟩ := c1_hopf_jordan_split hs.ne' hc
  obtain ⟨hN,hJ⟩ := c1_hopf_both_parts_skew (s := s) hA
  change N *ᵥ f = v at hf
  change B v f = α at hvf
  change B f (J *ᵥ f) = 0 at hff
  change A*N = N*A at hcomm
  change J*J = (-s) • 1 at hjsq
  change ∀ u v, B (N *ᵥ u) v = -B u (N *ᵥ v) at hN
  change ∀ u v, B (J *ᵥ u) v = -B u (J *ᵥ v) at hJ
  have hsk (u w : C1Phase) : B u w = -B w u := skew_two_form m u w
  have hNJ : N*J = J*N := by simp only [J,mul_sub,sub_mul,←hcomm]
  have hNJf : N *ᵥ (J *ᵥ f) = J *ᵥ v := by rw [mulVec_mulVec,hNJ,←mulVec_mulVec,hf]
  have hNj : J *ᵥ v = N *ᵥ (J *ᵥ e) := by simp only [v,mulVec_mulVec,hNJ]
  have hvv : B v (J *ᵥ v) = 0 := by
    rw [hNj]
    exact c1_hopf_nilpotent_image_isotropic hs.ne' hc hA _ _
  have hJ2f : J *ᵥ (J *ᵥ f) = (-s) • f := by rw [mulVec_mulVec,hjsq,smul_mulVec,one_mulVec]
  have hsym : B (J *ᵥ v) (J *ᵥ f) = s * α := by
    rw [hJ,hJ2f,←hvf]
    simp [B,c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]
    ring
  have hz : B v (J *ᵥ f) = 0 := by
    have hr : B v (J *ᵥ f) = - B v (J *ᵥ f) := by
      calc
        B v (J *ᵥ f) = B (N *ᵥ f) (J *ᵥ f) := by rw [hf]
        _ = -B f (J *ᵥ v) := by rw [hN,hNJf]
        _ = B (J *ᵥ v) f := by rw [hsk f,neg_neg]
        _ = -B v (J *ᵥ f) := hJ _ _
    linarith
  have hz' : B (J *ᵥ v) f = 0 := by rw [hJ,hz,neg_zero]
  exact ⟨f,hf,hNJf,hvv,hff,hvf,hsym,hz,hz'⟩

/-- In angle time the Hopf ellipse has velocity (Aγ/\sqrt{s}). -/
theorem c1_hopf_angle_ellipse_derivative {A : C1RealMatrix} {s : ℝ} (hs : 0 < s)
    (hc : A.charpoly = (Polynomial.X^2+Polynomial.C s)^2) (e : C1Phase) (t : ℝ) :
    let v := c1HopfNilpotent A s *ᵥ e
    let w := A *ᵥ v
    let γ := c1HopfEllipse s v w
    HasDerivAt γ ((Real.sqrt s)⁻¹ • (A *ᵥ γ t)) t := by
  dsimp only
  let ω := Real.sqrt s
  let v := c1HopfNilpotent A s *ᵥ e
  let w := A *ᵥ v
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hω₂ : ω^2 = s := Real.sq_sqrt hs.le
  have ha : A *ᵥ w = (-s) • v := (c1_hopf_nilpotent_plane_dynamics hs.ne' hc e).2.2
  have hd := ((Real.hasDerivAt_cos t).smul_const v).add
    (((Real.hasDerivAt_sin t).div_const ω).smul_const w)
  convert hd using 1
  · rfl
  change ω⁻¹ • (A *ᵥ (Real.cos t • v + (Real.sin t/ω) • w)) = _
  rw [mulVec_add,mulVec_smul,mulVec_smul,ha,smul_add,smul_smul,smul_smul,smul_smul]
  have h₁ : ω⁻¹ * (Real.sin t / ω) * -s = -Real.sin t := by rw [←hω₂]; field_simp
  have h₂ : ω⁻¹ * Real.cos t = Real.cos t / ω := by ring
  rw [h₁,h₂,add_comm]

/-- Any homological correction integrates to zero over the physical closed
ellipse. In particular, a quartic canonical change along the quadratic
flow cannot change the averaged sign on the Hopf plane. -/
theorem c1_hopf_homological_integral_zero {A : C1RealMatrix} {s : ℝ} (hs : 0 < s)
    (hc : A.charpoly = (Polynomial.X^2+Polynomial.C s)^2) (e : C1Phase) (P : C1Poly) :
    let v := c1HopfNilpotent A s *ᵥ e
    let w := A *ᵥ v
    let γ := c1HopfEllipse s v w
    (∫ t in 0..2*π, eval (γ t) (c1Homological A P)) = 0 := by
  dsimp only
  let v := c1HopfNilpotent A s *ᵥ e
  let w := A *ᵥ v
  let γ := c1HopfEllipse s v w
  let ω := Real.sqrt s
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hγ (t : ℝ) : HasDerivAt γ (ω⁻¹ • (A *ᵥ γ t)) t :=
    c1_hopf_angle_ellipse_derivative hs hc e t
  have heval (x : C1Phase) :
      c1DotLinear (fun i => eval x (pderiv i P)) (A *ᵥ x) =
        eval x (c1Homological A P) := by
    simp [c1DotLinear,c1Coord,c1Homological,c1LinearRow,mulVec,dotProduct,smul_eq_mul,mul_comm]
  have hd (t : ℝ) : HasDerivAt (fun u => eval (γ u) P)
      (ω⁻¹ * eval (γ t) (c1Homological A P)) t := by
    rw [←heval,←smul_eq_mul,←map_smul]
    exact (c1_eval_hasFDerivAt P (γ t)).comp_hasDerivAt t (hγ t)
  have hcont (Q : C1Poly) : Continuous (fun t => eval (γ t) Q) :=
    (show Continuous (fun x : C1Phase => eval x Q) from
      Differentiable.continuous (fun x => (c1_eval_hasFDerivAt Q x).differentiableAt)).comp
        (Differentiable.continuous (fun t => (hγ t).differentiableAt))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*π) (fun t _ => hd t)
    (((continuous_const (y := ω⁻¹)).mul (hcont (c1Homological A P))).intervalIntegrable _ _)
  have heq : γ (2*π) = γ 0 := by simp [γ,c1HopfEllipse,Real.cos_two_pi,Real.sin_two_pi]
  rw [heq,sub_self,intervalIntegral.integral_const_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hω)

theorem c1_hopf_homological_average_invariant {A : C1RealMatrix} {s : ℝ}
    (hs : 0 < s) (hc : A.charpoly = (Polynomial.X^2+Polynomial.C s)^2)
    (e : C1Phase) (Q P : C1Poly) :
    let v := c1HopfNilpotent A s *ᵥ e
    let w := A *ᵥ v
    let γ := c1HopfEllipse s v w
    (∫ t in 0..2*π, eval (γ t) (Q + c1Homological A P)) / (2*π) =
      (∫ t in 0..2*π, eval (γ t) Q) / (2*π) := by
  dsimp only
  let v := c1HopfNilpotent A s *ᵥ e
  let w := A *ᵥ v
  let γ := c1HopfEllipse s v w
  have hcont (F : C1Poly) : Continuous (fun t => eval (γ t) F) :=
    (show Continuous (fun x : C1Phase => eval x F) from
      Differentiable.continuous (fun x => (c1_eval_hasFDerivAt F x).differentiableAt)).comp
        (Differentiable.continuous (fun t => (c1_hopf_angle_ellipse_derivative hs hc e t).differentiableAt))
  change (∫ t in 0..2*π, eval (γ t) (Q + c1Homological A P)) / (2*π) = _
  simp only [map_add]
  rw [intervalIntegral.integral_add ((hcont Q).intervalIntegrable _ _)
    ((hcont (c1Homological A P)).intervalIntegrable _ _),
    c1_hopf_homological_integral_zero hs hc e P,add_zero]

end KiteDynamics
