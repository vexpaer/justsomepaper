module

public import C1HopfCanonicalPlane
public import C1HopfQuarticResonance

@[expose] public section

namespace KiteDynamics
open MvPolynomial Finset Matrix MeasureTheory intervalIntegral
open scoped Real

noncomputable section

def c1HopfNormalizedMatrix (ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0,-ω,1,0],![ω,0,0,1],![0,0,0,-ω],![0,0,ω,0]]

theorem c1_hopf_normalized_matrix_mulVec (ω : ℝ) (u : Fin 4 → ℝ) :
    c1HopfNormalizedMatrix ω *ᵥ u =
      ![u 2-ω*u 1,u 3+ω*u 0,-ω*u 3,ω*u 2] := by
  funext i
  fin_cases i <;> simp [c1HopfNormalizedMatrix,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

private theorem homological_leibniz (A : Fin 4 → Fin 4 → ℝ) (P Q : C1Poly) :
    c1Homological A (P*Q) = P*c1Homological A Q + Q*c1Homological A P := by
  simp only [c1Homological,pderiv_mul,add_mul,sum_add_distrib,mul_sum]
  rw [add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem c1_hopf_normalized_lie_derivative (ω : ℝ) (P : C1Poly) :
    c1Homological (c1HopfNormalizedMatrix ω) P =
      ω • c1HopfRotationD ℝ P + c1HopfKineticD ℝ P := by
  let A : Fin 4 → Fin 4 → ℝ := c1HopfNormalizedMatrix ω
  let L : Derivation ℝ C1Poly C1Poly := ω • c1HopfRotationD ℝ + c1HopfKineticD ℝ
  change c1Homological A P = L P
  have hx (i : Fin 4) : c1Homological A (X i) = L (X i) := by
    fin_cases i <;>
      simp [A,L,c1HopfNormalizedMatrix,c1Homological,c1LinearRow,c1HopfRotationD,c1HopfKineticD,
        Fin.sum_univ_four,Algebra.smul_def,algebraMap_eq,pderiv_X] <;> ring
  induction P using MvPolynomial.induction_on with
  | C a => simp [c1Homological]
  | add a b ha hb => rw [c1_homological_add,map_add,ha,hb]
  | mul_X a i ha => rw [homological_leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,ha]

/-- In the actual matrix convention used by the vortex equations, the
normalized quadratic field admits a real quartic homological split. -/
theorem c1_hopf_normalized_homological_split (ω : ℝ) (hω : ω ≠ 0)
    {Q : C1Poly} (hQ : Q.IsHomogeneous 4) :
    ∃ G R : C1Poly, G.IsHomogeneous 4 ∧ R.IsHomogeneous 4 ∧
      c1Homological (c1HopfNormalizedMatrix ω) G = Q-R ∧ c1HopfRotationD ℝ R = 0 := by
  let Q' : C1RealQuartic := ⟨Q,hQ⟩
  obtain ⟨G,hG,hR⟩ := c1_hopf_quartic_resonant_decomposition ω hω Q'
  let R := c1HopfRotationMean c1HopfQuarticRotation Q'
  refine ⟨G,R,G.property,R.property,?_,?_⟩
  · rw [c1_hopf_normalized_lie_derivative]
    exact congrArg (fun A : C1RealQuartic => (A : C1Poly)) hG
  · exact congrArg (fun A : C1RealQuartic => (A : C1Poly)) hR

def c1HopfUnitCircle (t : ℝ) : C1Phase := ![Real.cos t,Real.sin t,0,0]

theorem c1_hopf_unit_circle_derivative (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt c1HopfUnitCircle
      (ω⁻¹ • (c1HopfNormalizedMatrix ω *ᵥ c1HopfUnitCircle t)) t := by
  have hd : HasDerivAt c1HopfUnitCircle ![-Real.sin t,Real.cos t,0,0] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
    · exact hasDerivAt_const t (0:ℝ)
    · exact hasDerivAt_const t (0:ℝ)
  convert hd using 1
  rw [c1_hopf_normalized_matrix_mulVec]
  funext i
  fin_cases i <;> simp [c1HopfUnitCircle, Pi.smul_apply, smul_eq_mul, ←mul_assoc, hω]

private theorem hopf_circle_eval_continuous (P : C1Poly) :
    Continuous (fun t => eval (c1HopfUnitCircle t) P) :=
  (show Continuous (fun x : C1Phase => eval x P) from
    Differentiable.continuous fun x => (c1_eval_hasFDerivAt P x).differentiableAt).comp
      (Differentiable.continuous fun t =>
        (c1_hopf_unit_circle_derivative 1 one_ne_zero t).differentiableAt)

theorem c1_hopf_normalized_homological_period_zero (ω : ℝ) (hω : ω ≠ 0) (P : C1Poly) :
    (∫ t in 0..2*π, eval (c1HopfUnitCircle t)
      (c1Homological (c1HopfNormalizedMatrix ω) P)) = 0 := by
  let A : Fin 4 → Fin 4 → ℝ := c1HopfNormalizedMatrix ω
  have heval (x : C1Phase) :
      c1DotLinear (fun i => eval x (pderiv i P)) ((A : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x) =
        eval x (c1Homological A P) := by
    simp [c1DotLinear,c1Coord,c1Homological,c1LinearRow,mulVec,dotProduct,smul_eq_mul,mul_comm]
  have hd (t : ℝ) : HasDerivAt (fun u => eval (c1HopfUnitCircle u) P)
      (ω⁻¹ * eval (c1HopfUnitCircle t) (c1Homological A P)) t := by
    rw [←heval,←smul_eq_mul,←map_smul]
    exact (c1_eval_hasFDerivAt P _).comp_hasDerivAt t
      (c1_hopf_unit_circle_derivative ω hω t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*π) (fun t _ => hd t)
    (((continuous_const (y := ω⁻¹)).mul
      (hopf_circle_eval_continuous (c1Homological A P))).intervalIntegrable _ _)
  have heq : c1HopfUnitCircle (2*π) = c1HopfUnitCircle 0 := by
    simp [c1HopfUnitCircle,Real.cos_two_pi,Real.sin_two_pi]
  rw [heq,sub_self,intervalIntegral.integral_const_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hω)

/-- The surviving resonant quartic retains the same physical-plane mean
as the input quartic, so eliminating nonresonant terms cannot change its sign. -/
theorem c1_hopf_normalized_homological_split_preserves_mean (ω : ℝ) (hω : ω ≠ 0)
    {Q : C1Poly} (hQ : Q.IsHomogeneous 4) :
    ∃ G R : C1Poly, G.IsHomogeneous 4 ∧ R.IsHomogeneous 4 ∧
      c1Homological (c1HopfNormalizedMatrix ω) G = Q-R ∧ c1HopfRotationD ℝ R = 0 ∧
      (∫ t in 0..2*π, eval (c1HopfUnitCircle t) R) =
        (∫ t in 0..2*π, eval (c1HopfUnitCircle t) Q) := by
  obtain ⟨G,R,hG,hR,hGR,hr⟩ := c1_hopf_normalized_homological_split ω hω hQ
  refine ⟨G,R,hG,hR,hGR,hr,?_⟩
  have hz := c1_hopf_normalized_homological_period_zero ω hω G
  simp only [hGR,map_sub] at hz
  rw [intervalIntegral.integral_sub ((hopf_circle_eval_continuous Q).intervalIntegrable _ _)
    ((hopf_circle_eval_continuous R).intervalIntegrable _ _)] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Express a physical polynomial in the linear Darboux coordinates without
changing its degree. -/
def c1HopfLinearPullback (L : C1Phase →ₗ[ℝ] C1Phase) (P : C1Poly) : C1Poly :=
  aeval (c1LinearRow (fun i j => L (c1Basis j) i)) P

theorem c1_hopf_linear_pullback_eval (L : C1Phase →ₗ[ℝ] C1Phase)
    (P : C1Poly) (x : C1Phase) :
    eval x (c1HopfLinearPullback L P) = eval (L x) P := by
  have hx : x = ∑ j : Fin 4, x j • c1Basis j := by
    funext i
    simp [c1Basis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hi (i : Fin 4) :
      eval x (c1LinearRow (fun i j => L (c1Basis j) i) i) = L x i := by
    rw [c1_linear_row_eval]
    conv_rhs => rw [hx]
    simp [map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  induction P using MvPolynomial.induction_on with
  | C a => simp [c1HopfLinearPullback]
  | add a b ha hb => simpa only [c1HopfLinearPullback,map_add,ha,hb] using congrArg₂ (· + ·) ha hb
  | mul_X a i ha =>
    change eval x (aeval _ (a * X i)) = eval (L x) (a * X i)
    simp only [map_mul,aeval_X,eval_X,hi]
    exact congrArg (fun z => z * L x i) ha

theorem c1_hopf_linear_pullback_homogeneous (L : C1Phase →ₗ[ℝ] C1Phase)
    {P : C1Poly} {d : ℕ} (hP : P.IsHomogeneous d) :
    (c1HopfLinearPullback L P).IsHomogeneous d := by
  have hi (i : Fin 4) : (c1LinearRow (fun i j => L (c1Basis j) i) i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)
  simpa [c1HopfLinearPullback] using hP.aeval _ hi

theorem c1_hopf_positive_resonant_pullback (ω : ℝ) (hω : ω ≠ 0)
    (L : C1Phase →ₗ[ℝ] C1Phase) {Q : C1Poly} (hQ : Q.IsHomogeneous 4)
    (hpos : 0 < (∫ t in 0..2*π, eval (L (c1HopfUnitCircle t)) Q)/(2*π)) :
    ∃ G R : C1Poly, G.IsHomogeneous 4 ∧ R.IsHomogeneous 4 ∧
      c1Homological (c1HopfNormalizedMatrix ω) G = c1HopfLinearPullback L Q-R ∧
      c1HopfRotationD ℝ R = 0 ∧
      0 < (∫ t in 0..2*π, eval (c1HopfUnitCircle t) R)/(2*π) := by
  obtain ⟨G,R,hG,hR,hGR,hr,hm⟩ := c1_hopf_normalized_homological_split_preserves_mean ω hω
    (c1_hopf_linear_pullback_homogeneous L hQ)
  refine ⟨G,R,hG,hR,hGR,hr,?_⟩
  rw [hm]
  simpa only [c1_hopf_linear_pullback_eval] using hpos

/-- A resonant quartic is constant on the zero-momentum unit circle. -/
theorem c1_hopf_resonant_circle_constant {R : C1Poly} (hR : c1HopfRotationD ℝ R = 0)
    (t : ℝ) : eval (c1HopfUnitCircle t) R = eval (c1HopfUnitCircle 0) R := by
  let f := fun t : ℝ => eval (c1HopfUnitCircle t) R
  have hK : ∀ t : ℝ, eval (c1HopfUnitCircle t) (c1HopfKineticD ℝ R) = 0 := by
    intro t
    rw [←show c1Homological (c1HopfNormalizedMatrix 0) R = c1HopfKineticD ℝ R by
      rw [c1_hopf_normalized_lie_derivative,zero_smul,zero_add]]
    have hz : c1HopfNormalizedMatrix 0 *ᵥ c1HopfUnitCircle t = 0 := by
      rw [c1_hopf_normalized_matrix_mulVec]
      funext i
      fin_cases i <;> simp [c1HopfUnitCircle]
    have heval (x : C1Phase) :
        c1DotLinear (fun i => eval x (pderiv i R)) (c1HopfNormalizedMatrix 0 *ᵥ x) =
          eval x (c1Homological (c1HopfNormalizedMatrix 0) R) := by
      simp [c1DotLinear,c1Coord,c1Homological,c1LinearRow,mulVec,dotProduct,smul_eq_mul,mul_comm]
    rw [←heval,hz,map_zero]
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hh := (c1_eval_hasFDerivAt R (c1HopfUnitCircle t)).comp_hasDerivAt t
      (c1_hopf_unit_circle_derivative 1 one_ne_zero t)
    have heval (x : C1Phase) :
        c1DotLinear (fun i => eval x (pderiv i R)) (c1HopfNormalizedMatrix 1 *ᵥ x) =
          eval x (c1Homological (c1HopfNormalizedMatrix 1) R) := by
      simp [c1DotLinear,c1Coord,c1Homological,c1LinearRow,mulVec,dotProduct,smul_eq_mul,mul_comm]
    rw [inv_one,one_smul,heval,c1_hopf_normalized_lie_derivative,hR,smul_zero,zero_add,hK] at hh
    exact hh
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0

/-- The surviving mean is exactly the value at (1,0,0,0) in the normalized
coordinates, rather than a numerical proxy for the resonant coefficient. -/
theorem c1_hopf_resonant_mean_eq_value {R : C1Poly} (hR : c1HopfRotationD ℝ R = 0) :
    (∫ t in 0..2*π, eval (c1HopfUnitCircle t) R)/(2*π) =
      eval (![1,0,0,0] : C1Phase) R := by
  have h (t : ℝ) : eval (c1HopfUnitCircle t) R = eval (![1,0,0,0] : C1Phase) R := by
    rw [c1_hopf_resonant_circle_constant hR t]
    simp [c1HopfUnitCircle]
  simp_rw [h]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Polynomial homological derivatives are covariant under any linear
map that intertwines the two linearized vector fields. -/
theorem c1_hopf_linear_pullback_intertwines {A B : C1RealMatrix}
    (L : C1Phase →ₗ[ℝ] C1Phase) (hL : ∀ x, A *ᵥ L x = L (B *ᵥ x))
    {P : C1Poly} {d : ℕ} (hd : 0 < d) (hP : P.IsHomogeneous d) :
    c1HopfLinearPullback L (c1Homological A P) =
      c1Homological B (c1HopfLinearPullback L P) := by
  let S := c1HopfLinearPullback L P
  apply IsHomogeneous.funext (c1_hopf_linear_pullback_homogeneous L
    (c1_homological_homogeneous A hd hP))
      (c1_homological_homogeneous B hd (c1_hopf_linear_pullback_homogeneous L hP))
  intro x
  have hD (M : C1RealMatrix) (Q : C1Poly) (z : C1Phase) :
      c1DotLinear (fun i => eval z (pderiv i Q)) (M *ᵥ z) =
        eval z (c1Homological M Q) := by
    simp [c1DotLinear,c1Coord,c1Homological,c1LinearRow,mulVec,dotProduct,smul_eq_mul,mul_comm]
  have hSp : (fun z : C1Phase => eval z S) = fun z => eval (L z) P :=
    funext (c1_hopf_linear_pullback_eval L P)
  have h₁ := c1_eval_hasFDerivAt S x
  rw [hSp] at h₁
  have h₂ := (c1_eval_hasFDerivAt P (L x)).comp x
    L.toContinuousLinearMap.hasFDerivAt
  have he := congrArg (fun T : C1Phase →L[ℝ] ℝ => T (B *ᵥ x)) (h₁.unique h₂)
  change c1DotLinear (fun i => eval x (pderiv i S)) (B *ᵥ x) =
    c1DotLinear (fun i => eval (L x) (pderiv i P)) (L (B *ᵥ x)) at he
  rw [←hL,hD,hD] at he
  rw [c1_hopf_linear_pullback_eval]
  exact he.symm

/-- Transport the quartic generator and its surviving quartic back to the
physical coordinates, without changing the Lie derivative identity. -/
theorem c1_hopf_homological_split_back {A B : C1RealMatrix}
    (L : C1Phase ≃ₗ[ℝ] C1Phase) (hL : ∀ x, A *ᵥ L x = L (B *ᵥ x))
    {Q G R : C1Poly} (hQ : Q.IsHomogeneous 4) (hG : G.IsHomogeneous 4)
    (h : c1Homological B G = c1HopfLinearPullback L.toLinearMap Q - R) :
    c1Homological A (c1HopfLinearPullback L.symm.toLinearMap G) =
      Q - c1HopfLinearPullback L.symm.toLinearMap R := by
  have hLi (x : C1Phase) : B *ᵥ L.symm x = L.symm (A *ᵥ x) := by
    apply L.injective
    rw [L.apply_symm_apply,←hL,L.apply_symm_apply]
  have hr := c1_hopf_linear_pullback_intertwines L.symm.toLinearMap hLi (by decide) hG
  rw [h] at hr
  have hc : c1HopfLinearPullback L.symm.toLinearMap (c1HopfLinearPullback L.toLinearMap Q) = Q := by
    apply IsHomogeneous.funext (c1_hopf_linear_pullback_homogeneous L.symm.toLinearMap
      (c1_hopf_linear_pullback_homogeneous L.toLinearMap hQ)) hQ
    intro x
    rw [c1_hopf_linear_pullback_eval,c1_hopf_linear_pullback_eval]
    exact congrArg (fun v => eval v Q) (L.apply_symm_apply x)
  have hs : c1HopfLinearPullback L.symm.toLinearMap (c1HopfLinearPullback L.toLinearMap Q - R) =
      Q - c1HopfLinearPullback L.symm.toLinearMap R := by
    calc
      _ = c1HopfLinearPullback L.symm.toLinearMap (c1HopfLinearPullback L.toLinearMap Q) -
          c1HopfLinearPullback L.symm.toLinearMap R := by simp only [c1HopfLinearPullback,map_sub]
      _ = _ := by rw [hc]
  exact hr.symm.trans hs

end

end KiteDynamics
