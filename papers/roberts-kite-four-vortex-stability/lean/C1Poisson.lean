module

public import C1MultivariateJet
public import VortexHamiltonian
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace KiteDynamics

open Finset Filter
open scoped BigOperators
open scoped Topology

noncomputable section

/-- The reduced Poisson operator in the order x, X, y, Y. Its blocks are
zero on the diagonal with G⁻¹ and −G⁻¹ off the diagonal. -/
def c1Poisson (m : ℝ) (g : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(3/2)*g 2+(1/2)*g 3, (1/2)*g 2+(m⁻¹+1/2)*g 3,
    -((3/2)*g 0+(1/2)*g 1), -((1/2)*g 0+(m⁻¹+1/2)*g 1)]

theorem c1_poisson_contract {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    (g w : Fin 4 → ℝ) :
    c1SectionTwoForm m (c1Poisson m g) w = ∑ i, g i*w i := by
  norm_num [c1SectionTwoForm,c1Poisson,Fin.sum_univ_succ]
  field_simp [hm,hm₀]
  ring

/-- Coordinate representation of the derivative of the restricted energy. -/
def c1EnergyGradient (m k l : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  fderiv ℝ (c1SectionEnergy m k l) p (Pi.single i 1)

private theorem c1_gradient_contract (m k l : ℝ) (p w : Fin 4 → ℝ) :
    fderiv ℝ (c1SectionEnergy m k l) p w = ∑ i, c1EnergyGradient m k l p i*w i := by
  have hw : (∑ i : Fin 4, w i • Pi.single i (1:ℝ)) = w := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  conv_lhs => rw [← hw]
  rw [map_sum]
  simp only [c1EnergyGradient,map_smul,smul_eq_mul,mul_comm]

private theorem c1_energy_derivative_contract {m k l : ℝ}
    (hm : m+3 ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p) (hz : CollisionFree (c1SectionLift m k l p))
    (w : Fin 4 → ℝ) :
    c1SectionTwoForm m (c1SectionField m k l p) w =
      fderiv ℝ (c1SectionEnergy m k l) p w := by
  let L := fun t : ℝ => p+t • w
  have hL : HasDerivAt L w 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p
  have hL0 : L 0 = p := by simp [L]
  have hA := (c1_section_energy_analytic hp hz).differentiableAt.hasFDerivAt
  have hD := hA.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have hH := c1_section_hamiltonian_deriv hm hp hz w
  exact hH.unique hD

private theorem c1_twoForm_sub (m : ℝ) (u v w : Fin 4 → ℝ) :
    c1SectionTwoForm m (u-v) w = c1SectionTwoForm m u w - c1SectionTwoForm m v w := by
  unfold c1SectionTwoForm
  simp only [Pi.sub_apply]
  ring

/-- The actual nonlinear reduced field is the explicit Poisson operator
applied to the gradient of the actual restricted vortex energy. -/
theorem c1_section_field_eq_poisson {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p) (hz : CollisionFree (c1SectionLift m k l p)) :
    c1SectionField m k l p = c1Poisson m (c1EnergyGradient m k l p) := by
  apply sub_eq_zero.mp
  apply c1_section_twoForm_nondegenerate hm hm₀
  intro w
  rw [c1_twoForm_sub,c1_energy_derivative_contract hm hp hz w,
    c1_gradient_contract,c1_poisson_contract hm hm₀,sub_self]

/-- The Poisson identity holds on a neighborhood of an actual collision-free
reference kite. In particular it can be differentiated there. -/
theorem c1_section_field_eventually_poisson {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) (hz : CollisionFree (kite k l)) :
    c1SectionField m k l =ᶠ[𝓝 0] fun p => c1Poisson m (c1EnergyGradient m k l p) := by
  have hR : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), 0 < c1SectionRadicand m k l p := by
    apply (c1_section_radicand_analytic m k l 0).continuousAt.eventually
    exact lt_mem_nhds (by simp)
  have hZ : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), CollisionFree (c1SectionLift m k l p) := by
    apply (c1_section_lift_analytic (p := (0 : Fin 4 → ℝ)) (m := m) (k := k) (l := l)
      (by simp)).continuousAt.eventually
    exact (isOpen_collisionFree 4).mem_nhds (by simpa using hz)
  filter_upwards [hR,hZ] with p hp hzp
  exact c1_section_field_eq_poisson hm hm₀ hp hzp


/-- Continuous linear form of the explicit Poisson operator. -/
def c1PoissonLinear (m : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  let E := fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
  ContinuousLinearMap.pi ![(3/2 : ℝ) • E 2+(1/2 : ℝ) • E 3,
    (1/2 : ℝ) • E 2+(m⁻¹+1/2) • E 3,
    -((3/2 : ℝ) • E 0+(1/2 : ℝ) • E 1),-((1/2 : ℝ) • E 0+(m⁻¹+1/2) • E 1)]

theorem c1_poisson_linear_apply (m : ℝ) (g : Fin 4 → ℝ) :
    c1PoissonLinear m g = c1Poisson m g := by
  funext i
  fin_cases i <;> simp [c1PoissonLinear,c1Poisson,smul_eq_mul]

/-- The coordinate Hessian is the derivative of the analytic energy gradient. -/
def c1EnergyHessian (m k l : ℝ) (p : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  fderiv ℝ (c1EnergyGradient m k l) p

theorem c1_gradient_analytic {m k l : ℝ} {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p) (hz : CollisionFree (c1SectionLift m k l p)) :
    AnalyticAt ℝ (c1EnergyGradient m k l) p := by
  apply AnalyticAt.pi
  intro i
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ))).analyticAt _).comp
    (c1_section_energy_analytic hp hz).fderiv

/-- The real reduced linearization is the verified, constant Poisson
operator applied to the Hessian of the exact energy. -/
theorem c1_section_jacobian_poisson_hessian {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) (hz : CollisionFree (kite k l)) :
    fderiv ℝ (c1SectionField m k l) 0 =
      (c1PoissonLinear m).comp (c1EnergyHessian m k l 0) := by
  have h := c1_section_field_eventually_poisson hm hm₀ hz
  rw [h.fderiv_eq (𝕜 := ℝ)]
  have hg : AnalyticAt ℝ (c1EnergyGradient m k l) 0 :=
    c1_gradient_analytic (by simp) (by simpa using hz)
  simp only [← c1_poisson_linear_apply]
  exact ((c1PoissonLinear m).hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt).fderiv

private def c1Dot (w : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

private theorem c1_dot_apply (w g : Fin 4 → ℝ) :
    c1Dot w g = ∑ i, g i*w i := by
  change (ContinuousLinearMap.apply ℝ ℝ g) (c1Dot w) = _
  simp [c1Dot,map_sum,mul_comm]

/-- The exact quadratic homogeneous term is the quadratic form of the
coordinate Hessian, including the factor of two from Taylor's theorem. -/
theorem c1_hessian_quadratic_energy {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) :
    (∑ i, c1EnergyHessian m k l 0 w i*w i) =
      2 * MvPolynomial.eval w (c1EnergyHomogeneous m k l 2) := by
  let S : ℝ →L[ℝ] (Fin 4 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight w
  have hS (t : ℝ) : S t = t • w := rfl
  have hw (t : ℝ) : HasDerivAt (fun u : ℝ => S u) w t := by
    have hOne : S 1 = w := by rw [hS,one_smul]
    rw [← hOne]
    exact (S.hasFDerivAt (x := t)).hasDerivAt
  let H := c1SectionEnergy m k l
  let g := c1EnergyGradient m k l
  have hA : AnalyticAt ℝ H 0 := c1_section_energy_analytic_at_kite hz
  have hE : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℝ H (S t) := by
    have ht : Tendsto S (𝓝 0) (𝓝 (0 : Fin 4 → ℝ)) := by
      have e := S.continuous.tendsto (0:ℝ)
      rwa [map_zero] at e
    exact ht.eventually hA.eventually_analyticAt
  have hd : deriv (fun t : ℝ => H (t • w)) =ᶠ[𝓝 0] fun t => c1Dot w (g (S t)) := by
    filter_upwards [hE] with t ht
    have D := ht.differentiableAt.hasFDerivAt
    have e := (D.comp_hasDerivAt t (hw t)).deriv
    change deriv (fun u : ℝ => H (u • w)) t = _ at e
    rw [e,c1_dot_apply,c1_gradient_contract]
  have hg : AnalyticAt ℝ g 0 := c1_gradient_analytic (by simp) (by simpa using hz)
  have hG := hg.differentiableAt.hasFDerivAt
  have hS0 : (0 : Fin 4 → ℝ) = S 0 := by simp
  have hG' := hG.comp_hasDerivAt_of_eq 0 (hw 0) hS0
  have hc := (c1Dot w).hasFDerivAt.comp_hasDerivAt 0 hG'
  have h2 := c1_energy_homogeneous_taylor (m := m) hz w (n := 2) (by decide)
  have he : iteratedDeriv 2 (fun t : ℝ => H (t • w)) =
      deriv (deriv (fun t : ℝ => H (t • w))) := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  change iteratedDeriv 2 (fun t : ℝ => H (t • w)) 0 = _ at h2
  rw [he] at h2
  have hh : HasDerivAt (fun t : ℝ => c1Dot w (g (S t)))
      (c1Dot w (fderiv ℝ g 0 w)) 0 := hc
  rw [hd.deriv_eq,hh.deriv,c1_dot_apply] at h2
  norm_num [c1EnergyHessian,g] at h2 ⊢
  exact h2

end
end KiteDynamics
