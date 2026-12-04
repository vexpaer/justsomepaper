module

public import C1Midpoint
public import C1MidpointEnergy
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

namespace KiteDynamics

open MvPolynomial Filter Asymptotics
open scoped Topology

noncomputable section

theorem c1_quartic_field_scale (m : ℝ) {Q : C1Poly} (hQ : Q.IsHomogeneous 4)
    (s : ℝ) (w : C1Phase) :
    c1PolynomialField m Q (s • w) = s^3 • c1PolynomialField m Q w := by
  have hg : (fun i => eval (s • w) (pderiv i Q)) =
      s^3 • (fun i => eval w (pderiv i Q)) := by
    funext i
    exact (hQ.pderiv (i := i)).eval_smul s w
  unfold c1PolynomialField
  rw [hg,← c1_poisson_linear_apply,← c1_poisson_linear_apply,map_smul]

theorem c1_quartic_field_zero (m : ℝ) {Q : C1Poly} (hQ : Q.IsHomogeneous 4) :
    c1PolynomialField m Q 0 = 0 := by
  simpa using c1_quartic_field_scale m hQ 0 0

theorem c1_quartic_field_fderiv_zero (m : ℝ) {Q : C1Poly} (hQ : Q.IsHomogeneous 4) :
    fderiv ℝ (c1PolynomialField m Q) 0 = 0 := by
  ext w : 1
  have hs (t : ℝ) : c1PolynomialField m Q (t • w) =
      t^3 • c1PolynomialField m Q w := c1_quartic_field_scale m hQ t w
  have hL : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  have h := (c1_polynomial_field_analytic m Q 0).differentiableAt.hasFDerivAt
  have he := h.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hR : HasDerivAt (fun t : ℝ => t^3 • c1PolynomialField m Q w) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 3).smul_const (c1PolynomialField m Q w))
  change HasDerivAt (fun t : ℝ => c1PolynomialField m Q (t • w)) _ 0 at he
  rw [show (fun t : ℝ => c1PolynomialField m Q (t • w)) =
      (fun t : ℝ => t^3 • c1PolynomialField m Q w) from funext hs] at he
  exact he.unique hR

/-- Each endpoint is a genuine local analytic coordinate map at zero.
The backward-endpoint inverse is the one used to define the midpoint map. -/
theorem c1_quartic_midpoint_endpoint_local_inverse (m : ℝ) {Q : C1Poly}
    (hQ : Q.IsHomogeneous 4) (s : ℝ) :
    ∃ f : OpenPartialHomeomorph C1Phase C1Phase,
      (f : C1Phase → C1Phase) = c1MidEndpoint m Q s ∧
      0 ∈ f.source ∧ f 0 = 0 ∧ AnalyticAt ℝ f.symm 0 := by
  have hA := c1_midpoint_endpoint_analytic m Q s (0 : C1Phase)
  have hD : fderiv ℝ (c1MidEndpoint m Q s) 0 = ContinuousLinearMap.id ℝ C1Phase := by
    rw [c1_midpoint_endpoint_deriv,c1_quartic_field_fderiv_zero m hQ,smul_zero,add_zero]
  let i := ContinuousLinearEquiv.refl ℝ C1Phase
  have hS : HasStrictFDerivAt (c1MidEndpoint m Q s) (i : C1Phase →L[ℝ] C1Phase) 0 := by
    have h := hA.hasStrictFDerivAt
    rw [hD] at h
    exact h
  let f := hS.toOpenPartialHomeomorph (c1MidEndpoint m Q s)
  have hf : (f : C1Phase → C1Phase) = c1MidEndpoint m Q s := hS.toOpenPartialHomeomorph_coe
  have hz : f 0 = 0 := by simp [hf,c1MidEndpoint,c1_quartic_field_zero m hQ]
  have hs : (0 : C1Phase) ∈ f.source := hS.mem_toOpenPartialHomeomorph_source
  refine ⟨f,hf,hs,hz,?_⟩
  rw [← hz]
  have hAf : AnalyticAt ℝ f 0 := by rw [hf]; exact hA
  exact f.analyticAt_symm' (i := i) hs hAf (by rw [hf,hD]; rfl)

/-- The true implicit midpoint map exists in the physical section, is
analytic at the equilibrium, and preserves its exact constant two-form on
a neighborhood. This is an actual local map, not just a polynomial jet. -/
theorem c1_quartic_midpoint_analytic_symplectic {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    {Q : C1Poly} (hQ : Q.IsHomogeneous 4) :
    ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
      fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase),
        Φ x - x = c1PolynomialField m Q ((1/2 : ℝ) • (x + Φ x))) ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
        c1SectionTwoForm m (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = c1SectionTwoForm m u v) := by
  obtain ⟨f,hf,hs,hz,hfa⟩ := c1_quartic_midpoint_endpoint_local_inverse m hQ (-(1/2))
  let Φ : C1Phase → C1Phase := c1MidEndpoint m Q (1/2) ∘ f.symm
  have h0 : f.symm 0 = 0 := by
    simpa only [hz] using f.left_inv hs
  have ht : (0 : C1Phase) ∈ f.target := by
    rw [← hz]
    exact f.map_source hs
  have he : (c1MidEndpoint m Q (-(1/2)) ∘ f.symm : C1Phase → C1Phase) =ᶠ[𝓝 0] id := by
    filter_upwards [f.open_target.mem_nhds ht] with x hx
    exact congrFun hf.symm (f.symm x) |>.trans (f.right_inv hx)
  refine ⟨Φ, ?_, (c1_midpoint_endpoint_analytic m Q (1/2) (f.symm 0)).comp hfa, ?_, ?_, ?_⟩
  · simp [Φ,h0,c1MidEndpoint,c1_quartic_field_zero m hQ]
  · have hf_deriv (s : ℝ) :
        fderiv ℝ (c1MidEndpoint m Q s) 0 = ContinuousLinearMap.id ℝ C1Phase := by
      rw [c1_midpoint_endpoint_deriv,c1_quartic_field_fderiv_zero m hQ,smul_zero,add_zero]
    have hd (s : ℝ) : fderiv ℝ (c1MidEndpoint m Q s ∘ f.symm) 0 =
        fderiv ℝ (f.symm : C1Phase → C1Phase) 0 := by
      have hs' := (c1_midpoint_endpoint_analytic m Q s 0).differentiableAt.hasFDerivAt
      rw [hf_deriv] at hs'
      have hs'' : HasFDerivAt (c1MidEndpoint m Q s) (ContinuousLinearMap.id ℝ C1Phase)
          (f.symm 0) := by rw [h0]; exact hs'
      simpa only [ContinuousLinearMap.id_comp] using
        (hs''.comp 0 hfa.differentiableAt.hasFDerivAt).fderiv
    have hI := he.fderiv_eq (𝕜 := ℝ)
    exact (hd (1/2)).trans ((hd (-(1/2))).symm.trans (hI.trans (fderiv_id (𝕜 := ℝ))))
  · filter_upwards [he] with x hx
    let z : C1Phase := f.symm x
    have hx' : x = z + (-(1/2) : ℝ) • c1PolynomialField m Q z := hx.symm
    have hy : Φ x = z + (1/2 : ℝ) • c1PolynomialField m Q z := rfl
    have hmid : (1/2 : ℝ) • (x + Φ x) = z := by
      rw [hy,hx']
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hmid,hy,hx']
    funext j
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · filter_upwards [hfa.eventually_analyticAt,he.eventuallyEq_nhds] with x ha hex
    let z : C1Phase := f.symm x
    let L := fderiv ℝ (f.symm : C1Phase → C1Phase) x
    have hfp := (c1_midpoint_endpoint_analytic m Q (1/2) z).differentiableAt.hasFDerivAt
    have hfm := (c1_midpoint_endpoint_analytic m Q (-(1/2)) z).differentiableAt.hasFDerivAt
    have hD := ha.differentiableAt.hasFDerivAt
    have hp := (hfp.comp x hD).fderiv
    have hmD := (hfm.comp x hD).fderiv
    have hI := hex.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id] at hI
    have hI' : (fderiv ℝ (c1MidEndpoint m Q (-(1/2))) z).comp L =
        ContinuousLinearMap.id ℝ C1Phase := hmD.symm.trans hI
    intro u v
    rw [show fderiv ℝ Φ x = _ from hp]
    simp only [ContinuousLinearMap.comp_apply]
    rw [c1_midpoint_endpoint_pullbacks hm hm₀ Q]
    exact congrArg₂ (c1SectionTwoForm m) (DFunLike.congr_fun hI' u) (DFunLike.congr_fun hI' v)

/-- The actual midpoint pullback generated by a quartic agrees with
identity plus its cubic field through degree four: the error is O(||x||^5). -/
theorem c1_quartic_midpoint_jet_order {m : ℝ} {G : C1Poly} (hG : G.IsHomogeneous 4)
    {Φ : C1Phase → C1Phase} (h0 : Φ 0 = 0) (hΦ : DifferentiableAt ℝ Φ 0)
    (hmid : ∀ᶠ x in 𝓝 (0 : C1Phase),
      Φ x-x = c1PolynomialField m G ((1/2:ℝ) • (x+Φ x))) :
    C1Order (fun x => Φ x - (x+c1PolynomialField m G x)) 5 := by
  let M : C1Phase → C1Phase := fun x => (1/2:ℝ) • (x+Φ x)
  have hx : C1Order id 1 :=
    isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => by simp⟩
  have hf : C1Order Φ 1 := by
    have h := hΦ.isBigO_sub
    simp only [h0,sub_zero] at h
    exact h.trans hx
  have hM : C1Order M 1 := (hx.add hf).const_smul_left (1/2:ℝ)
  let V (x : C1Phase) : C1Phase := fun i => eval (M x) (pderiv i G)
  have hV : C1Order V 3 := isBigO_pi.mpr (fun i => c1_eval_homogeneous_order
    (show (pderiv i G).IsHomogeneous 3 from hG.pderiv) hM)
  have hPo (W : C1Phase → C1Phase) :
      (fun x => c1PoissonLinear m (W x)) =O[𝓝 0] W :=
    isBigO_iff.mpr ⟨‖c1PoissonLinear m‖, Eventually.of_forall fun x =>
      (c1PoissonLinear m).le_opNorm _⟩
  have hΔ : C1Order (fun x => Φ x-x) 3 := by
    have hh := (hPo V).trans hV
    exact hh.congr' (hmid.mono fun x hh => by
      change c1PoissonLinear m (V x) = Φ x-x
      rw [hh]
      exact c1_poisson_linear_apply m (V x)) EventuallyEq.rfl
  have hMΔ : C1Order (fun x => M x-x) 3 := by
    refine (hΔ.const_smul_left (1/2:ℝ)).congr' (Eventually.of_forall ?_) EventuallyEq.rfl
    intro x
    funext i
    simp only [M,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  let W (x : C1Phase) : C1Phase := fun i => eval (M x) (pderiv i G) - eval x (pderiv i G)
  have hW : C1Order W 5 :=
    isBigO_pi.mpr (fun i => c1_eval_homogeneous_difference (d := 2)
      (show (pderiv i G).IsHomogeneous 3 from hG.pderiv) hM hx hMΔ)
  refine ((hPo W).trans hW).congr' (hmid.mono fun x hh => ?_) EventuallyEq.rfl
  change c1PoissonLinear m (W x) = Φ x-(x+c1PolynomialField m G x)
  rw [show W x = V x - (fun i => eval x (pderiv i G)) from rfl,map_sub,
    c1_poisson_linear_apply,c1_poisson_linear_apply]
  change c1PolynomialField m G (M x) - c1PolynomialField m G x =
    Φ x - (x+c1PolynomialField m G x)
  rw [←hh]
  abel

end
end KiteDynamics
