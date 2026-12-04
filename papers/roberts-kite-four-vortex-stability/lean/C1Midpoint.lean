module

public import C1PoissonBracket
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

namespace KiteDynamics

open MvPolynomial Filter
open scoped Topology

noncomputable section

theorem c1_eval_analytic (P : C1Poly) (w : C1Phase) :
    AnalyticAt ℝ (fun z => eval z P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const (v := a) (x := w))
  | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
  | mul_X P j hP => simpa only [map_mul,eval_X,c1Coord,ContinuousLinearMap.proj_apply] using hP.fun_mul ((c1Coord j).analyticAt w)

theorem c1_polynomial_field_analytic (m : ℝ) (P : C1Poly) (w : C1Phase) :
    AnalyticAt ℝ (c1PolynomialField m P) w := by
  have h : AnalyticAt ℝ (fun z : C1Phase => fun i => eval z (pderiv i P)) w :=
    AnalyticAt.pi fun i => c1_eval_analytic _ w
  unfold c1PolynomialField
  simpa only [c1_poisson_linear_apply,Function.comp_def] using
    ((c1PoissonLinear m).analyticAt _).comp h

theorem c1_cubic_field_zero (m : ℝ) {Q : C1Poly} (hQ : Q.IsHomogeneous 3) :
    c1PolynomialField m Q 0 = 0 := by
  simpa using c1_cubic_field_scale m hQ 0 0

theorem c1_cubic_field_fderiv_zero (m : ℝ) {Q : C1Poly} (hQ : Q.IsHomogeneous 3) :
    fderiv ℝ (c1PolynomialField m Q) 0 = 0 := by
  ext w : 1
  have hs (t : ℝ) : c1PolynomialField m Q (t • w) =
      t^2 • c1PolynomialField m Q w := c1_cubic_field_scale m hQ t w
  have hL : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  have h := (c1_polynomial_field_analytic m Q 0).differentiableAt.hasFDerivAt
  have he := h.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hR : HasDerivAt (fun t : ℝ => t^2 • c1PolynomialField m Q w) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 2).smul_const (c1PolynomialField m Q w))
  change HasDerivAt (fun t : ℝ => c1PolynomialField m Q (t • w)) _ 0 at he
  rw [show (fun t : ℝ => c1PolynomialField m Q (t • w)) =
      (fun t : ℝ => t^2 • c1PolynomialField m Q w) from funext hs] at he
  exact he.unique hR

private def twoFormRight (m : ℝ) (v : C1Phase) : C1Phase →L[ℝ] ℝ :=
  ((m+2)/(m+3)) • (v 2 • c1Coord 0 - v 0 • c1Coord 2) +
  (-m/(m+3)) • (v 3 • c1Coord 0 + v 2 • c1Coord 1 -
    v 1 • c1Coord 2 - v 0 • c1Coord 3) +
  (3*m/(m+3)) • (v 3 • c1Coord 1 - v 1 • c1Coord 3)

private theorem twoFormRight_apply (m : ℝ) (v u : C1Phase) :
    twoFormRight m v u = c1SectionTwoForm m u v := by
  simp [twoFormRight,c1SectionTwoForm,c1Coord,smul_eq_mul]
  ring

private theorem twoForm_antisym (m : ℝ) (u v : C1Phase) :
    c1SectionTwoForm m u v = -c1SectionTwoForm m v u := by
  simp only [c1SectionTwoForm]
  ring

/-- Differentiating the verified Hamiltonian contraction gives a symmetric
bilinear Hessian. Equivalently, the field derivative is infinitesimally symplectic. -/
theorem c1_polynomial_field_infinitesimal {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    (Q : C1Poly) (w u v : C1Phase) :
    let A := fderiv ℝ (c1PolynomialField m Q) w
    c1SectionTwoForm m (A u) v + c1SectionTwoForm m u (A v) = 0 := by
  dsimp only
  let f : C1Phase → ℝ := fun z => eval z Q
  let X := c1PolynomialField m Q
  let A := fderiv ℝ X w
  let D := fderiv ℝ (fderiv ℝ f) w
  have ha : AnalyticAt ℝ f w := c1_eval_analytic Q w
  have hs : IsSymmSndFDerivAt ℝ f w :=
    (ha.contDiffAt (n := ⊤)).isSymmSndFDerivAt (by simp)
  have aux (x y : C1Phase) : c1SectionTwoForm m (A x) y = D x y := by
    have H : HasFDerivAt X A w := (c1_polynomial_field_analytic m Q w).differentiableAt.hasFDerivAt
    have h₁ := (twoFormRight m y).hasFDerivAt.comp w H
    have h₂ := (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp w
      ha.fderiv.differentiableAt.hasFDerivAt
    have e : (⇑(twoFormRight m y) ∘ X) =
        ((⇑(ContinuousLinearMap.apply ℝ ℝ y)) ∘ fderiv ℝ f) := by
      funext z
      exact (twoFormRight_apply m y (X z)).trans (c1_polynomial_field_contract hm hm₀ Q z y)
    rw [e] at h₁
    have hh := DFunLike.congr_fun (h₁.unique h₂) x
    simpa only [ContinuousLinearMap.comp_apply,twoFormRight_apply,
      ContinuousLinearMap.apply_apply,D] using hh
  change c1SectionTwoForm m (A u) v + c1SectionTwoForm m u (A v) = 0
  rw [twoForm_antisym m u (A v),aux,aux,hs u v,add_neg_cancel]

/-- Equality of the two pullbacks of the actual constant section two-form
when the infinitesimal Hamiltonian identity holds. -/
theorem c1_midpoint_pullback_identity (m : ℝ) (u v a b : C1Phase)
    (h : c1SectionTwoForm m a v + c1SectionTwoForm m u b = 0) :
    c1SectionTwoForm m (u + (1/2:ℝ) • a) (v + (1/2:ℝ) • b) =
      c1SectionTwoForm m (u - (1/2:ℝ) • a) (v - (1/2:ℝ) • b) := by
  simp only [c1SectionTwoForm,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination h

/-- Forward and backward implicit-midpoint endpoint maps. -/
def c1MidEndpoint (m : ℝ) (Q : C1Poly) (s : ℝ) (w : C1Phase) : C1Phase :=
  w + s • c1PolynomialField m Q w

theorem c1_midpoint_endpoint_analytic (m : ℝ) (Q : C1Poly) (s : ℝ) (w : C1Phase) :
    AnalyticAt ℝ (c1MidEndpoint m Q s) w := by
  exact analyticAt_id.fun_add ((c1_polynomial_field_analytic m Q w).fun_const_smul (c := s))

theorem c1_midpoint_endpoint_deriv (m : ℝ) (Q : C1Poly) (s : ℝ) (w : C1Phase) :
    fderiv ℝ (c1MidEndpoint m Q s) w =
      ContinuousLinearMap.id ℝ C1Phase + s • fderiv ℝ (c1PolynomialField m Q) w := by
  exact ((hasFDerivAt_id w).add
    ((c1_polynomial_field_analytic m Q w).differentiableAt.hasFDerivAt.const_smul s)).fderiv

theorem c1_midpoint_endpoint_pullbacks {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    (Q : C1Poly) (w u v : C1Phase) :
    let Dp := fderiv ℝ (c1MidEndpoint m Q (1/2)) w
    let Dm := fderiv ℝ (c1MidEndpoint m Q (-(1/2))) w
    c1SectionTwoForm m (Dp u) (Dp v) = c1SectionTwoForm m (Dm u) (Dm v) := by
  dsimp only
  simp only [c1_midpoint_endpoint_deriv,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,neg_smul,← sub_eq_add_neg]
  exact c1_midpoint_pullback_identity m u v _ _ (c1_polynomial_field_infinitesimal hm hm₀ Q w u v)

/-- Each endpoint is a genuine local analytic coordinate map at zero.
The backward-endpoint inverse is the one used to define the midpoint map. -/
theorem c1_midpoint_endpoint_local_inverse (m : ℝ) {Q : C1Poly}
    (hQ : Q.IsHomogeneous 3) (s : ℝ) :
    ∃ f : OpenPartialHomeomorph C1Phase C1Phase,
      (f : C1Phase → C1Phase) = c1MidEndpoint m Q s ∧
      0 ∈ f.source ∧ f 0 = 0 ∧ AnalyticAt ℝ f.symm 0 := by
  have hA := c1_midpoint_endpoint_analytic m Q s (0 : C1Phase)
  have hD : fderiv ℝ (c1MidEndpoint m Q s) 0 = ContinuousLinearMap.id ℝ C1Phase := by
    rw [c1_midpoint_endpoint_deriv,c1_cubic_field_fderiv_zero m hQ,smul_zero,add_zero]
  let i := ContinuousLinearEquiv.refl ℝ C1Phase
  have hS : HasStrictFDerivAt (c1MidEndpoint m Q s) (i : C1Phase →L[ℝ] C1Phase) 0 := by
    have h := hA.hasStrictFDerivAt
    rw [hD] at h
    exact h
  let f := hS.toOpenPartialHomeomorph (c1MidEndpoint m Q s)
  have hf : (f : C1Phase → C1Phase) = c1MidEndpoint m Q s := hS.toOpenPartialHomeomorph_coe
  have hz : f 0 = 0 := by simp [hf,c1MidEndpoint,c1_cubic_field_zero m hQ]
  have hs : (0 : C1Phase) ∈ f.source := hS.mem_toOpenPartialHomeomorph_source
  refine ⟨f,hf,hs,hz,?_⟩
  rw [← hz]
  have hAf : AnalyticAt ℝ f 0 := by rw [hf]; exact hA
  exact f.analyticAt_symm' (i := i) hs hAf (by rw [hf,hD]; rfl)

/-- The true implicit midpoint map exists in the physical section, is
analytic at the equilibrium, and preserves its exact constant two-form on
a neighborhood. This is an actual local map, not just a polynomial jet. -/
theorem c1_midpoint_analytic_symplectic {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    {Q : C1Poly} (hQ : Q.IsHomogeneous 3) :
    ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
      fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase),
        Φ x - x = c1PolynomialField m Q ((1/2 : ℝ) • (x + Φ x))) ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
        c1SectionTwoForm m (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = c1SectionTwoForm m u v) := by
  obtain ⟨f,hf,hs,hz,hfa⟩ := c1_midpoint_endpoint_local_inverse m hQ (-(1/2))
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
  · simp [Φ,h0,c1MidEndpoint,c1_cubic_field_zero m hQ]
  · have hf_deriv (s : ℝ) :
        fderiv ℝ (c1MidEndpoint m Q s) 0 = ContinuousLinearMap.id ℝ C1Phase := by
      rw [c1_midpoint_endpoint_deriv,c1_cubic_field_fderiv_zero m hQ,smul_zero,add_zero]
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

end
end KiteDynamics
