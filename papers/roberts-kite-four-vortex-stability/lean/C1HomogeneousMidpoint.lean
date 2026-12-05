module

public import C1QuarticMidpoint
public import C1HopfAnalyticQuartic
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace KiteDynamics

open MvPolynomial Filter Asymptotics
open scoped Topology

noncomputable section

theorem c1_homogeneous_field_scale (m : ℝ) {d : ℕ} {Q : C1Poly} (hQ : Q.IsHomogeneous (d+3))
    (s : ℝ) (w : C1Phase) :
    c1PolynomialField m Q (s • w) = s^(d+2) • c1PolynomialField m Q w := by
  have hg : (fun i => eval (s • w) (pderiv i Q)) =
      s^(d+2) • (fun i => eval w (pderiv i Q)) := by
    funext i
    exact (hQ.pderiv (i := i)).eval_smul s w
  unfold c1PolynomialField
  rw [hg,← c1_poisson_linear_apply,← c1_poisson_linear_apply,map_smul]

theorem c1_homogeneous_field_zero (m : ℝ) {d : ℕ} {Q : C1Poly} (hQ : Q.IsHomogeneous (d+3)) :
    c1PolynomialField m Q 0 = 0 := by
  simpa [pow_succ] using c1_homogeneous_field_scale m hQ 0 0

theorem c1_homogeneous_field_fderiv_zero (m : ℝ) {d : ℕ} {Q : C1Poly} (hQ : Q.IsHomogeneous (d+3)) :
    fderiv ℝ (c1PolynomialField m Q) 0 = 0 := by
  ext w : 1
  have hs (t : ℝ) : c1PolynomialField m Q (t • w) =
      t^(d+2) • c1PolynomialField m Q w := c1_homogeneous_field_scale m hQ t w
  have hL : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  have h := (c1_polynomial_field_analytic m Q 0).differentiableAt.hasFDerivAt
  have he := h.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hR : HasDerivAt (fun t : ℝ => t^(d+2) • c1PolynomialField m Q w) 0 0 := by
    simpa [pow_succ] using (((hasDerivAt_id (0:ℝ)).pow (d+2)).smul_const (c1PolynomialField m Q w))
  change HasDerivAt (fun t : ℝ => c1PolynomialField m Q (t • w)) _ 0 at he
  rw [show (fun t : ℝ => c1PolynomialField m Q (t • w)) =
      (fun t : ℝ => t^(d+2) • c1PolynomialField m Q w) from funext hs] at he
  exact he.unique hR

/-- Each endpoint is a genuine local analytic coordinate map at zero.
The backward-endpoint inverse is the one used to define the midpoint map. -/
theorem c1_homogeneous_midpoint_endpoint_local_inverse (m : ℝ) {d : ℕ} {Q : C1Poly}
    (hQ : Q.IsHomogeneous (d+3)) (s : ℝ) :
    ∃ f : OpenPartialHomeomorph C1Phase C1Phase,
      (f : C1Phase → C1Phase) = c1MidEndpoint m Q s ∧
      0 ∈ f.source ∧ f 0 = 0 ∧ AnalyticAt ℝ f.symm 0 := by
  have hA := c1_midpoint_endpoint_analytic m Q s (0 : C1Phase)
  have hD : fderiv ℝ (c1MidEndpoint m Q s) 0 = ContinuousLinearMap.id ℝ C1Phase := by
    rw [c1_midpoint_endpoint_deriv,c1_homogeneous_field_fderiv_zero m hQ,smul_zero,add_zero]
  let i := ContinuousLinearEquiv.refl ℝ C1Phase
  have hS : HasStrictFDerivAt (c1MidEndpoint m Q s) (i : C1Phase →L[ℝ] C1Phase) 0 := by
    have h := hA.hasStrictFDerivAt
    rw [hD] at h
    exact h
  let f := hS.toOpenPartialHomeomorph (c1MidEndpoint m Q s)
  have hf : (f : C1Phase → C1Phase) = c1MidEndpoint m Q s := hS.toOpenPartialHomeomorph_coe
  have hz : f 0 = 0 := by simp [hf,c1MidEndpoint,c1_homogeneous_field_zero m hQ]
  have hs : (0 : C1Phase) ∈ f.source := hS.mem_toOpenPartialHomeomorph_source
  refine ⟨f,hf,hs,hz,?_⟩
  rw [← hz]
  have hAf : AnalyticAt ℝ f 0 := by rw [hf]; exact hA
  exact f.analyticAt_symm' (i := i) hs hAf (by rw [hf,hD]; rfl)

/-- The true implicit midpoint map exists in the physical section, is
analytic at the equilibrium, and preserves its exact constant two-form on
a neighborhood. This is an actual local map, not just a polynomial jet. -/
theorem c1_homogeneous_midpoint_analytic_symplectic {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    {d : ℕ} {Q : C1Poly} (hQ : Q.IsHomogeneous (d+3)) :
    ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
      fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase),
        Φ x - x = c1PolynomialField m Q ((1/2 : ℝ) • (x + Φ x))) ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
        c1SectionTwoForm m (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = c1SectionTwoForm m u v) := by
  obtain ⟨f,hf,hs,hz,hfa⟩ := c1_homogeneous_midpoint_endpoint_local_inverse m hQ (-(1/2))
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
  · simp [Φ,h0,c1MidEndpoint,c1_homogeneous_field_zero m hQ]
  · have hf_deriv (s : ℝ) :
        fderiv ℝ (c1MidEndpoint m Q s) 0 = ContinuousLinearMap.id ℝ C1Phase := by
      rw [c1_midpoint_endpoint_deriv,c1_homogeneous_field_fderiv_zero m hQ,smul_zero,add_zero]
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

/-- A midpoint map from a degree-(d+3) generator agrees with identity
plus its degree-(d+2) field up to order 2d+3. -/
theorem c1_homogeneous_midpoint_jet_order {m : ℝ} {d : ℕ} {G : C1Poly} (hG : G.IsHomogeneous (d+3))
    {Φ : C1Phase → C1Phase} (h0 : Φ 0 = 0) (hΦ : DifferentiableAt ℝ Φ 0)
    (hmid : ∀ᶠ x in 𝓝 (0 : C1Phase),
      Φ x-x = c1PolynomialField m G ((1/2:ℝ) • (x+Φ x))) :
    C1Order (fun x => Φ x - (x+c1PolynomialField m G x)) (d+1+(d+2)) := by
  let M : C1Phase → C1Phase := fun x => (1/2:ℝ) • (x+Φ x)
  have hx : C1Order id 1 :=
    isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => by simp⟩
  have hf : C1Order Φ 1 := by
    have h := hΦ.isBigO_sub
    simp only [h0,sub_zero] at h
    exact h.trans hx
  have hM : C1Order M 1 := (hx.add hf).const_smul_left (1/2:ℝ)
  let V (x : C1Phase) : C1Phase := fun i => eval (M x) (pderiv i G)
  have hV : C1Order V (d+2) := isBigO_pi.mpr (fun i => c1_eval_homogeneous_order
    (show (pderiv i G).IsHomogeneous (d+2) from hG.pderiv) hM)
  have hPo (W : C1Phase → C1Phase) :
      (fun x => c1PoissonLinear m (W x)) =O[𝓝 0] W :=
    isBigO_iff.mpr ⟨‖c1PoissonLinear m‖, Eventually.of_forall fun x =>
      (c1PoissonLinear m).le_opNorm _⟩
  have hΔ : C1Order (fun x => Φ x-x) (d+2) := by
    have hh := (hPo V).trans hV
    exact hh.congr' (hmid.mono fun x hh => by
      change c1PoissonLinear m (V x) = Φ x-x
      rw [hh]
      exact c1_poisson_linear_apply m (V x)) EventuallyEq.rfl
  have hMΔ : C1Order (fun x => M x-x) (d+2) := by
    refine (hΔ.const_smul_left (1/2:ℝ)).congr' (Eventually.of_forall ?_) EventuallyEq.rfl
    intro x
    funext i
    simp only [M,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  let W (x : C1Phase) : C1Phase := fun i => eval (M x) (pderiv i G) - eval x (pderiv i G)
  have hW : C1Order W (d+1+(d+2)) :=
    isBigO_pi.mpr (fun i => c1_eval_homogeneous_difference (d := d+1)
      (show (pderiv i G).IsHomogeneous (d+2) from hG.pderiv) hM hx hMΔ)
  refine ((hPo W).trans hW).congr' (hmid.mono fun x hh => ?_) EventuallyEq.rfl
  change c1PoissonLinear m (W x) = Φ x-(x+c1PolynomialField m G x)
  rw [show W x = V x - (fun i => eval x (pderiv i G)) from rfl,map_sub,
    c1_poisson_linear_apply,c1_poisson_linear_apply]
  change c1PolynomialField m G (M x) - c1PolynomialField m G x =
    Φ x - (x+c1PolynomialField m G x)
  rw [←hh]
  abel


/-- Every diagonal of a multilinear form on the finite-dimensional
C1 phase space is represented by an actual homogeneous polynomial. -/
theorem c1_multilinear_diagonal_polynomial (n : ℕ)
    (A : C1Phase [×n]→L[ℝ] ℝ) :
    ∃ P : C1Poly, P.IsHomogeneous n ∧ ∀ x : C1Phase, eval x P = A (fun _ => x) := by
  classical
  let b : Fin 4 → C1Phase := fun j => Pi.single j 1
  let P : C1Poly := ∑ r : Fin n → Fin 4, C (A (fun i => b (r i))) * ∏ i, X (r i)
  refine ⟨P,?_,?_⟩
  · apply IsHomogeneous.sum
    intro r _
    have hprod : (∏ i : Fin n, (X (r i) : C1Poly)).IsHomogeneous
        (∑ _i : Fin n, (1 : ℕ)) := IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℝ (r i)
    have hmono := (isHomogeneous_C (σ := Fin 4) (A (fun i => b (r i)))).mul hprod
    simpa using hmono
  · intro x
    have hx : (∑ j, x j • b j) = x := by
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [b]
      · intro j hj hji
        simp [b,Pi.single_eq_of_ne (Ne.symm hji)]
    have hA := A.toMultilinearMap.map_sum (fun (_ : Fin n) (j : Fin 4) => x j • b j)
    change A (fun _ : Fin n => ∑ j, x j • b j) = _ at hA
    rw [hx] at hA
    rw [hA]
    simp only [P,map_sum,map_mul,eval_C,map_prod,eval_X]
    apply Finset.sum_congr rfl
    intro r _
    change A (fun i => b (r i)) * (∏ i, x (r i)) =
      A (fun i => x (r i) • b (r i))
    rw [A.map_smul_univ,smul_eq_mul,mul_comm]

/-- Extract the leading homogeneous polynomial from an analytic
remainder. The stated lower order kills all lower Taylor diagonals. -/
theorem c1_analytic_leading_homogeneous {f : C1Phase → ℝ} (hf : AnalyticAt ℝ f 0)
    {n : ℕ} (hord : C1ScalarOrder f n) :
    ∃ P : C1Poly, P.IsHomogeneous n ∧ C1ScalarOrder (fun x => f x-eval x P) (n+1) := by
  obtain ⟨p,hp⟩ := hf
  have ht (j : ℕ) : C1ScalarOrder (fun x => f x-p.partialSum j x) j := by
    simpa only [zero_add] using hp.isBigO_sub_partialSum_pow j
  have hterm (j : ℕ) (hj : j < n) : ∀ x, p j (fun _ => x) = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hsum : p.partialSum (j+1) = fun x => p j (fun _ => x) := by
        funext x
        change (∑ i ∈ Finset.range (j+1), p i (fun _ => x)) = _
        apply Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))
        intro i hi hij
        exact ih i (by have := Finset.mem_range.mp hi; omega) (by have := Finset.mem_range.mp hi; omega) x
      have hre := ht (j+1)
      rw [hsum] at hre
      have hh := (hord.trans (c1_norm_power_order (j+1) n (by omega))).sub hre
      have hsmall : C1ScalarOrder (fun x => p j (fun _ => x)) (j+1) :=
        hh.congr' (Eventually.of_forall fun x => by dsimp; ring) EventuallyEq.rfl
      exact hsmall.continuousMultilinearMap_apply_eq_zero
  obtain ⟨P,hP,hPe⟩ := c1_multilinear_diagonal_polynomial n (p n)
  refine ⟨P,hP,?_⟩
  have hsum : p.partialSum (n+1) = fun x => eval x P := by
    funext x
    rw [hPe]
    change (∑ i ∈ Finset.range (n+1), p i (fun _ => x)) = _
    apply Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))
    intro i hi hin
    exact hterm i (by have := Finset.mem_range.mp hi; omega) x
  simpa only [hsum] using ht (n+1)


private theorem c1_hopfh_id_order : C1Order id 1 :=
  isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => by simp⟩

theorem c1_homogeneous_generator_field_order {m : ℝ} {d : ℕ} {F : C1Poly}
    (hF : F.IsHomogeneous (d+3)) :
    C1Order (c1PolynomialField m F) (d+2) := by
  let V (x : C1Phase) : C1Phase := fun i => eval x (pderiv i F)
  have hV : C1Order V (d+2) := isBigO_pi.mpr fun i =>
    c1_eval_homogeneous_order (show (pderiv i F).IsHomogeneous (d+2) from hF.pderiv)
      c1_hopfh_id_order
  have hPo : (fun x => c1PoissonLinear m (V x)) =O[𝓝 0] V :=
    isBigO_iff.mpr ⟨‖c1PoissonLinear m‖, Eventually.of_forall fun x =>
      (c1PoissonLinear m).le_opNorm _⟩
  change (fun x => c1Poisson m (V x)) =O[𝓝 0] (fun x => ‖x‖ ^ (d+2))
  simpa only [c1_poisson_linear_apply] using hPo.trans hV

/-- The first jet of the honest midpoint map contributes exactly the
Poisson bracket to the quadratic energy. Lower retained terms of degree
at least three are unaffected through the generator's degree. -/
theorem c1_homogeneous_midpoint_polynomial_energy {m : ℝ} {d r : ℕ} (hr : 3 ≤ r)
    {F H Q : C1Poly} (hF : F.IsHomogeneous (d+3)) (hH : H.IsHomogeneous 2)
    (hQ : Q.IsHomogeneous r) {Ψ : C1Phase → C1Phase}
    (hjet : C1Order (fun x => Ψ x - (x+c1PolynomialField m F x)) (d+1+(d+2))) :
    C1ScalarOrder (fun x => eval (Ψ x) H + eval (Ψ x) Q -
      (eval x H + eval x Q + eval x (c1Bracket m H F))) (d+4) := by
  let X := c1PolynomialField m F
  let δ := fun x => Ψ x - x
  let E := fun x => Ψ x-(x+X x)
  have hX : C1Order X (d+2) := c1_homogeneous_generator_field_order hF
  have hE : C1Order E (d+1+(d+2)) := hjet
  have hδ : C1Order δ (d+2) := by
    refine (hX.add (hE.trans (c1_norm_power_order (d+2) _ (by omega)))).congr'
      (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    change X x + (Ψ x-(x+X x)) = Ψ x-x
    abel
  have hΨ : C1Order Ψ 1 := by
    refine (c1_hopfh_id_order.add (hδ.trans (c1_norm_power_order 1 (d+2) (by omega)))).congr'
      (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    change x+(Ψ x-x) = Ψ x
    abel
  have hdir : C1ScalarOrder (fun x => fderiv ℝ (fun z => eval z H) x (E x)) (d+4) :=
    (c1_eval_fderiv_order (d := 1) hH c1_hopfh_id_order hE).trans
      (c1_norm_power_order _ _ (by omega))
  have hrem : C1ScalarOrder (fun x => eval (δ x) H) (d+4) :=
    (c1_eval_homogeneous_order_of_order hH hδ).trans (c1_norm_power_order _ _ (by omega))
  have hq : C1ScalarOrder (fun x => eval (Ψ x) Q - eval x Q) (d+4) := by
    have hQ' : Q.IsHomogeneous (r-1+1) := by rwa [Nat.sub_add_cancel (by omega)]
    exact (c1_eval_homogeneous_difference (d := r-1) hQ' hΨ c1_hopfh_id_order hδ).trans
      (c1_norm_power_order _ _ (by omega))
  refine ((hdir.add hrem).add hq).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change _ = eval (Ψ x) H + eval (Ψ x) Q -
    (eval x H + eval x Q + eval x (c1Bracket m H F))
  have h₁ := c1_quadratic_eval_remainder hH x (δ x)
  have h₂ : x+δ x = Ψ x := by change x+(Ψ x-x) = Ψ x; abel
  have h₃ : δ x = E x+X x := by change Ψ x-x = Ψ x-(x+X x)+X x; abel
  have hb := c1_bracket_eval m H F x
  change eval x (c1Bracket m H F) = fderiv ℝ (fun z => eval z H) x (X x) at hb
  rw [c1EvalRemainder,h₂] at h₁
  rw [show fderiv ℝ (fun z => eval z H) x (δ x) =
      fderiv ℝ (fun z => eval z H) x (E x) + fderiv ℝ (fun z => eval z H) x (X x)
      by rw [h₃,map_add]] at h₁
  linarith only [h₁,hb]

/-- An analytic symplectic midpoint map implements a verified quintic
Poisson correction, preserves the retained quartic, and leaves an
order-six remainder in the exact pulled-back energy. -/
theorem c1_analytic_quintic_replace {m : ℝ} {F H Q P R : C1Poly} {c : ℝ}
    (hF : F.IsHomogeneous 5) (hH : H.IsHomogeneous 2)
    (hQ : Q.IsHomogeneous 4) (hP : P.IsHomogeneous 5)
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    (hb : c1Bracket m F H = P-R)
    (energy : C1Phase → ℝ)
    (h : C1ScalarOrder (fun x => energy x - (c + eval x H + eval x Q + eval x P)) 6) :
    ∃ Ψ : C1Phase → C1Phase, Ψ 0 = 0 ∧ AnalyticAt ℝ Ψ 0 ∧
      fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
      (∀ᶠ x in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
        c1SectionTwoForm m (fderiv ℝ Ψ x u) (fderiv ℝ Ψ x v) = c1SectionTwoForm m u v) ∧
      C1ScalarOrder (fun x => energy (Ψ x) - (c + eval x H + eval x Q + eval x R)) 6 := by
  have hF' : F.IsHomogeneous (2+3) := hF
  obtain ⟨Ψ,h₀,hA,hD,hmid,hS⟩ := c1_homogeneous_midpoint_analytic_symplectic hm hm₀ hF'
  have hjet := c1_homogeneous_midpoint_jet_order hF' h₀ hA.differentiableAt hmid
  have hPe := c1_homogeneous_midpoint_polynomial_energy (by decide : 3 ≤ 4)
    hF' hH hQ hjet
  have heq : P+c1Bracket m H F = R := by
    rw [c1_bracket_antisym m H F,hb]
    abel
  have ht : Tendsto Ψ (𝓝 0) (𝓝 0) := by
    have he : Tendsto Ψ (𝓝 0) (𝓝 (Ψ 0)) := hA.continuousAt
    rwa [h₀] at he
  have hΨ : C1Order Ψ 1 := by
    have hs := hA.differentiableAt.isBigO_sub
    simp only [h₀,sub_zero] at hs
    exact hs.trans c1_hopfh_id_order
  have hX := c1_homogeneous_generator_field_order (m := m) hF'
  have hδ : C1Order (fun x => Ψ x-x) 4 := by
    refine (hX.add (hjet.trans (c1_norm_power_order 4 7 (by decide)))).congr'
      (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    change c1PolynomialField m F x + (Ψ x-(x+c1PolynomialField m F x)) = Ψ x-x
    abel
  have hpd := (c1_eval_homogeneous_difference (d := 4) hP hΨ c1_hopfh_id_order hδ).trans
    (c1_norm_power_order 6 8 (by decide))
  have hnorm : (fun x : C1Phase => ‖Ψ x‖ ^ 6) =O[𝓝 0] fun x => ‖x‖ ^ 6 := by
    simpa only [pow_one,Pi.pow_apply] using (isBigO_norm_left.mpr hΨ).pow 6
  have h₁ := (h.comp_tendsto ht).trans hnorm
  refine ⟨Ψ,h₀,hA,hD,hS,((h₁.add hPe).add hpd).congr'
    (Eventually.of_forall fun x => ?_) EventuallyEq.rfl⟩
  change (energy (Ψ x) - (c+eval (Ψ x) H+eval (Ψ x) Q+eval (Ψ x) P)) +
    (eval (Ψ x) H+eval (Ψ x) Q-(eval x H+eval x Q+eval x (c1Bracket m H F))) +
    (eval (Ψ x) P-eval x P) =
      energy (Ψ x)-(c+eval x H+eval x Q+eval x R)
  have hsum : eval x P+eval x (c1Bracket m H F) = eval x R := by rw [←map_add,heq]
  linarith only [hsum]

end
end KiteDynamics
