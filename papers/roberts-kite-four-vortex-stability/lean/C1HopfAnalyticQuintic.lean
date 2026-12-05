module

public import C1HopfAnalyticNormalForm
public import C1HomogeneousMidpoint
public import C1HopfFiniteHomological

@[expose] public section

namespace KiteDynamics
open MvPolynomial Matrix Filter Asymptotics
open scoped Topology

noncomputable section

/-- The actual C1 Hamiltonian–Hopf normal form through degree five.
The analytic symplectic correction eliminates the whole quintic without
changing the positive resonant quartic, leaving a uniform order-six
remainder in the exact energy and an exact local field conjugacy. -/
theorem c1_hopf_physical_analytic_quintic_normal_form_data :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let s := c1ReducedTrace k l / 2
      0 < s ∧ ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) = c1SectionTwoForm m u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm m (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, eval (L x) (c1EnergyHomogeneous m k l 2) =
            c1HopfNormalQuadratic (Real.sqrt s) x) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          (let T := Θ ∘ L
           ∀ᶠ x in 𝓝 (0 : C1Phase),
             fderiv ℝ T x (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) x) =
               c1SectionField m k l (T x)) ∧
          ∃ c a₄ : ℝ, 0 < a₄ ∧ ∃ R : C1Poly, R.IsHomogeneous 4 ∧ c1HopfRotationD ℝ R = 0 ∧
            (∀ a b : ℝ, eval (![a,b,0,0] : C1Phase) R = a₄*(a^2+b^2)^2) ∧
            C1ScalarOrder (fun x => c1SectionEnergy m k l (Θ (L x)) -
              (c + c1HopfNormalQuadratic (Real.sqrt s) x + eval x R)) 6 := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,χ,hχ,Φ,hΦ0,hΦa,hΦd,hΦs,hrem,
    L,hLsym,hLquad,hLdyn,_,G,R,hG,hR,hsplit,hrot,_,hpos⟩ :=
    c1_hopf_physical_normalized_positive_quartic
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let H := c1EnergyHomogeneous m k l
  let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
  let F := c1HopfLinearPullback L.symm.toLinearMap G
  let S := c1HopfLinearPullback L.symm.toLinearMap R
  let c := eval (0 : C1Phase) (H 0)
  have hH (n : ℕ) : (H n).IsHomogeneous n := c1_energy_component_homogeneous m k l n
  have hbr : (c1Bracket m (H 3) χ).IsHomogeneous 4 := c1_bracket_homogeneous (hH 3) hχ
  have hQ : Q.IsHomogeneous 4 :=
    (hH 4).add (by simpa using (isHomogeneous_C (σ := Fin 4) (1/2:ℝ)).mul hbr)
  have hmc := c1_hopf_physical_circulation_bracket hk hwin hF
  have hm : m+3 ≠ 0 := by dsimp [m]; linarith only [hmc.1]
  have hm₀ : m ≠ 0 := by dsimp [m]; linarith only [hmc.2]
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hLd (u : C1Phase) : c1PhysicalMatrix k l *ᵥ L u =
      L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ u) := by
    rw [c1_hopf_normalized_matrix_mulVec]
    exact hLdyn u
  have hFh : F.IsHomogeneous 4 := c1_hopf_linear_pullback_homogeneous _ hG
  have hback : c1Homological (c1PhysicalMatrix k l) F = Q-S :=
    c1_hopf_homological_split_back L hLd hQ hG hsplit
  rw [c1_homological_eq_bracket hz hm hm₀] at hback
  have hrem' : C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
      (c + eval x (H 2) + eval x Q)) 5 := by
    refine hrem.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    change c1SectionEnergy m k l (Φ x) - (eval x (H 0) + eval x (H 2) + eval x Q) =
      c1SectionEnergy m k l (Φ x) - (c + eval x (H 2) + eval x Q)
    rw [show eval x (H 0) = c from (c1_degree_zero_eval (hH 0) x).trans
      (c1_degree_zero_eval (hH 0) 0).symm]
  obtain ⟨Ψ,hΨ0,hΨa,hΨd,hΨs,hnew⟩ :=
    c1_analytic_quartic_replace hFh (hH 2) hQ hm hm₀ hback
      (fun x => c1SectionEnergy m k l (Φ x)) hrem'
  obtain ⟨hΘ0,hΘa,hΘd,hΘs⟩ :=
    c1_symplectic_analytic_comp hΦ0 hΨ0 hΦa hΨa hΦd hΨd hΦs hΨs
  let E : C1Phase → ℝ := fun x => c1SectionEnergy m k l ((Φ ∘ Ψ) x)
  let W : C1Phase → ℝ := fun x => E x - (c + eval x (H 2) + eval x S)
  have hE : AnalyticAt ℝ E 0 := by
    have he : AnalyticAt ℝ (c1SectionEnergy m k l) ((Φ ∘ Ψ) 0) := by
      rw [hΘ0]
      exact c1_section_energy_analytic_at_kite hz
    exact he.comp hΘa
  have hW : AnalyticAt ℝ W 0 :=
    hE.sub ((analyticAt_const.add (c1_eval_analytic (H 2) 0)).add (c1_eval_analytic S 0))
  obtain ⟨P,hP,hP6⟩ := c1_analytic_leading_homogeneous hW hnew
  let Pn := c1HopfLinearPullback L.toLinearMap P
  have hPn : Pn.IsHomogeneous 5 := c1_hopf_linear_pullback_homogeneous _ hP
  obtain ⟨G5,hG5,heq⟩ :=
    c1_hopf_quintic_homological (Real.sqrt_pos.2 hs).ne' hPn
  let ω := Real.sqrt s
  have hQ5 : c1Homological (c1HopfNormalizedMatrix ω) G5 = Pn := by
    rw [c1_hopf_normalized_lie_derivative]
    exact heq
  let F5 := c1HopfLinearPullback L.symm.toLinearMap G5
  have hF5 : F5.IsHomogeneous 5 := c1_hopf_linear_pullback_homogeneous _ hG5
  have hSym (x : C1Phase) :
      c1HopfNormalizedMatrix ω *ᵥ L.symm x = L.symm (c1PhysicalMatrix k l *ᵥ x) := by
    apply L.injective
    rw [L.apply_symm_apply,←hLd,L.apply_symm_apply]
  have hBack5 := c1_hopf_linear_pullback_intertwines L.symm.toLinearMap hSym (by decide) hG5
  rw [hQ5] at hBack5
  have hPback : c1HopfLinearPullback L.symm.toLinearMap Pn = P := by
    have hpback : (c1HopfLinearPullback L.symm.toLinearMap Pn).IsHomogeneous 5 :=
      c1_hopf_linear_pullback_homogeneous _ hPn
    apply IsHomogeneous.funext hpback hP
    intro x
    unfold Pn
    rw [c1_hopf_linear_pullback_eval,c1_hopf_linear_pullback_eval]
    exact congrArg (fun v => eval v P) (L.apply_symm_apply x)
  have hb5 : c1Bracket m F5 (H 2) = P - 0 := by
    change c1HopfLinearPullback L.symm.toLinearMap Pn =
      c1Homological (c1PhysicalMatrix k l) F5 at hBack5
    rw [hPback,c1_homological_eq_bracket hz hm hm₀] at hBack5
    simpa only [sub_zero] using hBack5.symm
  have hS : S.IsHomogeneous 4 := c1_hopf_linear_pullback_homogeneous _ hR
  have hE6 : C1ScalarOrder (fun x => E x - (c + eval x (H 2) + eval x S + eval x P)) 6 := by
    refine hP6.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    unfold W
    ring
  obtain ⟨Ξ,hΞ0,hΞa,hΞd,hΞs,hnew6⟩ :=
    c1_analytic_quintic_replace hF5 (hH 2) hS hP hm hm₀ hb5 E hE6
  have hnew6' : C1ScalarOrder (fun x => E (Ξ x) - (c + eval x (H 2) + eval x S)) 6 := by
    simpa only [map_zero,add_zero] using hnew6
  obtain ⟨hΘ0',hΘa',hΘd',hΘs'⟩ :=
    c1_symplectic_analytic_comp hΘ0 hΞ0 hΘa hΞa hΘd hΞd hΘs hΞs
  have hFlow := c1_exact_canonical_field_transport_near hm hm₀ hz hΘ0' hΘa' hΘs' L hLsym
  let a₄ := eval (![1,0,0,0] : C1Phase) R
  refine ⟨k,l,hk,hl,hwin,hF,hs,(Φ ∘ Ψ) ∘ Ξ,hΘ0',hΘa',hΘd',hΘs',L,hLsym,hLquad,hLd,hFlow,
    c,a₄,hpos,R,hR,hrot,c1_hopf_resonant_quartic_radial hR hrot,?_⟩
  let T := L.toLinearMap.toContinuousLinearMap
  have ht : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' 0 0 (map_zero T)
  have hT : C1Order T 1 :=
    isBigO_iff.mpr ⟨‖T‖, Eventually.of_forall fun x => by simpa using T.le_opNorm x⟩
  have hn : (fun x : C1Phase => ‖T x‖ ^ 6) =O[𝓝 0] fun x => ‖x‖ ^ 6 := by
    simpa only [pow_one,Pi.pow_apply] using (isBigO_norm_left.mpr hT).pow 6
  refine ((hnew6'.comp_tendsto ht).trans hn).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change c1SectionEnergy m k l (Φ (Ψ (Ξ (L x)))) -
      (c + eval (L x) (H 2) + eval (L x) S) =
    c1SectionEnergy m k l (Φ (Ψ (Ξ (L x)))) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) x + eval x R)
  have he : eval (L x) S = eval x R := by
    change eval (L x) (c1HopfLinearPullback L.symm.toLinearMap R) = _
    rw [c1_hopf_linear_pullback_eval]
    exact congrArg (fun z => eval z R) (L.symm_apply_apply x)
  rw [he,hLquad x]
  rfl

theorem c1_hopf_physical_analytic_quintic_normal_form :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let s := c1ReducedTrace k l / 2
      0 < s ∧ ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) = c1SectionTwoForm m u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm m (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (let T := Θ ∘ L
           ∀ᶠ x in 𝓝 (0 : C1Phase),
             fderiv ℝ T x (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) x) =
               c1SectionField m k l (T x)) ∧
          ∃ c a₄ : ℝ, 0 < a₄ ∧ ∃ R : C1Poly, R.IsHomogeneous 4 ∧ c1HopfRotationD ℝ R = 0 ∧
            (∀ a b : ℝ, eval (![a,b,0,0] : C1Phase) R = a₄*(a^2+b^2)^2) ∧
            C1ScalarOrder (fun x => c1SectionEnergy m k l (Θ (L x)) -
              (c + c1HopfNormalQuadratic (Real.sqrt s) x + eval x R)) 6 := by
  obtain ⟨k,l,hk,hl,hw,hf,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,_,_,hFlow,h⟩ :=
    c1_hopf_physical_analytic_quintic_normal_form_data
  exact ⟨k,l,hk,hl,hw,hf,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hFlow,h⟩

end
end KiteDynamics
