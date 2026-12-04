module

public import C1HopfPhysicalNormalForm
public import C1HopfAnalyticQuartic
public import C1HopfRadialQuartic
public import C1HopfExactFlowChart

@[expose] public section

namespace KiteDynamics
open MvPolynomial Matrix Filter Asymptotics
open scoped Topology

noncomputable section

def c1HopfNormalQuadratic (ω : ℝ) (u : C1Phase) : ℝ :=
  ((u 2)^2+(u 3)^2)/2 + ω*(u 0*u 3-u 1*u 2)

/-- At the actual C1 Hamiltonian–Hopf point there is a real analytic
symplectic change putting the true reduced energy into normalized resonant
form through degree four. The remainder is uniformly fifth order and the
surviving quartic equals a strictly positive multiple of the squared radius
squared on the zero-momentum plane. This is a normal-form theorem, not an
assertion of nonlinear stability. -/
theorem c1_hopf_physical_analytic_resonant_normal_form :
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
              (c + c1HopfNormalQuadratic (Real.sqrt s) x + eval x R)) 5 := by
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
  have hFlow := c1_exact_canonical_field_transport_near hm hm₀ hz hΘ0 hΘa hΘs L hLsym
  let a₄ := eval (![1,0,0,0] : C1Phase) R
  refine ⟨k,l,hk,hl,hwin,hF,hs,Φ ∘ Ψ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hFlow,
    c,a₄,hpos,R,hR,hrot,c1_hopf_resonant_quartic_radial hR hrot,?_⟩
  let T := L.toLinearMap.toContinuousLinearMap
  have ht : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' 0 0 (map_zero T)
  have hT : C1Order T 1 :=
    isBigO_iff.mpr ⟨‖T‖, Eventually.of_forall fun x => by simpa using T.le_opNorm x⟩
  have hn : (fun x : C1Phase => ‖T x‖ ^ 5) =O[𝓝 0] fun x => ‖x‖ ^ 5 := by
    simpa only [pow_one,Pi.pow_apply] using (isBigO_norm_left.mpr hT).pow 5
  refine ((hnew.comp_tendsto ht).trans hn).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change c1SectionEnergy m k l (Φ (Ψ (L x))) -
      (c + eval (L x) (H 2) + eval (L x) S) =
    c1SectionEnergy m k l (Φ (Ψ (L x))) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) x + eval x R)
  have he : eval (L x) S = eval x R := by
    change eval (L x) (c1HopfLinearPullback L.symm.toLinearMap R) = _
    rw [c1_hopf_linear_pullback_eval]
    exact congrArg (fun z => eval z R) (L.symm_apply_apply x)
  rw [he,hLquad x]
  rfl

end
end KiteDynamics
