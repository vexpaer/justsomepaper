module

public import C1HopfAnalyticQuintic
public import C1HopfInvariantSpan

@[expose] public section

namespace KiteDynamics
open MvPolynomial Matrix Filter Asymptotics
open scoped Topology

noncomputable section

/-- The quartic in the published Hamiltonian–Hopf stability theorem, or
the equivalent representative used in the verified radial-return formula. -/
def c1HopfStandardQuartic (elastic : Bool) (a b c : ℝ) : C1Poly :=
  let r := c1HopfRadialX
  let p := c1HopfRadialY
  let j := c1HopfAngularJ
  C a*r^2 + C b*r*j + if elastic then C (3*c/2)*r*p else C c*j^2

private theorem hopf_quad_hom :
    c1HopfRadialX.IsHomogeneous 2 ∧ c1HopfRadialY.IsHomogeneous 2 ∧
      c1HopfDotXY.IsHomogeneous 2 ∧ c1HopfAngularJ.IsHomogeneous 2 := by
  have x (i : Fin 4) : (X i : C1Poly).IsHomogeneous 1 := isHomogeneous_X ℝ i
  exact ⟨(by simpa only [c1HopfRadialX] using ((x 0).pow 2).add ((x 1).pow 2)),
    (by simpa only [c1HopfRadialY] using ((x 2).pow 2).add ((x 3).pow 2)),
    (by simpa only [c1HopfDotXY] using ((x 0).mul (x 2)).add ((x 1).mul (x 3))),
    (by simpa only [c1HopfAngularJ] using ((x 0).mul (x 3)).sub ((x 1).mul (x 2)))⟩

/-- Uniform algebraic conversion to either quartic representative. The
additional generator is `-(c/2)|x|²(x·y)` in the elastic representative. -/
theorem c1_hopf_standard_quartic_homological (elastic : Bool) (ω : ℝ)
    {R : C1Poly} (hR : R.IsHomogeneous 4) (hrot : c1HopfRotationD ℝ R = 0) :
    ∃ a b c : ℝ, ∃ G : C1Poly, G.IsHomogeneous 4 ∧
      a = eval (![1,0,0,0] : C1Phase) R ∧
      c1Homological (c1HopfNormalizedMatrix ω) G = R - c1HopfStandardQuartic elastic a b c := by
  obtain ⟨a,b,c,S,hSh,hSrot,ha,hSk⟩ := c1_hopf_resonant_standard_quartic hR hrot
  cases elastic
  · refine ⟨a,b,c,S,hSh,ha,?_⟩
    simpa [c1_hopf_normalized_lie_derivative,hSrot,c1HopfStandardQuartic] using hSk
  · let U := C (c/2)*(c1HopfRadialX*c1HopfDotXY)
    obtain ⟨hx,hy,hd,hj⟩ := hopf_quad_hom
    have hu : U.IsHomogeneous 4 :=
      (isHomogeneous_C (σ := Fin 4) (c/2)).mul (hx.mul hd)
    obtain ⟨rx,ry,rd,rj⟩ := c1_hopf_quadratic_invariants_rotation
    obtain ⟨kx,ky,kd,kj⟩ := c1_hopf_quadratic_invariants_kinetic
    have huR : c1HopfRotationD ℝ U = 0 := by
      simp [U,Derivation.leibniz,derivation_C,smul_eq_mul,rx,rd]
    have huK : c1HopfKineticD ℝ U =
        C (3*c/2)*c1HopfRadialX*c1HopfRadialY - C c*c1HopfAngularJ^2 := by
      simp only [U,Derivation.leibniz,derivation_C,smul_eq_mul,kx,kd,mul_zero,add_zero]
      have hr := c1_hopf_invariant_relation
      have h1 : (C (3*c/2) : C1Poly) = 3*C (c/2) := by
        rw [← map_ofNat C,←map_mul]
        congr 1
        ring
      have h2 : (C c : C1Poly) = 2*C (c/2) := by
        rw [← map_ofNat C,←map_mul]
        congr 1
        ring
      rw [h1,h2]
      linear_combination -2*C (c/2)*hr
    refine ⟨a,b,c,S-U,hSh.sub hu,ha,?_⟩
    rw [c1_hopf_normalized_lie_derivative,map_sub,map_sub,hSrot,huR,sub_self,smul_zero,
      zero_add,hSk,huK]
    simp only [c1HopfStandardQuartic,ite_true]
    ring

/-- Coordinate formula for the retained quartic in both representatives. -/
theorem c1_hopf_standard_quartic_eval (elastic : Bool) (a b c : ℝ) (z : C1Phase) :
    eval z (c1HopfStandardQuartic elastic a b c) =
      let r := z 0 ^ 2 + z 1 ^ 2
      let p := z 2 ^ 2 + z 3 ^ 2
      let j := z 0*z 3 - z 1*z 2
      a*r^2 + b*r*j + if elastic then (3*c/2)*r*p else c*j^2 := by
  cases elastic <;> simp [c1HopfStandardQuartic,c1HopfRadialX,c1HopfRadialY,c1HopfAngularJ]

/-- The actual C1 Hamiltonian in either exact three-monomial quartic
representative. This final analytic symplectic correction does not
reintroduce quintic terms: the uniform remainder remains of order six.
The flow equality concerns the full Hamiltonian, not its truncation. -/
theorem c1_hopf_physical_analytic_standard_normal_form (elastic : Bool) :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let s := c1ReducedTrace k l / 2
      0 < s ∧ ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) = c1SectionTwoForm m u v) ∧
        (∃ f : OpenPartialHomeomorph C1Phase C1Phase,
          (f : C1Phase → C1Phase) = Θ ∧ 0 ∈ f.source ∧ f 0 = 0 ∧
            AnalyticAt ℝ f.symm 0) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm m (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          (let T := Θ ∘ L
           ∀ᶠ x in 𝓝 (0 : C1Phase),
             fderiv ℝ T x (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) x) =
               c1SectionField m k l (T x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            C1ScalarOrder (fun x => c1SectionEnergy m k l (Θ (L x)) -
              (c + c1HopfNormalQuadratic (Real.sqrt s) x +
                eval x (c1HopfStandardQuartic elastic a b d))) 6 := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLquad,hLd,_,
    c,a₄,hpos,R,hR,hrot,hRad,hrem⟩ := c1_hopf_physical_analytic_quintic_normal_form_data
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let H := c1EnergyHomogeneous m k l 2
  let E := c1SectionEnergy m k l ∘ Θ
  obtain ⟨a,b,d,G,hG,ha,halg⟩ := c1_hopf_standard_quartic_homological elastic (Real.sqrt s) hR hrot
  let P := c1HopfStandardQuartic elastic a b d
  let Q := c1HopfLinearPullback L.symm.toLinearMap R
  let R' := c1HopfLinearPullback L.symm.toLinearMap P
  let F := c1HopfLinearPullback L.symm.toLinearMap G
  have hpos' : 0 < a := by
    rw [ha,hRad 1 0]
    simpa using hpos
  have hH : H.IsHomogeneous 2 := c1_energy_component_homogeneous m k l 2
  have hQ : Q.IsHomogeneous 4 := c1_hopf_linear_pullback_homogeneous _ hR
  have hFh : F.IsHomogeneous 4 := c1_hopf_linear_pullback_homogeneous _ hG
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hmc := c1_hopf_physical_circulation_bracket hk hwin hF
  have hm : m+3 ≠ 0 := by dsimp [m]; linarith only [hmc.1]
  have hm₀ : m ≠ 0 := by dsimp [m]; linarith only [hmc.2]
  have hQR : c1HopfLinearPullback L.toLinearMap Q = R := by
    apply IsHomogeneous.funext (c1_hopf_linear_pullback_homogeneous _ hQ) hR
    intro x
    unfold Q
    rw [c1_hopf_linear_pullback_eval,c1_hopf_linear_pullback_eval]
    exact congrArg (fun z => eval z R) (L.symm_apply_apply x)
  have hb : c1Bracket m F H = Q-R' := by
    rw [← c1_homological_eq_bracket hz hm hm₀]
    exact c1_hopf_homological_split_back L hLd hQ hG (by simpa only [hQR] using halg)
  have pull_order (T : C1Phase →L[ℝ] C1Phase) :
      (fun x : C1Phase => ‖T x‖ ^ 6) =O[𝓝 0] fun x => ‖x‖ ^ 6 := by
    have hT : C1Order T 1 :=
      isBigO_iff.mpr ⟨‖T‖, Eventually.of_forall fun x => by simpa using T.le_opNorm x⟩
    simpa only [pow_one,Pi.pow_apply] using (isBigO_norm_left.mpr hT).pow 6
  have ht (T : C1Phase →L[ℝ] C1Phase) :
      Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' 0 0 (map_zero T)
  let U := L.symm.toLinearMap.toContinuousLinearMap
  have hin : C1ScalarOrder (fun x => E x - (c + eval x H + eval x Q)) 6 := by
    refine ((hrem.comp_tendsto (ht U)).trans (pull_order U)).congr'
      (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    change c1SectionEnergy m k l (Θ (L (L.symm x))) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) (L.symm x) + eval (L.symm x) R) =
      E x - (c + eval x H + eval x Q)
    have he : eval x Q = eval (L.symm x) R :=
      c1_hopf_linear_pullback_eval L.symm.toLinearMap R x
    rw [←hLquad (L.symm x),L.apply_symm_apply,he]
    rfl
  obtain ⟨Ψ,hΨ0,hΨa,hΨd,hΨs,hout⟩ :=
    c1_analytic_quartic_replace_order_six hFh hH hQ hm hm₀ hb E hin
  obtain ⟨hz0,hza,hzd,hzs⟩ := c1_symplectic_analytic_comp hΘ0 hΨ0 hΘa hΨa hΘd hΨd hΘs hΨs
  have hFlow := c1_exact_canonical_field_transport_near hm hm₀ hz hz0 hza hzs L hLsym
  have hchart := c1_analytic_unit_derivative_local_chart hz0 hza hzd
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ ∘ Ψ,hz0,hza,hzd,hzs,hchart,L,hLsym,hLd,hFlow,c,a,b,d,hpos',?_⟩
  let V := L.toLinearMap.toContinuousLinearMap
  refine ((hout.comp_tendsto (ht V)).trans (pull_order V)).congr'
    (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change E (Ψ (L x)) - (c + eval (L x) H + eval (L x) R') =
    c1SectionEnergy m k l (Θ (Ψ (L x))) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) x + eval x P)
  have he : eval (L x) R' = eval x P := by
    unfold R'
    rw [c1_hopf_linear_pullback_eval]
    exact congrArg (fun z => eval z P) (L.symm_apply_apply x)
  rw [hLquad x,he]
  rfl

end
end KiteDynamics
