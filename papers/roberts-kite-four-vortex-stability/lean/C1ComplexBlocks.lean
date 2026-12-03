module

public import C1FiniteLift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import C1QuarticInstability
public import C1PhysicalSpectrum
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

open Filter Metric Set Topology

namespace KiteDynamics

/-- In complex scalar coordinates the exact real-time evolution has the
usual exponential solution, not just a formal matrix power series. -/
theorem complex_scalar_flow_deriv (α x : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ)*α)*x)
      (α*(Complex.exp ((t : ℂ)*α)*x)) t := by
  have h₁ := (hasDerivAt_id' (t : ℂ)).mul_const α
  have h₂ := ((Complex.hasDerivAt_exp ((t : ℂ)*α)).comp (t : ℂ) h₁).mul_const x
  have h₃ := h₂.comp_ofReal
  simpa [mul_assoc, mul_comm, mul_left_comm, Function.comp_def] using h₃

/-- Conjugacy of the generator to two complex scalar multipliers
conjugates the full positive-time map to their scalar exponentials. -/
theorem complex_block_flow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] ℂ × ℂ) (A : X →L[ℝ] X) (α β : ℂ)
    (hgen : ∀ x, e (A x) = (α*(e x).1, β*(e x).2))
    {T : ℝ} (hT : 0 ≤ T) (p : ℂ × ℂ) :
    e (NormedSpace.exp (T • A) (e.symm p)) =
      (Complex.exp ((T : ℂ)*α)*p.1, Complex.exp ((T : ℂ)*β)*p.2) := by
  let D := (ContinuousLinearMap.mul ℝ ℂ α).prodMap (ContinuousLinearMap.mul ℝ ℂ β)
  let f := fun t : ℝ => e (NormedSpace.exp (t • A) (e.symm p))
  let g := fun t : ℝ =>
    (Complex.exp ((t : ℂ)*α)*p.1, Complex.exp ((t : ℂ)*β)*p.2)
  have hf (t : ℝ) : HasDerivAt f (D (f t)) t := by
    have hA := hasDerivAt_exp_smul_const' A t
    have hx : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) (e.symm p))
        (A (NormedSpace.exp (t • A) (e.symm p))) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ X (e.symm p)).hasFDerivAt.comp_hasDerivAt t hA
    have he := (e : X →L[ℝ] ℂ × ℂ).hasFDerivAt.comp_hasDerivAt t hx
    simpa [f,D,hgen,Function.comp_def,Prod.map,ContinuousLinearMap.mul_apply'] using he
  have hg (t : ℝ) : HasDerivAt g (D (g t)) t := by
    simpa [g,D,Prod.map,ContinuousLinearMap.mul_apply'] using
      (complex_scalar_flow_deriv α p.1 t).prodMk (complex_scalar_flow_deriv β p.2 t)
  have h0 : f 0 = g 0 := by simp [f,g]
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => D) (s := fun _ => Set.univ) (K := ‖D‖₊)
    (f := f) (g := g) (a := 0) (b := T)
    (fun _ _ => D.lipschitzWith.lipschitzOnWith)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt) (fun _ _ => mem_univ _) h0
  exact heq ⟨hT,le_rfl⟩

/-- Two complex scalar blocks with a strictly largest positive real part
supply the real norm estimates used by the nonlinear escape theorem. -/
theorem complex_blocks_exp_certificate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] ℂ × ℂ) (A : X →L[ℝ] X) (α β : ℂ)
    (hα : 0 < α.re) (hβ : β.re < α.re)
    (hgen : ∀ x, e (A x) = (α*(e x).1, β*(e x).2))
    (T : ℝ) (hT : 0 < T) :
    ∃ (B C : ℂ →L[ℝ] ℂ) (a b : ℝ),
      1 < a ∧ 0 ≤ b ∧ b < a ∧ (∀ x, a * ‖x‖ ≤ ‖B x‖) ∧ (∀ y, ‖C y‖ ≤ b * ‖y‖) ∧
      (e : X →L[ℝ] ℂ × ℂ).comp
        ((NormedSpace.exp (T • A)).comp (e.symm : ℂ × ℂ →L[ℝ] X)) = B.prodMap C := by
  refine ⟨ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((T:ℂ)*α)),
    ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((T:ℂ)*β)),
    Real.exp (T*α.re),Real.exp (T*β.re),
    Real.one_lt_exp_iff.mpr (mul_pos hT hα),Real.exp_nonneg _,
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hβ hT),?_,?_,?_⟩
  · intro x
    simp [ContinuousLinearMap.mul_apply',Complex.norm_exp,Complex.mul_re]
  · intro y
    simp [ContinuousLinearMap.mul_apply',Complex.norm_exp,Complex.mul_re]
  · apply ContinuousLinearMap.ext
    intro p
    simpa [ContinuousLinearMap.mul_apply',Prod.map] using complex_block_flow e A α β hgen hT.le p

/-- A complex-coordinate decomposition of the real section suffices for
genuine orbital instability, with no additional analytic assumptions. -/
theorem c1_orbital_instability_of_complex_coordinates {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω)
    (e : (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ) (α β : ℂ)
    (hα : 0 < α.re) (hβ : β.re < α.re)
    (hgen : ∀ x, e (fderiv ℝ (c1SectionField m k l) 0 x) = (α*(e x).1,β*(e x).2)) :
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ :=
  c1_orbital_instability_of_exp_blocks hm hz hrot e (u := (1 : ℂ)) one_ne_zero
    (complex_blocks_exp_certificate e _ α β hα hβ hgen)


open Matrix
open scoped BigOperators ComplexConjugate

/-- The two complex eigenvectors and their conjugates give four independent
complex vectors; taking real parts then yields an injective real chart. -/
theorem real_matrix_of_complex_pairs
    (M : Matrix (Fin 4) (Fin 4) ℝ) (α β : ℂ)
    (hα : (0:ℝ) < α.re) (hβ : β.re < 0)
    (hαi : α.im ≠ 0) (hβi : β.im ≠ 0)
    (hαr : (M.charpoly.map Complex.ofRealHom).IsRoot α)
    (hβr : (M.charpoly.map Complex.ofRealHom).IsRoot β) :
    ∃ e : (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ,
      ∀ x, e (M *ᵥ x) = (α*(e x).1,β*(e x).2) := by
  let C := M.map Complex.ofRealHom
  let L : Module.End ℂ (Fin 4 → ℂ) := C.toLin'
  have hchar : L.charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [show L = C.toLin' from rfl, Matrix.charpoly_toLin', Matrix.charpoly_map]
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly L α).2 (by rwa [hchar]) |>.exists_hasEigenvector
  obtain ⟨w,hw⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly L β).2 (by rwa [hchar]) |>.exists_hasEigenvector
  let cj : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun z i => conj (z i)
  have hvec {a : ℂ} {x : Fin 4 → ℂ} (hx : L.HasEigenvector a x) : C *ᵥ x = a • x :=
    Module.End.mem_eigenspace_iff.mp hx.1
  have hcj {a : ℂ} {x : Fin 4 → ℂ} (hx : L.HasEigenvector a x) :
      L.HasEigenvector (conj a) (cj x) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change C *ᵥ cj x = conj a • cj x
      funext i
      have h := congrArg (fun y : Fin 4 → ℂ => conj (y i)) (hvec hx)
      simpa [C,cj,Matrix.mulVec,dotProduct] using h
    · intro he
      apply hx.2
      funext i
      have h := congrArg (fun y : Fin 4 → ℂ => conj (y i)) he
      simpa [cj] using h
  let ρ : Fin 4 → ℂ := ![α,conj α,β,conj β]
  let b : Fin 4 → (Fin 4 → ℂ) := ![v,cj v,w,cj w]
  have hρ : Function.Injective ρ := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [ρ] at h ⊢ <;>
      first
      | have h' := congrArg Complex.re h
        try simp at h'
        linarith only [h',hα,hβ]
      | have h' := congrArg Complex.im h
        simp at h'
        exfalso
        first
        | exact hαi (by linarith only [h'])
        | exact hβi (by linarith only [h'])
  have hind : LinearIndependent ℂ b := L.eigenvectors_linearIndependent' ρ hρ b (by
    intro j
    fin_cases j
    · exact hv
    · exact hcj hv
    · exact hw
    · exact hcj hw)
  let P : ℂ × ℂ →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p i => (p.1*v i + p.2*w i).re
      map_add' := by
        intro p q
        funext i
        change ((p.1 + q.1)*v i + (p.2 + q.2)*w i).re =
          (p.1*v i + p.2*w i).re + (q.1*v i + q.2*w i).re
        simp only [add_mul,Complex.add_re]
        ring
      map_smul' := by
        intro a p
        funext i
        change (((a:ℂ)*p.1)*v i + ((a:ℂ)*p.2)*w i).re =
          a * (p.1*v i + p.2*w i).re
        rw [mul_assoc, mul_assoc, ← mul_add]
        simp [Complex.mul_re] }
  have hP : Function.Injective P := by
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
      intro p hp
      have hp' (i : Fin 4) : (p.1*v i + p.2*w i).re = 0 :=
        congrFun hp i
      let coeff : Fin 4 → ℂ := ![p.1,conj p.1,p.2,conj p.2]
      have hz : ∑ j, coeff j • b j = 0 := by
        funext i
        simp only [Fin.sum_univ_four,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
        change p.1*v i + conj p.1*conj (v i) + p.2*w i + conj p.2*conj (w i) = 0
        apply Complex.ext
        · simp only [← map_mul,Complex.add_re,Complex.conj_re,Complex.zero_re]
          linarith only [hp' i,Complex.add_re (p.1*v i) (p.2*w i)]
        · simp only [← map_mul,Complex.add_im,Complex.conj_im,Complex.zero_im]
          ring
      have he := (Fintype.linearIndependent_iff.mp hind) coeff hz
      exact Prod.ext (he 0) (he 2)))
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  let E := (P.linearEquivOfInjective hP hdim).toContinuousLinearEquiv
  have hE (p : ℂ × ℂ) : M *ᵥ E p = E (α*p.1, β*p.2) := by
    funext i
    change ∑ j, M i j * (p.1*v j + p.2*w j).re =
      ((α*p.1)*v i + (β*p.2)*w i).re
    have hv' : ∑ j, (M i j : ℂ)*v j = α*v i := congrFun (hvec hv) i
    have hw' : ∑ j, (M i j : ℂ)*w j = β*w i := congrFun (hvec hw) i
    have hsum : ∑ j, (M i j : ℂ)*(p.1*v j + p.2*w j) =
        (α*p.1)*v i + (β*p.2)*w i := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [show (∑ j, (M i j : ℂ)*(p.1*v j)) = p.1*(∑ j, (M i j : ℂ)*v j) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring,
        show (∑ j, (M i j : ℂ)*(p.2*w j)) = p.2*(∑ j, (M i j : ℂ)*w j) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring,
        hv',hw']
      ring
    have hr (g : Fin 4 → ℂ) : (∑ j, g j).re = ∑ j, (g j).re :=
      map_sum Complex.reLm g Finset.univ
    simpa [hr,Complex.mul_re] using congrArg Complex.re hsum
  refine ⟨E.symm,?_⟩
  intro x
  have h := congrArg E.symm (hE (E.symm x))
  simpa using h


/-- Negative squared-eigenvalue discriminant supplies an unstable and a
stable nonreal root, with both conjugates distinct. -/
theorem even_quartic_complex_pair {T D : ℝ} (hd : T^2-4*D < 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hm : M.charpoly = Polynomial.X^4 + Polynomial.C T*Polynomial.X^2 + Polynomial.C D) :
    ∃ e : (Fin 4 → ℝ) ≃L[ℝ] ℂ × ℂ, ∃ α β : ℂ,
      0 < α.re ∧ β.re < 0 ∧ ∀ x, e (M *ᵥ x) = (α*(e x).1,β*(e x).2) := by
  obtain ⟨z,hzr,hz⟩ := even_quartic_right_half_plane (Or.inr hd)
  have hzi : z.im ≠ 0 := by
    intro h0
    have he : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [h0]
    rw [he] at hz
    have hreal : z.re^4+T*z.re^2+D = 0 := by exact_mod_cast hz
    nlinarith only [hd,hreal,sq_nonneg (2*z.re^2+T)]
  have hzneg : (-z)^4+(T:ℂ)*(-z)^2+(D:ℂ) = 0 := by
    calc
      _ = z^4+(T:ℂ)*z^2+(D:ℂ) := by ring
      _ = 0 := hz
  have hroot (x : ℂ) (hx : x^4+(T:ℂ)*x^2+(D:ℂ)=0) :
      (M.charpoly.map Complex.ofRealHom).IsRoot x := by
    rw [hm]
    simpa [Polynomial.IsRoot] using hx
  have hnr : (-z).re < 0 := by simpa using neg_neg_of_pos hzr
  have hni : (-z).im ≠ 0 := by simpa using neg_ne_zero.mpr hzi
  obtain ⟨e,he⟩ := real_matrix_of_complex_pairs M z (-z) hzr hnr hzi hni
    (hroot z hz) (hroot (-z) hzneg)
  exact ⟨e,z,-z,hzr,hnr,he⟩

/-- The actual section Fréchet derivative acts by the certified real
matrix on all displacement vectors, not only on coordinate vectors. -/
theorem c1_section_fderiv_mulVec {k l : ℝ} (hz : CollisionFree (kite k l))
    (x : Fin 4 → ℝ) :
    fderiv ℝ (c1SectionField (kiteCirculation k l) k l) 0 x =
      c1PhysicalMatrix k l *ᵥ x := by
  let A := fderiv ℝ (c1SectionField (kiteCirculation k l) k l) 0
  let M : Matrix (Fin 4) (Fin 4) ℝ := c1PhysicalMatrix k l
  have he : A.toLinearMap = M.mulVecLin := by
    apply (Pi.basisFun ℝ (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    funext i
    have hb : (Pi.single j (1:ℝ)) = c1Basis j := by
      funext s
      by_cases hs : s = j
      · subst s; simp [c1Basis]
      · simp [c1Basis,Ne.symm hs]
    change A (Pi.single j 1) i = (M *ᵥ Pi.single j 1) i
    rw [Matrix.mulVec_single_one,Matrix.col_apply,hb]
    exact c1_section_fderiv_matrix hz i j
  exact LinearMap.congr_fun he x

/-- Every rotating kite in the bounded C1 chart with negative quartic
discriminant is nonlinearly orbitally unstable for the actual equations. -/
theorem c1_bounded_orbital_escape_of_neg_discr {k l : ℝ}
    (hk : k ∈ c1K) (hl : l ∈ c1L) (hF : kiteCurve k l = 0)
    (hd : c1ReducedTrace k l ^ 2 - 4*c1ReducedDet k l < 0) :
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations (kiteCirculation k l)) z t ∧
        centeredAngularImpulse (fourCirculations (kiteCirculation k l)) (z t) =
          centeredAngularImpulse (fourCirculations (kiteCirculation k l)) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  obtain ⟨hsep,hp,hω⟩ := c1_rotation_nonzero hk hl
  have hk1 : (3/2:ℝ) ≤ k := hk.1
  have hk2 : k ≤ 2 := hk.2
  have hl1 : (1:ℝ) ≤ l := by linarith [hl.1]
  have hl2 : l ≤ 5/4 := by linarith [hl.2]
  have hk0 : 0 ≤ k := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hdiv : (0:ℝ) < 2*(1+k^2)*(k^2+2*k*l-1) := by positivity
  have hcir : kiteCirculation k l + 3 ≠ 0 := by
    apply ne_of_gt
    have hraw : k*(k+l)*(k^2-3)*(l^2+1)/(2*(1+k^2)*(k^2+2*k*l-1)) < 3 := by
      apply (div_lt_iff₀ hdiv).mpr
      have hkq : k^2 ≤ 4 := by nlinarith only [mul_nonneg hk0 (sub_nonneg.mpr hk2),hk2]
      have hLP : 3 ≤ k^2+2*k*l-1 := by
        have hkl : (3/2:ℝ)*1 ≤ k*l := by gcongr
        have hkq' : (3/2:ℝ)^2 ≤ k^2 := by gcongr
        linarith only [hkl,hkq']
      have hden : 6 ≤ 2*(1+k^2)*(k^2+2*k*l-1) := by
        calc
          (6:ℝ) = 2*1*3 := by norm_num
          _ ≤ _ := by gcongr; nlinarith only [sq_nonneg k]
      have hupper : k*(k+l)*(k^2-3)*(l^2+1) ≤ 17 := by
        by_cases h : 0 ≤ k^2-3
        · calc
            _ ≤ (2:ℝ)*(2+5/4)*1*((5/4)^2+1) := by gcongr; linarith only [hkq]
            _ ≤ _ := by norm_num
        · have ht := mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk0 hsep.le) (le_of_not_ge h))
            (by positivity : 0 ≤ l^2+1)
          linarith only [ht]
      linarith only [hupper,hden]
    unfold kiteCirculation
    rw [neg_mul,neg_mul,neg_mul,neg_div]
    linarith only [hraw]
  have hz := kite_collisionFree hsep.ne'
  obtain ⟨e,α,β,hα,hβ,he⟩ := even_quartic_complex_pair hd (c1_physical_charpoly hk hl)
  exact c1_orbital_instability_of_complex_coordinates hcir hz
    (rotatingKiteCurveRotatesAt hF hsep.ne' hp.ne' hω.ne') e α β hα (hβ.trans hα)
    (fun x => by rw [c1_section_fderiv_mulVec hz]; exact he x)


/-- The same conclusion holds for every point of the reciprocal chart
whose quartic certificate uses a strictly negative discriminant. -/
theorem c1_reciprocal_orbital_escape_of_neg_discr {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) (hd : (c1RegularBlocks t l).discriminant < 0) :
    let k := 1/t
    let m := kiteCirculation k l
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  dsimp only
  have hk : 0 < 1/t := one_div_pos.mpr ht0
  have hl' : 0 < l := by linarith
  have hz := kite_collisionFree (add_pos hk hl').ne'
  have hc := (reciprocalCirculation_range ht0 ht1 hl hroot).1
  rw [reciprocalCirculation_eq ht0.ne'] at hc
  have hm : kiteCirculation (1/t) l + 3 ≠ 0 := by linarith only [hc]
  rw [c1_mixed_discriminant] at hd
  obtain ⟨e,α,β,hα,hβ,he⟩ := even_quartic_complex_pair hd
    (c1_reciprocal_quartic ht0 ht1 hl hroot)
  exact c1_orbital_instability_of_complex_coordinates hm hz
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot) e α β hα (hβ.trans hα)
    (fun x => by rw [c1_section_fderiv_mulVec hz]; exact he x)

end KiteDynamics
