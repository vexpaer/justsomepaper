module

public import C1ComplexBlocks
public import C1ReciprocalSigns

@[expose] public noncomputable section

open Filter Metric Set Topology Matrix
open scoped BigOperators ComplexConjugate

namespace KiteDynamics

/-- A positive real pair and a pure imaginary pair give a real eigenline,
a contracting eigenline and a rotating plane. -/
theorem real_matrix_of_mixed_pairs
    (M : Matrix (Fin 4) (Fin 4) ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : M.charpoly.IsRoot a) (hv : M.charpoly.IsRoot (-a))
    (hw : (M.charpoly.map Complex.ofRealHom).IsRoot (b * Complex.I)) :
    ∃ e : (Fin 4 → ℝ) ≃L[ℝ] ℝ × (ℝ × ℂ),
      ∀ x, e (M *ᵥ x) = (a*(e x).1,-a*(e x).2.1,(b*Complex.I)*(e x).2.2) := by
  let C := M.map Complex.ofRealHom
  let L : Module.End ℂ (Fin 4 → ℂ) := C.toLin'
  have hchar : L.charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [show L = C.toLin' from rfl, Matrix.charpoly_toLin', Matrix.charpoly_map]
  have hreal {r : ℝ} (h : M.charpoly.IsRoot r) :
      ∃ v : Fin 4 → ℝ, M *ᵥ v = r • v ∧ v ≠ 0 := by
    obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly M.toLin' r).2
      (by rwa [Matrix.charpoly_toLin']) |>.exists_hasEigenvector
    exact ⟨v,Module.End.mem_eigenspace_iff.mp hv.1,hv.2⟩
  obtain ⟨u,hu',hu0⟩ := hreal hu
  obtain ⟨v,hv',hv0⟩ := hreal hv
  let lift : (Fin 4 → ℝ) → (Fin 4 → ℂ) := fun z i => (z i : ℂ)
  have hlift {r : ℝ} {x : Fin 4 → ℝ} (hx : M *ᵥ x = r • x) (h0 : x ≠ 0) :
      L.HasEigenvector (r : ℂ) (lift x) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change C *ᵥ lift x = (r : ℂ) • lift x
      funext i
      have h : ∑ j, M i j * x j = r * x i := congrFun hx i
      simpa [C,lift,Matrix.mulVec,dotProduct] using congrArg Complex.ofReal h
    · intro hz
      apply h0
      funext i
      simpa [lift] using congrArg (fun z : Fin 4 → ℂ => (z i).re) hz
  let β : ℂ := b * Complex.I
  obtain ⟨w,hw'⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly L β).2
    (by rwa [hchar]) |>.exists_hasEigenvector
  let cj : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun z i => conj (z i)
  have hvec {r : ℂ} {x : Fin 4 → ℂ} (hx : L.HasEigenvector r x) : C *ᵥ x = r • x :=
    Module.End.mem_eigenspace_iff.mp hx.1
  have hcj : L.HasEigenvector (conj β) (cj w) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change C *ᵥ cj w = conj β • cj w
      funext i
      have h := congrArg (fun y : Fin 4 → ℂ => conj (y i)) (hvec hw')
      simpa [C,cj,Matrix.mulVec,dotProduct] using h
    · intro he
      apply hw'.2
      funext i
      have h := congrArg (fun y : Fin 4 → ℂ => conj (y i)) he
      simpa [cj] using h
  let ρ : Fin 4 → ℂ := ![(a:ℂ),((-a:ℝ):ℂ),β,conj β]
  let basis : Fin 4 → (Fin 4 → ℂ) := ![lift u,lift v,w,cj w]
  have hρ : Function.Injective ρ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [ρ] at h ⊢ <;>
      first
      | have h' := congrArg Complex.re h
        simp [β,Complex.mul_re] at h'
        linarith only [h',ha]
      | have h' := congrArg Complex.im h
        simp [β,Complex.mul_im] at h'
        linarith only [h',hb]
  have hind : LinearIndependent ℂ basis := L.eigenvectors_linearIndependent' ρ hρ basis (by
    intro j
    fin_cases j
    · exact hlift hu' hu0
    · exact hlift hv' hv0
    · exact hw'
    · exact hcj)
  let P : ℝ × (ℝ × ℂ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p i => p.1*u i + p.2.1*v i + (p.2.2*w i).re
      map_add' := by
        intro p q
        funext i
        change (p.1 + q.1)*u i + (p.2.1 + q.2.1)*v i + ((p.2.2 + q.2.2)*w i).re =
          p.1*u i + p.2.1*v i + (p.2.2*w i).re +
          (q.1*u i + q.2.1*v i + (q.2.2*w i).re)
        simp only [add_mul,Complex.add_re]
        ring
      map_smul' := by
        intro r p
        funext i
        change (r*p.1)*u i + (r*p.2.1)*v i + (((r:ℂ)*p.2.2)*w i).re =
          r * (p.1*u i + p.2.1*v i + (p.2.2*w i).re)
        rw [mul_assoc (r:ℂ) p.2.2 (w i)]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring }
  have hP : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro p hp
    have hp' (i : Fin 4) : p.1*u i + p.2.1*v i + (p.2.2*w i).re = 0 := congrFun hp i
    let coeff : Fin 4 → ℂ := ![(2*(p.1:ℂ)),(2*(p.2.1:ℂ)),p.2.2,conj p.2.2]
    have hz : ∑ j, coeff j • basis j = 0 := by
      funext i
      simp only [Fin.sum_univ_four,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      change (2*(p.1:ℂ))*(u i:ℂ) + (2*(p.2.1:ℂ))*(v i:ℂ) +
        p.2.2*w i + conj p.2.2*conj (w i) = 0
      rw [← map_mul]
      apply Complex.ext
      · simp [Complex.mul_re,Complex.add_re] at *
        linarith only [hp' i]
      · simp [Complex.mul_im,Complex.add_im]
        ring
    have he := (Fintype.linearIndependent_iff.mp hind) coeff hz
    have h0 := congrArg Complex.re (he 0)
    have h1 := congrArg Complex.re (he 1)
    exact Prod.ext (by simpa [coeff,Complex.mul_re] using h0)
      (Prod.ext (by simpa [coeff,Complex.mul_re] using h1) (he 2))
  have hdim : Module.finrank ℝ (ℝ × (ℝ × ℂ)) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  let E := (P.linearEquivOfInjective hP hdim).toContinuousLinearEquiv
  have hE (p : ℝ × (ℝ × ℂ)) : M *ᵥ E p = E (a*p.1,-a*p.2.1,β*p.2.2) := by
    funext i
    change ∑ j, M i j * (p.1*u j + p.2.1*v j + (p.2.2*w j).re) =
      (a*p.1)*u i + (-a*p.2.1)*v i + ((β*p.2.2)*w i).re
    have hu'' : ∑ j, M i j*u j = a*u i := congrFun hu' i
    have hv'' : ∑ j, M i j*v j = -a*v i := congrFun hv' i
    have hw'' : ∑ j, (M i j : ℂ)*w j = β*w i := congrFun (hvec hw') i
    have hr (g : Fin 4 → ℂ) : (∑ j, g j).re = ∑ j, (g j).re :=
      map_sum Complex.reLm g Finset.univ
    have hlast : (∑ j, M i j * (p.2.2*w j).re) = ((β*p.2.2)*w i).re := by
      have hsum : (∑ j, (M i j : ℂ)*(p.2.2*w j)) = (β*p.2.2)*w i := by
        rw [show (∑ j, (M i j : ℂ)*(p.2.2*w j)) = p.2.2*(∑ j, (M i j : ℂ)*w j) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring,hw'']
        ring
      simpa [hr,Complex.mul_re] using congrArg Complex.re hsum
    simp only [mul_add,Finset.sum_add_distrib]
    rw [show (∑ j, M i j*(p.1*u j)) = p.1*(∑ j, M i j*u j) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring,
        show (∑ j, M i j*(p.2.1*v j)) = p.2.1*(∑ j, M i j*v j) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring,
        hu'',hv'',hlast]
    ring
  refine ⟨E.symm,?_⟩
  intro x
  simpa [β] using congrArg E.symm (hE (E.symm x))

/-- A negative constant coefficient forces one positive and one negative
squared eigenvalue, irrespective of the trace coefficient. -/
theorem even_quartic_mixed_pair {T D : ℝ} (hd : D < 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hm : M.charpoly = Polynomial.X^4 + Polynomial.C T*Polynomial.X^2 + Polynomial.C D) :
    ∃ e : (Fin 4 → ℝ) ≃L[ℝ] ℝ × (ℝ × ℂ), ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x, e (M *ᵥ x) = (a*(e x).1,-a*(e x).2.1,(b*Complex.I)*(e x).2.2) := by
  let s := Real.sqrt (T^2-4*D)
  have hs : s^2 = T^2-4*D := Real.sq_sqrt (by nlinarith only [hd,sq_nonneg T])
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  let u := (-T+s)/2
  let v := (-T-s)/2
  have hu : 0 < u := by
    dsimp [u]
    by_contra! h
    have hh : 0 ≤ (T-s)*(T+s) := mul_nonneg (by linarith only [h]) (by linarith only [h,hsn])
    nlinarith only [hh,hs,hd]
  have hv : v < 0 := by
    dsimp [v]
    by_contra! h
    have hh : 0 ≤ (-T-s)*(-T+s) := mul_nonneg (by linarith only [h]) (by linarith only [h,hsn])
    nlinarith only [hh,hs,hd]
  have huq : u^2+T*u+D = 0 := by dsimp [u]; linear_combination (1/4 : ℝ)*hs
  have hvq : v^2+T*v+D = 0 := by dsimp [v]; linear_combination (1/4 : ℝ)*hs
  let a := Real.sqrt u
  let b := Real.sqrt (-v)
  have ha := Real.sqrt_pos.2 hu
  have hb := Real.sqrt_pos.2 (neg_pos.mpr hv)
  have ha2 : a^2 = u := Real.sq_sqrt hu.le
  have hb2 : b^2 = -v := Real.sq_sqrt (neg_nonneg.mpr hv.le)
  have har : M.charpoly.IsRoot a := by
    rw [hm]
    have h : a^4+T*a^2+D = 0 := by rw [show a^4 = (a^2)^2 by ring,ha2]; exact huq
    simpa [Polynomial.IsRoot] using h
  have hnr : M.charpoly.IsRoot (-a) := by
    rw [hm] at har ⊢
    simpa [Polynomial.IsRoot,show (-a)^4 = a^4 by ring] using har
  have hbr : (M.charpoly.map Complex.ofRealHom).IsRoot (b*Complex.I) := by
    rw [hm]
    have hb' : (b:ℂ)^2 = -(v:ℂ) := by exact_mod_cast hb2
    have hsq : ((b:ℂ)*Complex.I)^2 = (v:ℂ) := by
      rw [mul_pow,hb',Complex.I_sq]; ring
    have h : ((b:ℂ)*Complex.I)^4+(T:ℂ)*((b:ℂ)*Complex.I)^2+(D:ℂ) = 0 := by
      rw [show ((b:ℂ)*Complex.I)^4 = (((b:ℂ)*Complex.I)^2)^2 by ring,hsq]
      exact_mod_cast hvq
    simpa [Polynomial.IsRoot] using h
  obtain ⟨e,he⟩ := real_matrix_of_mixed_pairs M ha hb har hnr hbr
  exact ⟨e,a,b,ha,hb,he⟩


/-- The true positive-time exponential in the mixed coordinates. -/
theorem mixed_block_flow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] ℝ × (ℝ × ℂ)) (A : X →L[ℝ] X) (a : ℝ) (β : ℂ)
    (hgen : ∀ x, e (A x) = (a*(e x).1,-a*(e x).2.1,β*(e x).2.2))
    {T : ℝ} (hT : 0 ≤ T) (p : ℝ × (ℝ × ℂ)) :
    e (NormedSpace.exp (T • A) (e.symm p)) =
      (Real.exp (T*a)*p.1,Real.exp (T*(-a))*p.2.1,Complex.exp ((T:ℂ)*β)*p.2.2) := by
  let D := (ContinuousLinearMap.mul ℝ ℝ a).prodMap
    ((ContinuousLinearMap.mul ℝ ℝ (-a)).prodMap (ContinuousLinearMap.mul ℝ ℂ β))
  let f := fun t : ℝ => e (NormedSpace.exp (t • A) (e.symm p))
  let g := fun t : ℝ =>
    (Real.exp (t*a)*p.1,Real.exp (t*(-a))*p.2.1,Complex.exp ((t:ℂ)*β)*p.2.2)
  have hf (t : ℝ) : HasDerivAt f (D (f t)) t := by
    have hA := hasDerivAt_exp_smul_const' A t
    have hx : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) (e.symm p))
        (A (NormedSpace.exp (t • A) (e.symm p))) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ X (e.symm p)).hasFDerivAt.comp_hasDerivAt t hA
    have he := (e : X →L[ℝ] ℝ × (ℝ × ℂ)).hasFDerivAt.comp_hasDerivAt t hx
    simpa [f,D,hgen,Function.comp_def,Prod.map,ContinuousLinearMap.mul_apply'] using he
  have hd (c q t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (s*c)*q)
      (c*(Real.exp (t*c)*q)) t := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using ((hasDerivAt_id' t).mul_const c).exp.mul_const q
  have hg (t : ℝ) : HasDerivAt g (D (g t)) t := by
    simpa [g,D,Prod.map,ContinuousLinearMap.mul_apply'] using
      (hd a p.1 t).prodMk ((hd (-a) p.2.1 t).prodMk (complex_scalar_flow_deriv β p.2.2 t))
  have h0 : f 0 = g 0 := by simp [f,g]
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => D) (s := fun _ => Set.univ) (K := ‖D‖₊)
    (f := f) (g := g) (a := 0) (b := T)
    (fun _ _ => D.lipschitzWith.lipschitzOnWith)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).hasDerivWithinAt) (fun _ _ => mem_univ _) h0
  exact heq ⟨hT,le_rfl⟩

theorem mixed_blocks_exp_certificate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] ℝ × (ℝ × ℂ)) (A : X →L[ℝ] X) {a : ℝ} {β : ℂ}
    (ha : 0 < a) (hβ : β.re = 0)
    (hgen : ∀ x, e (A x) = (a*(e x).1,-a*(e x).2.1,β*(e x).2.2))
    (T : ℝ) (hT : 0 < T) :
    ∃ (B : ℝ →L[ℝ] ℝ) (C : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (r s : ℝ),
      1 < r ∧ 0 ≤ s ∧ s < r ∧ (∀ x, r * ‖x‖ ≤ ‖B x‖) ∧ (∀ y, ‖C y‖ ≤ s * ‖y‖) ∧
      (e : X →L[ℝ] ℝ × (ℝ × ℂ)).comp
        ((NormedSpace.exp (T • A)).comp (e.symm : (ℝ × (ℝ × ℂ)) →L[ℝ] X)) = B.prodMap C := by
  have h := Real.one_lt_exp_iff.mpr (mul_pos hT ha)
  refine ⟨ContinuousLinearMap.mul ℝ ℝ (Real.exp (T*a)),
    (ContinuousLinearMap.mul ℝ ℝ (Real.exp (T*(-a)))).prodMap
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((T:ℂ)*β))),
    Real.exp (T*a),1,h,zero_le_one,h,?_,?_,?_⟩
  · intro x
    simp [ContinuousLinearMap.mul_apply',norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  · intro y
    have he : Real.exp (T*(-a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le (neg_nonpos.mpr ha.le))
    rw [one_mul]
    change ‖(Real.exp (T*(-a))*y.1,Complex.exp ((T:ℂ)*β)*y.2)‖ ≤ ‖y‖
    have hreal : ‖Real.exp (T*(-a))‖ = Real.exp (T*(-a)) := by
      simp [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    have hc : ‖Complex.exp ((T:ℂ)*β)‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re,hβ]
    rw [Prod.norm_def,Prod.norm_def,norm_mul,norm_mul,hreal,hc,one_mul]
    exact max_le (le_trans (mul_le_of_le_one_left (norm_nonneg _) he) (le_max_left _ _)) (le_max_right _ _)
  · apply ContinuousLinearMap.ext
    intro p
    simpa [ContinuousLinearMap.mul_apply',Prod.map] using mixed_block_flow e A a β hgen hT.le p

/-- The reciprocal C1 kite is nonlinearly orbitally unstable whenever
its regular reduced quartic has a negative constant coefficient. -/
theorem c1_reciprocal_escape_of_neg_det {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) (hd : (c1RegularBlocks t l).detCoeff < 0) :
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
  obtain ⟨e,a,b,ha,_,he⟩ := even_quartic_mixed_pair hd (c1_reciprocal_quartic ht0 ht1 hl hroot)
  refine c1_orbital_instability_of_exp_blocks hm hz
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot) e (u := (1:ℝ)) one_ne_zero ?_
  exact mixed_blocks_exp_certificate e _ (β := (b:ℂ)*Complex.I) ha
    (by simp [Complex.mul_re]) (fun x => by rw [c1_section_fderiv_mulVec hz]; exact he x)

/-- A nonempty rational interval in the physical reciprocal chart is
certified to be in the mixed real–imaginary instability region. -/
theorem c1_reciprocal_neg_det_near_fifth {t l : ℝ}
    (ht : t ∈ Icc (1999/10000 : ℝ) (2001/10000)) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) : (c1RegularBlocks t l).detCoeff < 0 := by
  apply C1ReciprocalCert.neg_det_at_bracket (a := 1999/10000) (b := 2001/10000)
    (L := ⟨15956097/10000000,15958336/10000000⟩)
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by simpa using ht) hl hroot
  · norm_num
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel

end KiteDynamics
