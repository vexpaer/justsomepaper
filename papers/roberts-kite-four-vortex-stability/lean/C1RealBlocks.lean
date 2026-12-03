module

public import C1MixedBlocks

@[expose] public noncomputable section

open Filter Metric Set Topology Matrix
open scoped BigOperators

namespace KiteDynamics

/-- Four simple real eigenvalues give real coordinates with the first
eigenline separated from the remaining three. -/
theorem real_matrix_of_four_roots
    (M : Matrix (Fin 4) (Fin 4) ℝ) (ρ : Fin 4 → ℝ)
    (hinj : Function.Injective ρ) (hroot : ∀ i, M.charpoly.IsRoot (ρ i)) :
    ∃ e : (Fin 4 → ℝ) ≃L[ℝ] ℝ × (Fin 3 → ℝ),
      ∀ x, e (M *ᵥ x) = (ρ 0*(e x).1,fun j => ρ j.succ*(e x).2 j) := by
  let L : Module.End ℝ (Fin 4 → ℝ) := M.toLin'
  have hex (i : Fin 4) : ∃ v, L.HasEigenvector (ρ i) v :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly L (ρ i)).2
      (by simpa [L,Matrix.charpoly_toLin'] using hroot i) |>.exists_hasEigenvector
  choose v hv using hex
  have hind : LinearIndependent ℝ v := L.eigenvectors_linearIndependent' ρ hinj v hv
  let P : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p => ∑ j, Fin.cons (α := fun _ => ℝ) p.1 p.2 j • v j
      map_add' := by
        intro p q
        have h (j : Fin 4) : Fin.cons (α := fun _ => ℝ) (p+q).1 (p+q).2 j =
            Fin.cons (α := fun _ => ℝ) p.1 p.2 j + Fin.cons (α := fun _ => ℝ) q.1 q.2 j := by
          refine Fin.cases ?_ (fun i => ?_) j <;> simp
        simp only [h, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a p
        have h (j : Fin 4) : Fin.cons (α := fun _ => ℝ) (a • p).1 (a • p).2 j = a * Fin.cons (α := fun _ => ℝ) p.1 p.2 j := by
          refine Fin.cases ?_ (fun i => ?_) j <;> simp
        simp only [h, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hP : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro p hp
    have h := Fintype.linearIndependent_iff.mp hind (Fin.cons (α := fun _ => ℝ) p.1 p.2) hp
    exact Prod.ext (h 0) (funext fun j => h j.succ)
  have hdim : Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) = Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod]
  let E := (P.linearEquivOfInjective hP hdim).toContinuousLinearEquiv
  have hE (p : ℝ × (Fin 3 → ℝ)) : M *ᵥ E p =
      E (ρ 0*p.1,fun j => ρ j.succ*p.2 j) := by
    change L (∑ j, Fin.cons (α := fun _ => ℝ) p.1 p.2 j • v j) =
      ∑ j, Fin.cons (α := fun _ => ℝ) (ρ 0*p.1) (fun i => ρ i.succ*p.2 i) j • v j
    simp only [map_sum,map_smul, Module.End.mem_eigenspace_iff.mp (hv _).1]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [mul_comm]
  refine ⟨E.symm,?_⟩
  intro x
  simpa using congrArg E.symm (hE (E.symm x))

/-- With positive constant coefficient, negative quadratic coefficient
and positive discriminant, the even quartic has four distinct real roots. -/
theorem even_quartic_four_real {T D : ℝ} (hT : T < 0) (hD : 0 < D)
    (hδ : 0 < T^2-4*D) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hm : M.charpoly = Polynomial.X^4 + Polynomial.C T*Polynomial.X^2 + Polynomial.C D) :
    ∃ (e : (Fin 4 → ℝ) ≃L[ℝ] ℝ × (Fin 3 → ℝ)) (a b : ℝ) (g : Fin 3 → ℝ),
      0 < a ∧ b < a ∧ (∀ j, g j ≤ b) ∧
      ∀ x, e (M *ᵥ x) = (a*(e x).1,fun j => g j*(e x).2 j) := by
  let s := Real.sqrt (T^2-4*D)
  have hs : s^2 = T^2-4*D := Real.sq_sqrt hδ.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hδ
  have hsmall : s < -T := by
    by_contra! h
    have hmul : 0 ≤ (s+T)*(s-T) :=
      mul_nonneg (by linarith only [h]) (by linarith only [hs0,hT])
    nlinarith only [hs,hD,hmul]
  let y := (-T+s)/2
  let z := (-T-s)/2
  have hyz : z < y := by dsimp [z,y]; linarith only [hs0]
  have hz : 0 < z := by dsimp [z]; linarith only [hsmall]
  have hy : 0 < y := hz.trans hyz
  have hyq : y^2+T*y+D = 0 := by dsimp [y]; linear_combination (1/4 : ℝ)*hs
  have hzq : z^2+T*z+D = 0 := by dsimp [z]; linear_combination (1/4 : ℝ)*hs
  let a := Real.sqrt y
  let b := Real.sqrt z
  have ha : 0 < a := Real.sqrt_pos.2 hy
  have hb : 0 < b := Real.sqrt_pos.2 hz
  have hba : b < a := Real.sqrt_lt_sqrt hz.le hyz
  have root_of_sq {r q : ℝ} (hr : r^2 = q) (hq : q^2+T*q+D = 0) :
      M.charpoly.IsRoot r := by
    rw [hm]
    have hh : r^4+T*r^2+D = 0 := by rw [show r^4 = (r^2)^2 by ring,hr]; exact hq
    simpa [Polynomial.IsRoot] using hh
  have hA : a^2 = y := Real.sq_sqrt hy.le
  have hB : b^2 = z := Real.sq_sqrt hz.le
  let ρ : Fin 4 → ℝ := ![a,b,-b,-a]
  have hρ : Function.Injective ρ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [ρ] at h ⊢ <;> linarith only [h,ha,hb,hba]
  have hr (i : Fin 4) : M.charpoly.IsRoot (ρ i) := by
    fin_cases i
    · exact root_of_sq hA hyq
    · exact root_of_sq hB hzq
    · exact root_of_sq (by change (-b)^2 = z; simpa using hB) hzq
    · exact root_of_sq (by change (-a)^2 = y; simpa using hA) hyq
  obtain ⟨e,he⟩ := real_matrix_of_four_roots M ρ hρ hr
  refine ⟨e,a,b,fun j => ρ j.succ,ha,hba,?_,he⟩
  intro j
  fin_cases j <;> dsimp [ρ] <;> linarith only [ha,hb]

/-- The exact conjugated time map exponentiates each real multiplier. -/
theorem real_block_flow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] ℝ × (Fin 3 → ℝ)) (A : X →L[ℝ] X)
    (a : ℝ) (g : Fin 3 → ℝ)
    (hgen : ∀ x, e (A x) = (a*(e x).1,fun j => g j*(e x).2 j))
    {T : ℝ} (hT : 0 ≤ T) (p : ℝ × (Fin 3 → ℝ)) :
    e (NormedSpace.exp (T • A) (e.symm p)) =
      (Real.exp (T*a)*p.1,fun j => Real.exp (T*g j)*p.2 j) := by
  let D := (ContinuousLinearMap.mul ℝ ℝ a).prodMap
    (ContinuousLinearMap.pi fun j : Fin 3 =>
      (ContinuousLinearMap.mul ℝ ℝ (g j)).comp (ContinuousLinearMap.proj j))
  let f := fun t : ℝ => e (NormedSpace.exp (t • A) (e.symm p))
  let q := fun t : ℝ => (Real.exp (t*a)*p.1,fun j => Real.exp (t*g j)*p.2 j)
  have hf (t : ℝ) : HasDerivAt f (D (f t)) t := by
    have hx : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) (e.symm p))
        (A (NormedSpace.exp (t • A) (e.symm p))) t := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ X (e.symm p)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_exp_smul_const' A t)
    have he := (e : X →L[ℝ] ℝ × (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hx
    simpa [f,D,hgen,Function.comp_def,Prod.map,ContinuousLinearMap.mul_apply'] using he
  have hd (c w t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (s*c)*w)
      (c*(Real.exp (t*c)*w)) t := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using ((hasDerivAt_id' t).mul_const c).exp.mul_const w
  have hq (t : ℝ) : HasDerivAt q (D (q t)) t := by
    have hs : HasDerivAt (fun s : ℝ => fun j : Fin 3 => Real.exp (s*g j)*p.2 j)
        (fun j => g j*(Real.exp (t*g j)*p.2 j)) t :=
      hasDerivAt_pi.mpr (fun j => hd (g j) (p.2 j) t)
    simpa [q,D,Prod.map,ContinuousLinearMap.mul_apply'] using (hd a p.1 t).prodMk hs
  have h0 : f 0 = q 0 := by simp [f,q]
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => D) (s := fun _ => Set.univ) (K := ‖D‖₊)
    (f := f) (g := q) (a := 0) (b := T)
    (fun _ _ => D.lipschitzWith.lipschitzOnWith)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (fun t _ => (hq t).continuousAt.continuousWithinAt)
    (fun t _ => (hq t).hasDerivWithinAt) (fun _ _ => mem_univ _) h0
  exact heq ⟨hT,le_rfl⟩

theorem real_blocks_exp_certificate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : X ≃L[ℝ] ℝ × (Fin 3 → ℝ)) (A : X →L[ℝ] X)
    {a b : ℝ} {g : Fin 3 → ℝ} (ha : 0 < a) (hab : b < a) (hg : ∀ j, g j ≤ b)
    (hgen : ∀ x, e (A x) = (a*(e x).1,fun j => g j*(e x).2 j))
    (T : ℝ) (hT : 0 < T) :
    ∃ (B : ℝ →L[ℝ] ℝ) (C : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (r s : ℝ),
      1 < r ∧ 0 ≤ s ∧ s < r ∧ (∀ x, r * ‖x‖ ≤ ‖B x‖) ∧ (∀ y, ‖C y‖ ≤ s * ‖y‖) ∧
      (e : X →L[ℝ] ℝ × (Fin 3 → ℝ)).comp
        ((NormedSpace.exp (T • A)).comp (e.symm : (ℝ × (Fin 3 → ℝ)) →L[ℝ] X)) = B.prodMap C := by
  refine ⟨ContinuousLinearMap.mul ℝ ℝ (Real.exp (T*a)),
    ContinuousLinearMap.pi fun j : Fin 3 =>
      (ContinuousLinearMap.mul ℝ ℝ (Real.exp (T*g j))).comp (ContinuousLinearMap.proj j),
    Real.exp (T*a),Real.exp (T*b),Real.one_lt_exp_iff.mpr (mul_pos hT ha),
    Real.exp_nonneg _,Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hT),?_,?_,?_⟩
  · intro x
    simp [ContinuousLinearMap.mul_apply',norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  · intro y
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mpr
    intro j
    change ‖Real.exp (T*g j)*y j‖ ≤ Real.exp (T*b)*‖y‖
    calc
      _ = Real.exp (T*g j)*‖y j‖ := by simp [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (T*b)*‖y‖ :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg j) hT.le))
          (norm_le_pi_norm y j) (norm_nonneg _) (Real.exp_nonneg _)
  · apply ContinuousLinearMap.ext
    intro p
    simpa [ContinuousLinearMap.mul_apply',Prod.map] using real_block_flow e A a g hgen hT.le p

/-- The simple four-real-root part of the reciprocal C1 chart is genuinely
nonlinearly unstable on the original fixed-impulse collision-free equations. -/
theorem c1_reciprocal_escape_four_real {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hTr : (c1RegularBlocks t l).traceCoeff < 0)
    (hD : 0 < (c1RegularBlocks t l).detCoeff)
    (hδ : 0 < (c1RegularBlocks t l).discriminant) :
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
  rw [c1_mixed_discriminant] at hδ
  obtain ⟨e,a,b,g,ha,hab,hg,he⟩ := even_quartic_four_real hTr hD hδ
    (c1_reciprocal_quartic ht0 ht1 hl hroot)
  exact c1_orbital_instability_of_exp_blocks hm hz
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot) e (u := (1:ℝ)) one_ne_zero
    (real_blocks_exp_certificate e _ ha hab hg (fun x => by rw [c1_section_fderiv_mulVec hz]; exact he x))

/-- A rational interval contained strictly inside the four-real-root
regime of the physical reciprocal branch. -/
theorem c1_reciprocal_four_real_sample {t l : ℝ}
    (ht : t ∈ Icc (261999/1000000 : ℝ) (262001/1000000)) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) :
    (c1RegularBlocks t l).traceCoeff < 0 ∧ 0 < (c1RegularBlocks t l).detCoeff ∧
      0 < (c1RegularBlocks t l).discriminant := by
  apply C1ReciprocalCert.four_real_signs_at_bracket
    (a := 261999/1000000) (b := 262001/1000000)
    (L := ⟨1523443804/1000000000,1523446200/1000000000⟩)
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by simpa using ht) hl hroot
  · norm_num
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The existing reciprocal instability sign certificate suffices for
nonlinear escape off the two degeneracy loci. -/
theorem c1_reciprocal_escape_nondegenerate {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hbad : (c1RegularBlocks t l).traceCoeff < 0 ∨ (c1RegularBlocks t l).discriminant < 0)
    (hD : (c1RegularBlocks t l).detCoeff ≠ 0)
    (hδ : (c1RegularBlocks t l).discriminant ≠ 0) :
    let k := 1/t
    let m := kiteCirculation k l
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  rcases lt_or_gt_of_ne hD with hd | hd
  · exact c1_reciprocal_escape_of_neg_det ht0 ht1 hl hroot hd
  rcases lt_or_gt_of_ne hδ with hh | hh
  · exact c1_reciprocal_orbital_escape_of_neg_discr ht0 ht1 hl hroot hh
  · exact c1_reciprocal_escape_four_real ht0 ht1 hl hroot
      (hbad.resolve_right hh.not_gt) hd hh

end KiteDynamics
