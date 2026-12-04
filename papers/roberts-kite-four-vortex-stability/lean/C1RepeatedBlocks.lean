module

public import C1RealBlocks
public import C1NilpotentBounds

@[expose] public noncomputable section

open Filter Metric Set Topology Matrix Polynomial

namespace KiteDynamics

/-- Complementary primary kernels from a coprime annihilating factorization. -/
theorem coprime_kernels_isCompl {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) {p q : ℝ[X]} (hcop : IsCoprime p q)
    (hzero : aeval A (p*q) = 0) :
    IsCompl (aeval A p).ker (aeval A q).ker := by
  let L : ℝ[X] →ₐ[ℝ] Module.End ℝ E := aeval A
  obtain ⟨r,s,hrs⟩ := hcop
  have hun : L r * L p + L s * L q = 1 := by
    simpa only [map_add,map_mul,map_one] using congrArg L hrs
  have hunit (x : E) : L r (L p x) + L s (L q x) = x := by
    exact LinearMap.congr_fun hun x
  have hkill (w u v : ℝ[X]) (he : L (u*v) = 0) (x : E) :
      L u (L w (L v x)) = 0 := by
    have h : u*(w*v) = w*(u*v) := by ring
    have h' := congrArg L h
    simp only [map_mul,he,mul_zero] at h'
    exact LinearMap.congr_fun h' x
  refine ⟨?_,?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hy
    change L p x = 0 at hx
    change L q x = 0 at hy
    simpa [hx,hy] using (hunit x).symm
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨L s (L q x),hkill s p q hzero x,L r (L p x),?_,?_⟩
    · exact hkill r q p (by rw [mul_comm]; exact hzero) x
    · rw [add_comm]; exact hunit x

/-- Polynomial kernels are invariant under the generator itself. -/
theorem aeval_ker_invariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (p : ℝ[X]) :
    ∀ x ∈ (aeval A p).ker, A x ∈ (aeval A p).ker := by
  intro x hx
  let L : ℝ[X] →ₐ[ℝ] Module.End ℝ E := aeval A
  change L p x = 0 at hx
  change L p (A x) = 0
  have h : L p * A = A * L p := by
    have eq := congrArg L (mul_comm p X)
    simpa [L, map_mul] using eq
  exact (LinearMap.congr_fun h x).trans (by simp [Module.End.mul_apply,hx])

private theorem exp_apply_time_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : Y →L[ℝ] Y) (y : Y) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • L) y)
      (L (NormedSpace.exp (t • L) y)) t := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.apply ℝ Y y).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' L t)

/-- Exact exponential evolution respects a continuous linear block chart. -/
theorem exp_in_block_chart {X U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (e : X ≃L[ℝ] U × V) (A : X →L[ℝ] X) (B : U →L[ℝ] U) (C : V →L[ℝ] V)
    (hg : ∀ x, e (A x) = (B (e x).1,C (e x).2)) {T : ℝ} (hT : 0 ≤ T) :
    (e : X →L[ℝ] U × V).comp
      ((NormedSpace.exp (T • A)).comp (e.symm : U × V →L[ℝ] X)) =
      (NormedSpace.exp (T • B)).prodMap (NormedSpace.exp (T • C)) := by
  apply ContinuousLinearMap.ext
  intro p
  let D := B.prodMap C
  let f := fun t : ℝ => e (NormedSpace.exp (t • A) (e.symm p))
  let g := fun t : ℝ => (NormedSpace.exp (t • B) p.1,NormedSpace.exp (t • C) p.2)
  have hf (t : ℝ) : HasDerivAt f (D (f t)) t := by
    simpa [f,D,hg,Function.comp_def,Prod.map] using
      (e : X →L[ℝ] U × V).hasFDerivAt.comp_hasDerivAt t (exp_apply_time_deriv A (e.symm p) t)
  have hgg (t : ℝ) : HasDerivAt g (D (g t)) t := by
    simpa [g,D,Prod.map] using (exp_apply_time_deriv B p.1 t).prodMk (exp_apply_time_deriv C p.2 t)
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => D) (s := fun _ => Set.univ) (K := ‖D‖₊)
    (f := f) (g := g) (a := 0) (b := T)
    (fun _ _ => D.lipschitzWith.lipschitzOnWith)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (fun t _ => (hgg t).continuousAt.continuousWithinAt)
    (fun t _ => (hgg t).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simp [f,g])
  exact heq ⟨hT,le_rfl⟩

/-- Square-zero corrections on the two generator blocks satisfy the
long-step expanding/contraction criterion. -/
theorem sqzero_blocks_exp_certificate {X U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (e : X ≃L[ℝ] U × V) (A : X →L[ℝ] X)
    (P : U →L[ℝ] U) (Q : V →L[ℝ] V)
    (hp : ∀ x, P (P x) = 0) (hq : ∀ x, Q (Q x) = 0)
    {a b : ℝ} (ha : 0 < a) (hab : b < a)
    (hgen : ∀ x, e (A x) = (a • (e x).1+P (e x).1,b • (e x).2+Q (e x).2))
    (T : ℝ) (hT : 0 < T) :
    ∃ (n : ℕ) (B : U →L[ℝ] U) (C : V →L[ℝ] V) (r s : ℝ),
      1 < r ∧ 0 ≤ s ∧ s < r ∧ (∀ x, r * ‖x‖ ≤ ‖B x‖) ∧ (∀ y, ‖C y‖ ≤ s * ‖y‖) ∧
      (e : X →L[ℝ] U × V).comp
        ((NormedSpace.exp ((n • T) • A)).comp (e.symm : U × V →L[ℝ] X)) = B.prodMap C := by
  obtain ⟨n,hr,hs⟩ := exp_gap_beats_linear_losses ha hab (norm_nonneg P) (norm_nonneg Q) hT
  let τ : ℝ := n • T
  have hτ : 0 ≤ τ := nsmul_nonneg hT.le _
  let A₁ := a • ContinuousLinearMap.id ℝ U + P
  let A₂ := b • ContinuousLinearMap.id ℝ V + Q
  refine ⟨n,NormedSpace.exp (τ • A₁),NormedSpace.exp (τ • A₂),
    Real.exp (τ*a)/(1+τ*‖P‖),Real.exp (τ*b)*(1+τ*‖Q‖),?_,by positivity,?_,?_,?_,?_⟩
  · simpa [τ,nsmul_eq_mul] using hr
  · simpa [τ,nsmul_eq_mul] using hs
  · exact fun x => (sqzero_exp_norm_bounds P hp a hτ x).1
  · exact fun y => (sqzero_exp_norm_bounds Q hq b hτ y).2
  · apply exp_in_block_chart e A A₁ A₂ _ hτ
    intro x
    simpa [A₁,A₂] using hgen x


/-- On the primary kernel of a square linear factor, the restricted
operator is exactly scalar plus square-zero. -/
theorem aeval_sq_kernel_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (a : ℝ) :
    let p : ℝ[X] := (X-C a)^2
    let U := (aeval A.toLinearMap p).ker
    let B := A.restrict (p := U) (q := U) (aeval_ker_invariant A.toLinearMap p)
    let N := B - a • ContinuousLinearMap.id ℝ U
    ∀ x, N (N x) = 0 := by
  dsimp only
  intro x
  have hx := x.property
  change aeval A.toLinearMap ((X-C a)^2) (x : E) = 0 at hx
  have hpoly : aeval A.toLinearMap ((X-C a)^2) =
      (A.toLinearMap-a • LinearMap.id)^2 := by
    simp [Algebra.algebraMap_eq_smul_one]
    rfl
  have heval := LinearMap.congr_fun hpoly (x : E)
  rw [hx] at heval
  have hx' := heval.symm
  rw [pow_two,Module.End.mul_apply] at hx'
  apply Subtype.ext
  simpa [sub_smul,map_sub,map_smul] using hx' 

/-- A repeated-positive-root factor and repeated-negative-root factor are
separated over the reals without assuming a diagonalizable generator. -/
theorem repeated_pair_exp_blocks (A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ))
    {a : ℝ} (ha : 0 < a)
    (hchar : A.toLinearMap.charpoly = (X-C a)^2*(X-C (-a))^2) :
    ∃ (U V : Submodule ℝ (Fin 4 → ℝ)) (e : (Fin 4 → ℝ) ≃L[ℝ] U × V)
      (u : U), u ≠ 0 ∧
      ∀ T > (0:ℝ), ∃ (n : ℕ) (B : U →L[ℝ] U) (D : V →L[ℝ] V) (r s : ℝ),
      1 < r ∧ 0 ≤ s ∧ s < r ∧ (∀ x, r * ‖x‖ ≤ ‖B x‖) ∧ (∀ y, ‖D y‖ ≤ s * ‖y‖) ∧
      (e : (Fin 4 → ℝ) →L[ℝ] U × V).comp
        ((NormedSpace.exp ((n • T) • A)).comp (e.symm : U × V →L[ℝ] (Fin 4 → ℝ))) = B.prodMap D := by
  let p : ℝ[X] := (X-C a)^2
  let q : ℝ[X] := (X-C (-a))^2
  let U := (aeval A.toLinearMap p).ker
  let V := (aeval A.toLinearMap q).ker
  have hcop0 : IsCoprime (X-C a) (X-C (-a)) :=
    isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (by linarith only [ha] : a-(-a) ≠ 0))
  have hcop : IsCoprime p q := hcop0.pow
  have hkill : aeval A.toLinearMap (p*q) = 0 := hchar ▸ A.toLinearMap.aeval_self_charpoly
  let E := (Submodule.prodEquivOfIsCompl U V (coprime_kernels_isCompl A.toLinearMap hcop hkill)).toContinuousLinearEquiv
  let B := A.restrict (p := U) (q := U) (aeval_ker_invariant A.toLinearMap p)
  let D := A.restrict (p := V) (q := V) (aeval_ker_invariant A.toLinearMap q)
  let P := B - a • ContinuousLinearMap.id ℝ U
  let Q := D - (-a) • ContinuousLinearMap.id ℝ V
  have hP : ∀ x, P (P x) = 0 := aeval_sq_kernel_restrict A a
  have hQ : ∀ x, Q (Q x) = 0 := aeval_sq_kernel_restrict A (-a)
  have hroot : A.toLinearMap.charpoly.IsRoot a := by simp [hchar,Polynomial.IsRoot]
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLinearMap a).2 hroot |>.exists_hasEigenvector
  have hvA : A v = a • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hvU : v ∈ U := by
    change aeval A.toLinearMap ((X-C a)^2) v = 0
    have hp' : aeval A.toLinearMap ((X-C a)^2) = (A.toLinearMap-a • LinearMap.id)^2 := by
      simp [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hp',pow_two,Module.End.mul_apply]
    let G : Module.End ℝ (Fin 4 → ℝ) := A.toLinearMap-a • LinearMap.id
    change G (G v) = 0
    have hz : G v = 0 := by simp [G,hvA]
    simp [hz]
  let u : U := ⟨v,hvU⟩
  have hu : u ≠ 0 := fun h => hv.2 (congrArg Subtype.val h)
  have hE (x : U × V) : A (E x) = E (B x.1,D x.2) := by
    change A ((x.1 : Fin 4 → ℝ)+(x.2 : Fin 4 → ℝ)) =
      (B x.1 : Fin 4 → ℝ)+(D x.2 : Fin 4 → ℝ)
    rw [map_add]
    rfl
  have hgen (x : Fin 4 → ℝ) :
      E.symm (A x) = (a • (E.symm x).1+P (E.symm x).1,(-a) • (E.symm x).2+Q (E.symm x).2) := by
    have h := congrArg E.symm (hE (E.symm x))
    simpa [P,Q] using h
  exact ⟨U,V,E.symm,u,hu,sqzero_blocks_exp_certificate E.symm A P Q hP hQ
    ha (by linarith only [ha]) hgen⟩

/-- A zero squared-eigenvalue discriminant with negative quadratic
coefficient yields a repeated positive and a repeated negative real root. -/
theorem repeated_real_quartic_factor {T D : ℝ} (hT : T < 0) (hd : T^2-4*D = 0) :
    ∃ a > (0:ℝ), (X^4 + C T*X^2 + C D : ℝ[X]) = (X-C a)^2*(X-C (-a))^2 := by
  let a := Real.sqrt (-T/2)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a^2 = -T/2 := Real.sq_sqrt (by linarith)
  have hT' : T = -(2*a^2) := by linarith only [ha2]
  have hD' : D = (a^2)^2 := by rw [ha2]; nlinarith only [hd]
  refine ⟨a,ha,?_⟩
  rw [hT',hD']
  simp only [Polynomial.C_neg,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_ofNat]
  ring

/-- The reciprocal repeated-real-root locus is nonlinearly unstable even
if either side has a nontrivial Jordan block. -/
theorem c1_reciprocal_escape_zero_discr {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) (hTr : (c1RegularBlocks t l).traceCoeff < 0)
    (hd : (c1RegularBlocks t l).discriminant = 0) :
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
  let m := kiteCirculation (1/t) l
  let A := fderiv ℝ (c1SectionField m (1/t) l) 0
  have hA : A.toLinearMap = Matrix.toLin' (c1PhysicalMatrix (1/t) l) := by
    apply LinearMap.ext
    intro x
    exact c1_section_fderiv_mulVec hz x
  rw [c1_mixed_discriminant] at hd
  obtain ⟨a,ha,hfac⟩ := repeated_real_quartic_factor hTr hd
  have hchar : A.toLinearMap.charpoly = (X-C a)^2*(X-C (-a))^2 := by
    rw [hA,Matrix.charpoly_toLin' (c1PhysicalMatrix (1/t) l),c1_reciprocal_quartic ht0 ht1 hl hroot]
    exact hfac
  obtain ⟨U,V,e,u,hu,h⟩ := repeated_pair_exp_blocks A ha hchar
  exact c1_orbital_escape_of_iterated_blocks hm hz
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot) e hu h

end KiteDynamics
