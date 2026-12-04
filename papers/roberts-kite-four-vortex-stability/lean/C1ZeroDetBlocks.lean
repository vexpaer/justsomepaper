module

public import C1RepeatedBlocks

@[expose] public noncomputable section

open Filter Metric Set Topology Matrix Polynomial

namespace KiteDynamics

/-- Polynomial evaluation commutes with restriction to an invariant subspace. -/
theorem aeval_restrict_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (S : Submodule ℝ E) (hS : ∀ x ∈ S, A x ∈ S)
    (p : ℝ[X]) (x : S) :
    (↑(aeval (A.restrict hS).toLinearMap p x) : E) = aeval A.toLinearMap p (x : E) := by
  let B := (A.restrict hS).toLinearMap
  let H := A.toLinearMap
  have hpow (n : ℕ) (y : S) : ↑((B^n) y) = (H^n) (y : E) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      change A (↑((B^n) y) : E) = A ((H^n) (y:E))
      rw [ih]
  change (↑(aeval B p x) : E) = aeval H p (x:E)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [map_add,LinearMap.add_apply,hp,hq]
  | monomial n c =>
    simp [aeval_monomial,Algebra.algebraMap_eq_smul_one,Module.End.mul_apply,hpow]

/-- The canonical chart of two complementary finite-dimensional spaces. -/
def invariant_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hc : IsCompl U V) :
    E ≃L[ℝ] U × V :=
  (Submodule.prodEquivOfIsCompl U V hc).toContinuousLinearEquiv.symm

/-- The canonical addition equivalence for a complementary invariant pair
intertwines the restricted operators with the ambient operator. -/
theorem invariant_pair_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (U V : Submodule ℝ E)
    (hc : IsCompl U V) (hU : ∀ x ∈ U, A x ∈ U) (hV : ∀ x ∈ V, A x ∈ V) :
    let e := invariant_chart U V hc
    ∀ x, e (A x) = (A.restrict hU (e x).1,A.restrict hV (e x).2) := by
  dsimp only
  let E' := (Submodule.prodEquivOfIsCompl U V hc).toContinuousLinearEquiv
  intro x
  have hE (y : U × V) : A (E' y) = E' (A.restrict hU y.1,A.restrict hV y.2) := by
    change A ((y.1 : E)+(y.2 : E)) =
      (↑(A.restrict hU y.1) : E)+(↑(A.restrict hV y.2) : E)
    rw [map_add]
    rfl
  change E'.symm (A x) = (A.restrict hU (E'.symm x).1,A.restrict hV (E'.symm x).2)
  simpa only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply] using
    congrArg E'.symm (hE (E'.symm x))

/-- Two complementary corrections with nonpositive scalar rates have a
common linear norm upper bound, while the positive block grows faster. -/
theorem three_sqzero_exp_certificate {X U V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (e : X ≃L[ℝ] U × (V × W)) (A : X →L[ℝ] X)
    (P : U →L[ℝ] U) (Q : V →L[ℝ] V) (R : W →L[ℝ] W)
    (hp : ∀ x, P (P x) = 0) (hq : ∀ x, Q (Q x) = 0) (hr : ∀ x, R (R x) = 0)
    {a : ℝ} (ha : 0 < a)
    (hgen : ∀ x, e (A x) = (a • (e x).1+P (e x).1,
      Q (e x).2.1,(-a) • (e x).2.2+R (e x).2.2))
    (T : ℝ) (hT : 0 < T) :
    ∃ (n : ℕ) (B : U →L[ℝ] U) (C : (V × W) →L[ℝ] (V × W)) (r s : ℝ),
      1 < r ∧ 0 ≤ s ∧ s < r ∧ (∀ x, r * ‖x‖ ≤ ‖B x‖) ∧ (∀ y, ‖C y‖ ≤ s * ‖y‖) ∧
      (e : X →L[ℝ] U × (V × W)).comp
        ((NormedSpace.exp ((n • T) • A)).comp (e.symm : U × (V × W) →L[ℝ] X)) = B.prodMap C := by
  let c := max ‖Q‖ ‖R‖
  have hc : 0 ≤ c := (norm_nonneg Q).trans (le_max_left _ _)
  obtain ⟨n,hs,ht⟩ := exp_gap_beats_linear_losses (b := 0) ha ha (norm_nonneg P) hc hT
  let τ : ℝ := n • T
  have hτ : 0 ≤ τ := nsmul_nonneg hT.le _
  let A₁ := a • ContinuousLinearMap.id ℝ U + P
  let A₂ := Q
  let A₃ := (-a) • ContinuousLinearMap.id ℝ W + R
  let B := NormedSpace.exp (τ • A₁)
  let C := NormedSpace.exp (τ • A₂)
  let D := NormedSpace.exp (τ • A₃)
  refine ⟨n,B,C.prodMap D,Real.exp (τ*a)/(1+τ*‖P‖),1+τ*c,?_,by positivity,?_,?_,?_,?_⟩
  · simpa [τ,nsmul_eq_mul] using hs
  · simpa [τ,nsmul_eq_mul] using ht
  · exact fun x => (sqzero_exp_norm_bounds P hp a hτ x).1
  · intro y
    have hQ := (sqzero_exp_norm_bounds Q hq 0 hτ y.1).2
    have hR := (sqzero_exp_norm_bounds R hr (-a) hτ y.2).2
    have hQ' : ‖C y.1‖ ≤ (1+τ*‖Q‖)*‖y.1‖ := by simpa [C,A₂] using hQ
    have hR' : ‖D y.2‖ ≤ (1+τ*‖R‖)*‖y.2‖ := by
      refine hR.trans ?_
      have he : Real.exp (τ*(-a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ (neg_nonpos.mpr ha.le))
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) he) (norm_nonneg _)
    change max ‖C y.1‖ ‖D y.2‖ ≤ (1+τ*c)*‖y‖
    apply max_le
    · exact hQ'.trans (mul_le_mul
        (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ) 1)
        (le_max_left _ _) (norm_nonneg _) (by positivity))
    · exact hR'.trans (mul_le_mul
        (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ) 1)
        (le_max_right _ _) (norm_nonneg _) (by positivity))
  · have hBC := exp_in_block_chart e A A₁ (A₂.prodMap A₃)
        (by intro x; simpa [A₁,A₂,A₃,Prod.map] using hgen x) hτ
    have hCD := exp_in_block_chart (ContinuousLinearEquiv.refl ℝ (V × W)) (A₂.prodMap A₃)
        A₂ A₃ (by intro x; rfl) hτ
    have hCD' : NormedSpace.exp (τ • A₂.prodMap A₃) = C.prodMap D := by
      simpa [C,D] using hCD
    rw [hCD'] at hBC
    exact hBC


private def subtractScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (c : ℝ) : E →L[ℝ] E :=
  A - c • ContinuousLinearMap.id ℝ E

/-- Genuine nonlinear escape on the reciprocal zero-determinant locus.
The zero generalized eigenspace may have a nonzero nilpotent part. -/
theorem c1_reciprocal_escape_zero_det {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) (hTr : (c1RegularBlocks t l).traceCoeff < 0)
    (hd : (c1RegularBlocks t l).detCoeff = 0) :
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
  let T := (c1RegularBlocks t l).traceCoeff
  let a := Real.sqrt (-T)
  have ha : 0 < a := Real.sqrt_pos.2 (neg_pos.mpr hTr)
  have ha2 : a^2 = -T := Real.sq_sqrt (neg_nonneg.mpr hTr.le)
  have hT : T = -(a^2) := by linarith only [ha2]
  have hchar : A.toLinearMap.charpoly = (X-C a)*((X-C 0)^2*(X-C (-a))) := by
    rw [hA,Matrix.charpoly_toLin' (c1PhysicalMatrix (1/t) l),c1_reciprocal_quartic ht0 ht1 hl hroot,hd]
    change X^4+C T*X^2+C 0 = _
    rw [hT]
    simp only [map_zero,sub_zero,add_zero,map_neg,map_pow,sub_neg_eq_add]
    ring
  let f (b : ℝ) : ℝ[X] := (X-C b)^2
  let p := f a
  let q := f 0
  let r := f (-a)
  have hcop0 {b c : ℝ} (h : b ≠ c) : IsCoprime (f b) (f c) := by
    dsimp [f]
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow
  have hpq : IsCoprime p q := hcop0 ha.ne'
  have hpr : IsCoprime p r := hcop0 (by linarith only [ha])
  have hqr : IsCoprime q r := hcop0 (by linarith only [ha])
  have heq : p*(q*r) = A.toLinearMap.charpoly*((X-C a)*(X-C (-a))) := by
    rw [hchar]
    dsimp [p,q,r,f]
    ring
  have hkill : aeval A.toLinearMap (p*(q*r)) = 0 := by
    rw [heq,map_mul,LinearMap.aeval_self_charpoly,zero_mul]
  let U := (aeval A.toLinearMap p).ker
  let W := (aeval A.toLinearMap (q*r)).ker
  let hp := aeval_ker_invariant A.toLinearMap p
  let hw := aeval_ker_invariant A.toLinearMap (q*r)
  let A₁ := A.restrict (p := U) (q := U) hp
  let A' := A.restrict (p := W) (q := W) hw
  let hcop := coprime_kernels_isCompl A.toLinearMap (hpq.mul_right hpr) hkill
  let e := (Submodule.prodEquivOfIsCompl U W hcop).toContinuousLinearEquiv.symm
  have he (x : Fin 4 → ℝ) : e (A x) = (A₁ (e x).1,A' (e x).2) :=
    invariant_pair_chart A U W hcop hp hw x
  have hkill' : aeval A'.toLinearMap (q*r) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := x.property
    change aeval A.toLinearMap (q*r) (x : Fin 4 → ℝ) = 0 at hx
    change (↑(aeval A'.toLinearMap (q*r) x) : Fin 4 → ℝ) = 0
    rw [aeval_restrict_val A W hw]
    exact hx
  let V₀ := (aeval A'.toLinearMap q).ker
  let V₁ := (aeval A'.toLinearMap r).ker
  let v₀ := aeval_ker_invariant A'.toLinearMap q
  let v₁ := aeval_ker_invariant A'.toLinearMap r
  let A₂ : V₀ →L[ℝ] V₀ := A'.restrict (p := V₀) (q := V₀) v₀
  let A₃ : V₁ →L[ℝ] V₁ := A'.restrict (p := V₁) (q := V₁) v₁
  let hcop' := coprime_kernels_isCompl A'.toLinearMap hqr hkill'
  let d := invariant_chart V₀ V₁ hcop'
  have hd' (x : W) : d (A' x) = (A₂ (d x).1,A₃ (d x).2) :=
    invariant_pair_chart A' V₀ V₁ hcop' v₀ v₁ x
  let e' := e.trans ((ContinuousLinearEquiv.refl ℝ U).prodCongr d)
  let P := A₁-a • ContinuousLinearMap.id ℝ U
  let R := subtractScalar (E := ↥V₁) A₃ (-a)
  have hP : ∀ x, P (P x) = 0 := aeval_sq_kernel_restrict A a
  have hQ : ∀ x, A₂ (A₂ x) = 0 := by
    intro x
    have hx : aeval A'.toLinearMap q (x : W) = 0 := x.property
    have hpoly : aeval A'.toLinearMap q = (A'.toLinearMap)^2 := by simp [q,f]
    have happ := LinearMap.congr_fun hpoly (x : W)
    rw [hx] at happ
    apply Subtype.ext
    change A'.toLinearMap (A'.toLinearMap (x : W)) = 0
    simpa only [pow_two,Module.End.mul_apply] using happ.symm
  have hR : ∀ x, R (R x) = 0 := aeval_sq_kernel_restrict A' (-a)
  have hgen (x : Fin 4 → ℝ) : e' (A x) =
      (a • (e' x).1+P (e' x).1,A₂ (e' x).2.1,(-a) • (e' x).2.2+R (e' x).2.2) := by
    change ((e (A x)).1,d (e (A x)).2) =
      (a • (e x).1+P (e x).1,A₂ (d (e x).2).1,(-a) • (d (e x).2).2+R (d (e x).2).2)
    rw [he]
    simpa [P,R,subtractScalar] using congrArg (fun y => (A₁ (e x).1,y)) (hd' (e x).2)
  have hposroot : A.toLinearMap.charpoly.IsRoot a := by simp [hchar,Polynomial.IsRoot]
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLinearMap a).2 hposroot |>.exists_hasEigenvector
  have hvA : A v = a • v := Module.End.mem_eigenspace_iff.mp hv.1
  have hvU : v ∈ U := by
    change aeval A.toLinearMap ((X-C a)^2) v = 0
    have hp' : aeval A.toLinearMap ((X-C a)^2) = (A.toLinearMap-a • LinearMap.id)^2 := by
      simp [Algebra.algebraMap_eq_smul_one] <;> rfl
    rw [hp',pow_two,Module.End.mul_apply]
    let G : Module.End ℝ (Fin 4 → ℝ) := A.toLinearMap-a • LinearMap.id
    change G (G v) = 0
    have hz' : G v = 0 := by simp [G,hvA]
    simp [hz']
  let u : U := ⟨v,hvU⟩
  have hu : u ≠ 0 := fun h => hv.2 (congrArg Subtype.val h)
  exact c1_orbital_escape_of_iterated_blocks hm hz
    (reciprocalCurve_rotatesAt ht0 ht1 hl hroot) e' hu
    (three_sqzero_exp_certificate e' A P A₂ R hP hQ hR ha hgen)

end KiteDynamics
