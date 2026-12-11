import QutritFixedCube
import QutritTraceNorm
import QutritMoment

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def traceD : AdjTriple → ℝ :=
  fun p => traceCycleRe p/Real.sqrt (20/3)
noncomputable def traceF : AdjTriple → ℝ :=
  fun p => traceCycleIm p/Real.sqrt 12

theorem traceCycleRe_norm :
    traceCycleRe ⬝ᵥ traceCycleRe=20/3 := by
  simp only [dotProduct,Fintype.sum_prod_type,← pow_two]
  exact normTraceRe_total

theorem traceCycleIm_norm :
    traceCycleIm ⬝ᵥ traceCycleIm=12 := by
  simp only [dotProduct,Fintype.sum_prod_type,← pow_two]
  exact normTraceIm_total

theorem traceCycle_cross :
    traceCycleRe ⬝ᵥ traceCycleIm=0 := by
  simp only [dotProduct,Fintype.sum_prod_type]
  exact normTrace_cross_total

theorem repFixed_scale {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι ℝ) (v : ι → ℝ) (hv : RepFixed ρ v) (r : ℝ) :
    RepFixed ρ (fun i => r*v i) := by
  intro g
  funext i
  have h := congrFun (hv g) i
  change (∑ j, ρ g i j*v j)=v i at h
  change (∑ j, ρ g i j*(r*v j))=r*v i
  rw [Finset.mul_sum,← h]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem traceD_fixed : RepFixed adjRep3 traceD := by
  have h := repFixed_scale adjRep3 traceCycleRe traceCycleRe_fixed (Real.sqrt (20/3))⁻¹
  convert h using 1
  funext p
  unfold traceD
  ring

theorem traceF_fixed : RepFixed adjRep3 traceF := by
  have h := repFixed_scale adjRep3 traceCycleIm traceCycleIm_fixed (Real.sqrt 12)⁻¹
  convert h using 1
  funext p
  unfold traceF
  ring

theorem traceD_unit : traceD ⬝ᵥ traceD=1 := by
  have h : (traceD ⬝ᵥ traceD)=
      (traceCycleRe ⬝ᵥ traceCycleRe)/(Real.sqrt (20/3))^2 := by
    unfold dotProduct traceD
    simp only [div_eq_mul_inv,Finset.sum_mul,mul_inv_rev,pow_two]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h,traceCycleRe_norm,Real.sq_sqrt (by norm_num)]
  norm_num

theorem traceF_unit : traceF ⬝ᵥ traceF=1 := by
  have h : (traceF ⬝ᵥ traceF)=
      (traceCycleIm ⬝ᵥ traceCycleIm)/(Real.sqrt 12)^2 := by
    unfold dotProduct traceF
    simp only [div_eq_mul_inv,Finset.sum_mul,mul_inv_rev,pow_two]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h,traceCycleIm_norm,Real.sq_sqrt (by norm_num)]
  norm_num

theorem traceDF_orthogonal : traceD ⬝ᵥ traceF=0 := by
  have h : (traceD ⬝ᵥ traceF)=
      (traceCycleRe ⬝ᵥ traceCycleIm)/(Real.sqrt (20/3)*Real.sqrt 12) := by
    unfold dotProduct traceD traceF
    simp only [div_eq_mul_inv,mul_inv_rev,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h,traceCycle_cross,zero_div]

theorem adjRep3_fixed_span_normalized (v : AdjTriple → ℝ) (hv : RepFixed adjRep3 v) :
    ∃ a b : ℝ, ∀ p, v p=a*traceD p+b*traceF p := by
  obtain ⟨a,b,h⟩ := adjRep3_fixed_span v hv
  refine ⟨a*Real.sqrt (20/3),b*Real.sqrt 12,?_⟩
  intro p
  rw [h p]
  unfold traceD traceF
  field_simp [show Real.sqrt (20/3)≠0 by positivity,show Real.sqrt 12≠0 by positivity]

/-- Exact, normalized third Haar moment of the genuine real adjoint
representation of U(3). All fixed-space, invariance and normalization
statements are theorems, not hypotheses of this moment formula. -/
theorem actual_adjoint_third_moment (p q : AdjTriple) :
    (∫ U : U3, adjRep3 U p q ∂u3Haar)=traceD p*traceD q+traceF p*traceF q := by
  exact haarAverage_two_invariants_left u3Haar adjRep3 adjRep3_integrable adjRep3_inv
    traceD traceF traceD_fixed traceF_fixed traceD_unit traceF_unit traceDF_orthogonal
    adjRep3_fixed_span_normalized p q

noncomputable def adjTest (H : Matrix (Fin 8) (Fin 8) ℝ) (U : U3) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, H i j*adjRep U i j

theorem adjTest_continuous (H : Matrix (Fin 8) (Fin 8) ℝ) :
    Continuous (adjTest H) := by
  unfold adjTest
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (adjEntry_continuous i j)

/-- The third moment for an arbitrary real 8 by 8 coefficient matrix,
expanded into its two actual invariant contractions. -/
theorem adjTest_third_moment (H : Matrix (Fin 8) (Fin 8) ℝ) :
    (∫ U : U3, adjTest H U^3 ∂u3Haar)=
      ∑ p : AdjTriple,∑ q : AdjTriple,
        H p.1 q.1*H p.2.1 q.2.1*H p.2.2 q.2.2*
          (traceD p*traceD q+traceF p*traceF q) := by
  let K : AdjTriple → AdjTriple → ℝ := fun p q =>
    H p.1 q.1*H p.2.1 q.2.1*H p.2.2 q.2.2
  have he : (fun U : U3 => adjTest H U^3)=fun U =>
      ∑ p : AdjTriple,∑ q : AdjTriple,K p q*adjRep3 U p q := by
    funext U
    unfold adjTest
    rw [pow_succ,pow_two]
    simp only [Fintype.sum_prod_type,adjRep3_entry,K]
    have hmul :
        (∑ i : Fin 8, ∑ a : Fin 8, H i a * adjRep U i a) *
          (∑ j : Fin 8, ∑ b : Fin 8, H j b * adjRep U j b) *
          (∑ k : Fin 8, ∑ c : Fin 8, H k c * adjRep U k c) =
        ∑ i : Fin 8, ∑ a : Fin 8, ∑ j : Fin 8, ∑ b : Fin 8, ∑ k : Fin 8, ∑ c : Fin 8,
          (H i a * adjRep U i a) * (H j b * adjRep U j b) * (H k c * adjRep U k c) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
    rw [hmul]
    -- reorder six independent finite sums into row triple and column triple
    let F := fun i a j b k c : Fin 8 =>
      H i a*H j b*H k c*(adjRep U i a*(adjRep U j b*adjRep U k c))
    have h1 : (∑ i : Fin 8,∑ a : Fin 8,∑ j : Fin 8,∑ b : Fin 8,∑ k : Fin 8,∑ c : Fin 8,
      (H i a*adjRep U i a)*(H j b*adjRep U j b)*(H k c*adjRep U k c)) =
      ∑ i : Fin 8,∑ a : Fin 8,∑ j : Fin 8,∑ b : Fin 8,∑ k : Fin 8,∑ c : Fin 8,F i a j b k c := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro c _
      dsimp [F]
      ring
    rw [h1]
    calc
      _ = ∑ i : Fin 8,∑ j : Fin 8,∑ a : Fin 8,∑ b : Fin 8,∑ k : Fin 8,∑ c : Fin 8,F i a j b k c := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ i : Fin 8,∑ j : Fin 8,∑ a : Fin 8,∑ k : Fin 8,∑ b : Fin 8,∑ c : Fin 8,F i a j b k c := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,F i a j b k c := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := rfl
  rw [he]
  rw [integral_real_finSum u3Haar]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_real_finSum u3Haar]
    · apply Finset.sum_congr rfl
      intro q _
      rw [integral_const_mul,actual_adjoint_third_moment]
    · intro q _
      exact (adjRep3_integrable p q).const_mul _
  · intro p _
    exact integrable_real_finSum u3Haar _ _ (fun q _ => (adjRep3_integrable p q).const_mul _)

end QutritWernerHolevo
