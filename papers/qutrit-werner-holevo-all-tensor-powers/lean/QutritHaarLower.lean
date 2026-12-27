import QutritFixedCube
import QutritLowerInvariant

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def adjLin (v : Fin 8 → ℝ) : LieMatrix →ₗ[ℂ] ℂ :=
  ∑ i : Fin 8,(v i:ℂ) • adjCoord i

theorem adjLin_apply (v : Fin 8 → ℝ) (A : LieMatrix) :
    adjLin v A=∑ i : Fin 8,(v i:ℂ)*adjCoord i A := by
  simp only [adjLin,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem adjLin_basis (v : Fin 8 → ℝ) (i : Fin 8) :
    adjLin v (orthoHerm i)=(v i:ℂ) := by
  rw [adjLin_apply]
  simp only [adjCoord_basis,mul_ite,mul_one,mul_zero]
  simp

theorem adjLin_invariant (v : Fin 8 → ℝ) (hv : RepFixed adjRep v) :
    LinConjInvariant (adjLin v) := by
  intro U A
  simp only [adjLin_apply,adjCoord_conj]
  have hfix (j : Fin 8) : (∑ i : Fin 8,(adjRep U i j:ℂ)*(v i:ℂ))=(v j:ℂ) := by
    have h := congrFun (hv U⁻¹) j
    rw [adjRep_inv] at h
    change (∑ i : Fin 8,adjRep U i j*v i)=v j at h
    exact_mod_cast h
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i : Fin 8,((adjRep U i j:ℂ)*(v i:ℂ))*adjCoord j A := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.sum_mul,hfix]

theorem adjRep_fixed_zero (v : Fin 8 → ℝ) (hv : RepFixed adjRep v) :
    v=0 := by
  funext i
  have h := unitConj_linear_traceless (adjLin v) (adjLin_invariant v hv)
    (orthoHerm i) (orthoHerm_traceless i)
  rw [adjLin_basis] at h
  exact_mod_cast h

theorem actual_adjoint_first_moment (i j : Fin 8) :
    (∫ U : U3, adjRep U i j ∂u3Haar)=0 := by
  have h := adjRep_fixed_zero (fun i => haarAverage u3Haar adjRep i j)
    (haarAverage_column_fixed u3Haar adjRep adjRep_integrable j)
  exact congrFun h i

noncomputable def adjBilin (v : AdjPair → ℝ) : LieBilinear :=
  ∑ p : AdjPair,(v p:ℂ) • LinearMap.smulRight (adjCoord p.1) (adjCoord p.2)

theorem adjBilin_apply (v : AdjPair → ℝ) (A B : LieMatrix) :
    adjBilin v A B=∑ p : AdjPair,(v p:ℂ)*adjCoord p.1 A*adjCoord p.2 B := by
  simp only [adjBilin,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem adjBilin_basis (v : AdjPair → ℝ) (i j : Fin 8) :
    adjBilin v (orthoHerm i) (orthoHerm j)=(v (i,j):ℂ) := by
  rw [adjBilin_apply]
  simp only [Fintype.sum_prod_type,adjCoord_basis]
  simp [mul_ite]

theorem adjRep2_entry (U : U3) (p q : AdjPair) :
    adjRep2 U p q=adjRep U p.1 q.1*adjRep U p.2 q.2 := rfl

theorem adjBilin_invariant (v : AdjPair → ℝ) (hv : RepFixed adjRep2 v) :
    BilinConjInvariant (adjBilin v) := by
  intro U A B
  simp only [adjBilin_apply,adjCoord_conj]
  have hfix (q : AdjPair) : (∑ p : AdjPair,(adjRep2 U p q:ℂ)*(v p:ℂ))=(v q:ℂ) := by
    have h := congrFun (hv U⁻¹) q
    rw [adjRep2_inv] at h
    change (∑ p : AdjPair,adjRep2 U p q*v p)=v q at h
    exact_mod_cast h
  calc
    _ = ∑ p : AdjPair,∑ q : AdjPair,
      (adjRep2 U p q:ℂ)*(v p:ℂ)*adjCoord q.1 A*adjCoord q.2 B := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Fintype.sum_prod_type]
      rw [show (v p : ℂ) * (∑ a : Fin 8, (adjRep U p.1 a : ℂ) * adjCoord a A) =
          ∑ a : Fin 8, (v p : ℂ) * ((adjRep U p.1 a : ℂ) * adjCoord a A) from Finset.mul_sum ..]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [adjRep2_entry, Complex.ofReal_mul]
      ring
    _ = ∑ q : AdjPair,∑ p : AdjPair,
      (adjRep2 U p q:ℂ)*(v p:ℂ)*adjCoord q.1 A*adjCoord q.2 B := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.sum_mul,← Finset.sum_mul,hfix]

noncomputable def adjDelta (p : AdjPair) : ℝ :=
  if p.1=p.2 then (Real.sqrt 8)⁻¹ else 0

theorem adjRep2_fixed_span (v : AdjPair → ℝ) (hv : RepFixed adjRep2 v) :
    ∃ a : ℝ, ∀ p, v p=a*adjDelta p := by
  obtain ⟨c,hc⟩ := unitConj_bilinear_traceless (adjBilin v) (adjBilin_invariant v hv)
  refine ⟨c.re*Real.sqrt 8,?_⟩
  rintro ⟨i,j⟩
  have h := hc (orthoHerm i) (orthoHerm j) (orthoHerm_traceless i) (orthoHerm_traceless j)
  rw [adjBilin_basis,orthoHerm_trace_pair] at h
  unfold adjDelta
  by_cases he : i=j
  · simp only [he, ↓reduceIte] at h ⊢
    have hr := congrArg Complex.re h
    simp only [mul_one,Complex.ofReal_re] at hr
    rw [hr]
    field_simp [show Real.sqrt 8≠0 by positivity]
  · simp only [he, ↓reduceIte] at h ⊢
    simp only [mul_zero] at h ⊢
    exact_mod_cast h

theorem adjDelta_fixed : RepFixed adjRep2 adjDelta := by
  intro U
  have horth : adjRep U*(adjRep U)ᵀ=1 := by
    rw [← adjRep_inv,← map_mul,mul_inv_cancel,map_one]
  funext p
  rcases p with ⟨i,j⟩
  change (∑ q : AdjPair,adjRep2 U (i,j) q*adjDelta q)=adjDelta (i,j)
  simp only [Fintype.sum_prod_type,adjRep2_entry,adjDelta]
  have hsum (k : Fin 8) :
      (∑ l : Fin 8,adjRep U i k*adjRep U j l*
        (if k=l then (Real.sqrt 8)⁻¹ else 0))=
      adjRep U i k*adjRep U j k*(Real.sqrt 8)⁻¹ := by
    simp [mul_ite]
  simp_rw [hsum,← Finset.sum_mul]
  have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) horth
  change (∑ k : Fin 8,adjRep U i k*adjRep U j k)=(1:Matrix (Fin 8) (Fin 8) ℝ) i j at h
  rw [h]
  by_cases he : i=j <;> simp [Matrix.one_apply,he]

theorem adjDelta_unit : adjDelta ⬝ᵥ adjDelta=1 := by
  simp only [dotProduct,Fintype.sum_prod_type,adjDelta]
  have h (i : Fin 8) :
      (∑ j : Fin 8,(if i=j then (Real.sqrt 8)⁻¹ else 0)*
        (if i=j then (Real.sqrt 8)⁻¹ else 0))=((Real.sqrt 8)⁻¹)^2 := by
    simp [ite_mul,mul_ite,pow_two]
  simp_rw [h,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
  norm_num

/-- Actual second Haar matrix coefficient moment, with no irreducibility
or moment formula assumed. -/
theorem actual_adjoint_second_moment (p q : AdjPair) :
    (∫ U : U3,adjRep2 U p q ∂u3Haar)=adjDelta p*adjDelta q :=
  haarAverage_one_invariant_left u3Haar adjRep2 adjRep2_integrable adjRep2_inv
    adjDelta adjDelta_fixed adjDelta_unit adjRep2_fixed_span p q

theorem actual_adjoint_second_entry (i j k l : Fin 8) :
    (∫ U : U3,adjRep U i j*adjRep U k l ∂u3Haar)=
      if i=k ∧ j=l then 1/8 else 0 := by
  have h := actual_adjoint_second_moment (i,k) (j,l)
  change (∫ U : U3,adjRep U i j*adjRep U k l ∂u3Haar)=_ at h
  rw [h]
  unfold adjDelta
  by_cases he : i=k <;> by_cases hf : j=l <;>
    simp only [he,hf,ite_true,ite_false,true_and,false_and,mul_zero,zero_mul]
  rw [← pow_two,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
  norm_num

end QutritWernerHolevo
