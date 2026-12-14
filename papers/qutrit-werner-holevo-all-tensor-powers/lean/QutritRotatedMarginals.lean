import QutritFrameRotate
import QutritTraceCross
import QutritFrameCasimir

open scoped BigOperators Matrix Kronecker
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem normTraceRe_cycle (a b c : Fin 8) :
    normTraceRe a b c=normTraceRe c a b := by
  unfold normTraceRe
  rw [Matrix.trace_mul_comm (orthoHerm a*orthoHerm b) (orthoHerm c),← Matrix.mul_assoc]

theorem normTraceIm_cycle (a b c : Fin 8) :
    normTraceIm a b c=normTraceIm c a b := by
  unfold normTraceIm
  rw [Matrix.trace_mul_comm (orthoHerm a*orthoHerm b) (orthoHerm c),← Matrix.mul_assoc]

theorem normTraceRe_cross_last (c d : Fin 8) :
    (∑ a : Fin 8,∑ b : Fin 8,normTraceRe a b c*normTraceRe a b d)=
      if c=d then 5/6 else 0 := by
  calc
    _ = ∑ a : Fin 8,∑ b : Fin 8,normTraceRe c a b*normTraceRe d a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [normTraceRe_cycle a b c,normTraceRe_cycle a b d]
    _ = _ := normTraceRe_cross_first c d

theorem normTraceIm_cross_last (c d : Fin 8) :
    (∑ a : Fin 8,∑ b : Fin 8,normTraceIm a b c*normTraceIm a b d)=
      if c=d then 3/2 else 0 := by
  calc
    _ = ∑ a : Fin 8,∑ b : Fin 8,normTraceIm c a b*normTraceIm d a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [normTraceIm_cycle a b c,normTraceIm_cycle a b d]
    _ = _ := normTraceIm_cross_first c d

/-- General finite real matrix Gram identity. -/
theorem real_rect_mulVec_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v)=v ⬝ᵥ ((Mᵀ*M) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]

noncomputable def rotateTensor (O : R8Matrix) (T : MomTensor) : MomTensor :=
  fun i j k => ∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,
    O a i*O b j*O c k*T a b c

/-- One-factor marginal is preserved by three orthogonal changes of
basis when the original one-factor covariance is scalar. -/
theorem rotateTensor_slice (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1)
    (T : MomTensor) (C : ℝ)
    (hT : ∀ c d : Fin 8,(∑ a : Fin 8,∑ b : Fin 8,T a b c*T a b d)=
      if c=d then C else 0) (k : Fin 8) :
    (∑ i : Fin 8,∑ j : Fin 8,rotateTensor O T i j k^2)=C := by
  let M : Matrix (Fin 8 × Fin 8) (Fin 8) ℝ := fun p c => T p.1 p.2 c
  let v : Fin 8 → ℝ := fun c => O c k
  let z := M *ᵥ v
  let P := O ⊗ₖ O
  have hP : P*Pᵀ=1 := kronecker_row_orthogonal O O hO' hO'
  have hM : Mᵀ*M=C • (1:R8Matrix) := by
    ext c d
    change (∑ p : Fin 8 × Fin 8,T p.1 p.2 c*T p.1 p.2 d)=_
    rw [Fintype.sum_prod_type,hT]
    by_cases h : c=d <;> simp [Matrix.one_apply,h]
  have hv : v ⬝ᵥ v=1 := by
    have h := congrArg (fun A : R8Matrix => A k k) hO
    change (∑ c : Fin 8,O c k*O c k)=(1:R8Matrix) k k at h
    simpa [v,dotProduct,Matrix.one_apply] using h
  have hentry (i j : Fin 8) :
      rotateTensor O T i j k=(Pᵀ *ᵥ z) (i,j) := by
    unfold rotateTensor P z M v
    simp only [Matrix.mulVec,Matrix.transpose_apply,Matrix.kronecker_apply,
      dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  simp_rw [hentry,pow_two]
  rw [← Fintype.sum_prod_type (f := fun p : Fin 8 × Fin 8 => (Pᵀ *ᵥ z) p * (Pᵀ *ᵥ z) p)]
  change (Pᵀ *ᵥ z) ⬝ᵥ (Pᵀ *ᵥ z)=C
  rw [orthogonal_transpose_norm P hP]
  change (M *ᵥ v) ⬝ᵥ (M *ᵥ v)=C
  rw [real_rect_mulVec_pair,hM,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,
    hv,smul_eq_mul,mul_one]

theorem rotatedDWeight_slice (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1)
    (k : Fin 8) :
    (∑ i : Fin 8,∑ j : Fin 8,frameDWeight (rotatedHermFrame O hO hO') i j k)=1/8 := by
  unfold frameDWeight
  simp_rw [rotateHerm_D]
  change (∑ i : Fin 8,∑ j : Fin 8,rotateTensor O normTraceRe i j k^2/(20/3))=_
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [rotateTensor_slice O hO hO' normTraceRe (5/6) normTraceRe_cross_last k]
  norm_num

theorem rotatedFWeight_slice (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1)
    (k : Fin 8) :
    (∑ i : Fin 8,∑ j : Fin 8,frameFWeight (rotatedHermFrame O hO hO') i j k)=1/8 := by
  unfold frameFWeight
  simp_rw [rotateHerm_F]
  change (∑ i : Fin 8,∑ j : Fin 8,rotateTensor O normTraceIm i j k^2/12)=_
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [rotateTensor_slice O hO hO' normTraceIm (3/2) normTraceIm_cross_last k]
  norm_num

theorem frameF_swap12 (E : HermFrame) (i j k : Fin 8) :
    frameF E i j k= -frameF E j i k := by
  unfold frameF
  have h := congrArg Complex.im (frame_trace_reverse E i j k)
  have hc : Matrix.trace (E.e i*E.e k*E.e j)=Matrix.trace (E.e j*E.e i*E.e k) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hc] at h
  simp only [Complex.star_def,Complex.conj_im] at h
  linarith only [h]

/-- The verified abstract sharp cubic estimate is instantiated with
the actual squared trace weights in every orthogonally rotated frame. -/
theorem rotated_frame_sharp_cubic (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1)
    (s : MomVec) (hs : ∀ i, 0 ≤ s i) (hsq : ∑ i : Fin 8,s i^2=1) :
    let E := rotatedHermFrame O hO hO'
    momTri (fun i j k => frameDWeight E i j k+frameFWeight E i j k) s s s
      ≤1/(4*Real.sqrt 8) := by
  dsimp only
  let E := rotatedHermFrame O hO hO'
  apply sharp_cubic_from_marginals (frameDWeight E) (frameFWeight E) (framePairP E) s
  · intro i j k
    unfold frameDWeight
    positivity
  · intro i j k
    unfold frameFWeight
    positivity
  · exact frameDWeight_pair E
  · exact frameFWeight_pair E
  · exact rotatedDWeight_slice O hO hO'
  · exact rotatedFWeight_slice O hO hO'
  · intro i j k
    unfold frameDWeight frameFWeight
    rw [frameD_swap12 E i j k,frameF_swap12 E i j k,neg_sq]
  · intro i j k
    unfold frameDWeight frameFWeight
    rw [frameD_swap23 E i j k,frameF_swap23 E i j k,neg_sq]
  · exact framePairP_casimir E
  · exact hs
  · exact hsq

end QutritWernerHolevo
