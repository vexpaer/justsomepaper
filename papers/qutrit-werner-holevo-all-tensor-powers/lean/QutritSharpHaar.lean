import QutritRotatedMarginals
import QutritHaarThird

open scoped BigOperators Matrix Kronecker
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def frobSq (H : R8Matrix) : ℝ :=
  ∑ i : Fin 8,∑ j : Fin 8,H i j^2

theorem frobSq_nonneg (H : R8Matrix) : 0≤frobSq H :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem frobSq_trace (H : R8Matrix) : frobSq H=Matrix.trace (Hᵀ*H) := by
  unfold frobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  exact Finset.sum_comm

theorem frobSq_svd (H L R : R8Matrix) (s : MomVec)
    (hL : Lᵀ*L=1) (hR : Rᵀ*R=1)
    (h : H=L*Matrix.diagonal s*Rᵀ) :
    frobSq H=∑ i : Fin 8,s i^2 := by
  rw [frobSq_trace,h]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_diagonal]
  have he : (R*(Matrix.diagonal s*Lᵀ))*(L*Matrix.diagonal s*Rᵀ)=
      R*(Matrix.diagonal s*Matrix.diagonal s)*Rᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L,hL,Matrix.one_mul]
  rw [he,Matrix.trace_mul_comm,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ R,hR,Matrix.one_mul]
  simp only [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,pow_two]

noncomputable def cubeLift (H : R8Matrix) : Matrix AdjTriple AdjTriple ℝ :=
  H ⊗ₖ (H ⊗ₖ H)

theorem cubeLift_mul (A B : R8Matrix) : cubeLift (A*B)=cubeLift A*cubeLift B := by
  unfold cubeLift
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]

theorem cubeLift_transpose (A : R8Matrix) : cubeLift Aᵀ=(cubeLift A)ᵀ := by rfl

noncomputable def cubeS (s : MomVec) (p : AdjTriple) : ℝ :=
  s p.1*(s p.2.1*s p.2.2)

theorem cubeLift_diag (s : MomVec) : cubeLift (Matrix.diagonal s)=Matrix.diagonal (cubeS s) := by
  unfold cubeLift cubeS
  rw [Matrix.diagonal_kronecker_diagonal,Matrix.diagonal_kronecker_diagonal]

theorem cubeLift_svd (H L R : R8Matrix) (s : MomVec)
    (h : H=L*Matrix.diagonal s*Rᵀ) :
    cubeLift H=cubeLift L*Matrix.diagonal (cubeS s)*(cubeLift R)ᵀ := by
  rw [h,cubeLift_mul,cubeLift_mul,cubeLift_diag,cubeLift_transpose]

noncomputable def cubeContraction (H : R8Matrix) (v : AdjTriple → ℝ) : ℝ :=
  v ⬝ᵥ (cubeLift H *ᵥ v)

theorem cubeContraction_svd (H L R : R8Matrix) (s : MomVec) (v : AdjTriple → ℝ)
    (h : H=L*Matrix.diagonal s*Rᵀ) :
    cubeContraction H v=
      ∑ p : AdjTriple,cubeS s p*((cubeLift L)ᵀ *ᵥ v) p*((cubeLift R)ᵀ *ᵥ v) p := by
  unfold cubeContraction
  rw [cubeLift_svd H L R s h,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_diagonal]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem adjTest_third_contractions (H : R8Matrix) :
    (∫ U : U3,adjTest H U^3 ∂u3Haar)=cubeContraction H traceD+cubeContraction H traceF := by
  rw [adjTest_third_moment]
  unfold cubeContraction cubeLift dotProduct Matrix.mulVec
  simp only [Matrix.kronecker_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem cubeLift_traceD (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1) (p : AdjTriple) :
    ((cubeLift O)ᵀ *ᵥ traceD) p=
      frameD (rotatedHermFrame O hO hO') p.1 p.2.1 p.2.2/Real.sqrt (20/3) := by
  rcases p with ⟨i,j,k⟩
  rw [rotateHerm_D]
  unfold cubeLift Matrix.mulVec dotProduct traceD
  simp only [Matrix.transpose_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  change _=O a i*O b j*O c k*normTraceRe a b c*(Real.sqrt (20/3))⁻¹
  change O a i*(O b j*O c k)*(normTraceRe a b c*(Real.sqrt (20/3))⁻¹)=_
  ring

theorem cubeLift_traceF (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1) (p : AdjTriple) :
    ((cubeLift O)ᵀ *ᵥ traceF) p=
      frameF (rotatedHermFrame O hO hO') p.1 p.2.1 p.2.2/Real.sqrt 12 := by
  rcases p with ⟨i,j,k⟩
  rw [rotateHerm_F]
  unfold cubeLift Matrix.mulVec dotProduct traceF
  simp only [Matrix.transpose_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  change O a i*(O b j*O c k)*(normTraceIm a b c*(Real.sqrt 12)⁻¹)=_
  ring

noncomputable def frameCubicWeights (E : HermFrame) : MomTensor :=
  fun i j k => frameDWeight E i j k+frameFWeight E i j k

/-- Homogeneous sharp cubic weight inequality, without assuming the
coefficient vector is nonzero or normalized. -/
theorem rotated_frame_sharp_homogeneous (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1)
    (s : MomVec) (hs : ∀ i, 0 ≤ s i) :
    momTri (frameCubicWeights (rotatedHermFrame O hO hO')) s s s≤
      (∑ i : Fin 8,s i^2)*Real.sqrt (∑ i : Fin 8,s i^2)/(4*Real.sqrt 8) := by
  let d := ∑ i : Fin 8,s i^2
  have hd : 0≤d := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases h : d=0
  · have hz : s=0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (s i))).mp h i (Finset.mem_univ i)
      nlinarith only [hi, sq_nonneg (s i)]
    simp [hz,momTri]
  · have hp : 0<d := lt_of_le_of_ne hd (Ne.symm h)
    let r := Real.sqrt d
    let v : MomVec := fun i => r⁻¹*s i
    have hr : r≠0 := ne_of_gt (Real.sqrt_pos.2 hp)
    have hr2 : r^2=d := Real.sq_sqrt hd
    have hv : ∑ i : Fin 8,v i^2=1 := by
      simp only [v,mul_pow,← Finset.mul_sum]
      change (r⁻¹)^2*d=1
      rw [inv_pow,hr2,inv_mul_cancel₀ h]
    have hscale : s=fun i => r*v i := by
      funext i
      dsimp [v]
      rw [← mul_assoc,mul_inv_cancel₀ hr,one_mul]
    have hb := rotated_frame_sharp_cubic O hO hO' v
      (fun i => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)) (hs i)) hv
    change momTri (frameCubicWeights (rotatedHermFrame O hO hO')) v v v≤_ at hb
    conv_lhs => rw [hscale,momTri_scale]
    have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.sqrt_nonneg d) 3)
    change r^3*momTri (frameCubicWeights (rotatedHermFrame O hO hO')) v v v≤d*r/(4*Real.sqrt 8)
    calc
      _ ≤ r^3*(1/(4*Real.sqrt 8)) := hmul
      _ = _ := by rw [pow_succ,hr2]; ring

/-- Actual third Haar moment bound, using the SVD of the actual 8 by 8
coefficient matrix. All hypotheses of the scalar certificate are now
supplied by the preceding matrix, frame and Haar theorems. -/
theorem adjTest_sharp_third (H : R8Matrix) :
    (∫ U : U3,adjTest H U^3 ∂u3Haar)≤
      2*(frobSq H/8)*Real.sqrt (frobSq H/8) := by
  obtain ⟨L,R,s,hs,hL,hL',hR,hR',hH⟩ := real_svd_eight H
  let EL := rotatedHermFrame L hL hL'
  let ER := rotatedHermFrame R hR hR'
  let D := fun (E : HermFrame) (p : AdjTriple) => frameD E p.1 p.2.1 p.2.2/Real.sqrt (20/3)
  let F := fun (E : HermFrame) (p : AdjTriple) => frameF E p.1 p.2.1 p.2.2/Real.sqrt 12
  have he := adjTest_third_contractions H
  rw [cubeContraction_svd H L R s traceD hH,cubeContraction_svd H L R s traceF hH] at he
  simp_rw [cubeLift_traceD L hL hL',cubeLift_traceD R hR hR',
    cubeLift_traceF L hL hL',cubeLift_traceF R hR hR'] at he
  rw [he,← Finset.sum_add_distrib]
  have hterm (p : AdjTriple) :
      cubeS s p*D EL p*D ER p+cubeS s p*F EL p*F ER p≤
        (cubeS s p*(D EL p^2+F EL p^2)+cubeS s p*(D ER p^2+F ER p^2))/2 := by
    have hz : 0≤cubeS s p := mul_nonneg (hs _) (mul_nonneg (hs _) (hs _))
    have ht : 0≤(D EL p-D ER p)^2+(F EL p-F ER p)^2 := by positivity
    have hh := mul_nonneg hz ht
    nlinarith only [hh]
  have hsum := Finset.sum_le_sum (fun p (_ : p∈Finset.univ) => hterm p)
  change (∑ p : AdjTriple,cubeS s p*D EL p*D ER p+cubeS s p*F EL p*F ER p)≤_ 
  apply hsum.trans
  have hsq (E : HermFrame) (p : AdjTriple) :
      D E p^2+F E p^2=frameCubicWeights E p.1 p.2.1 p.2.2 := by
    unfold D F frameCubicWeights frameDWeight frameFWeight
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤20/3),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤12)]
  have hsums (E : HermFrame) :
      (∑ p : AdjTriple,cubeS s p*(D E p^2+F E p^2))=
      momTri (frameCubicWeights E) s s s := by
    simp_rw [hsq]
    simp only [Fintype.sum_prod_type,momTri,cubeS]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  conv_lhs => simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
  rw [hsums EL,hsums ER,frobSq_svd H L R s hL hR hH]
  have hBL := rotated_frame_sharp_homogeneous L hL hL' s hs
  have hBR := rotated_frame_sharp_homogeneous R hR hR' s hs
  change momTri (frameCubicWeights EL) s s s≤_ at hBL
  change momTri (frameCubicWeights ER) s s s≤_ at hBR
  have hd : 0≤∑ i : Fin 8,s i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [Real.sqrt_div hd (8:ℝ)]
  calc
    (momTri (frameCubicWeights EL) s s s + momTri (frameCubicWeights ER) s s s) * (2 : ℝ)⁻¹
      ≤ ((∑ i : Fin 8, s i ^ 2) * Real.sqrt (∑ i : Fin 8, s i ^ 2) / (4 * Real.sqrt 8) +
          (∑ i : Fin 8, s i ^ 2) * Real.sqrt (∑ i : Fin 8, s i ^ 2) / (4 * Real.sqrt 8)) * (2 : ℝ)⁻¹ := by
        linarith only [hBL, hBR]
    _ = 2 * ((∑ i : Fin 8, s i ^ 2) / 8) * (Real.sqrt (∑ i : Fin 8, s i ^ 2) / Real.sqrt 8) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

end QutritWernerHolevo
