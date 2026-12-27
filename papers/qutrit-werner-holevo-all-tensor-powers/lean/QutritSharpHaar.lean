import QutritRotatedMarginals
import QutritHaarThird

open scoped BigOperators Matrix Kronecker
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

noncomputable def frobSq (H : R8Matrix) : ℝ :=
  ∑ i : Fin 8,∑ j : Fin 8,H i j^2

theorem frobSq_nonneg (H : R8Matrix) : 0≤frobSq H :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem frobSq_trace (H : R8Matrix) : frobSq H=Matrix.trace (Hᵀ*H) := by
  unfold frobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  exact Finset.sum_comm

theorem frobSq_svd (H L R : R8Matrix) (s : MomVec)
    (hL : Lᵀ*L=1) (hR : Rᵀ*R=1)
    (h : H=L*Matrix.diagonal s*Rᵀ) :
    frobSq H=∑ i : Fin 8,s i^2 := by
  rw [frobSq_trace,h]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose]
  have he : (R*(Matrix.diagonal s*Lᵀ))*(L*Matrix.diagonal s*Rᵀ)=
      R*(Matrix.diagonal s*Matrix.diagonal s)*Rᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L,hL,Matrix.one_mul]
  rw [he,Matrix.trace_mul_comm,← Matrix.mul_assoc Rᵀ R,hR,Matrix.one_mul]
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
  rw [← Matrix.dotProduct_transpose_mulVec]
  unfold dotProduct
  simp only [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem adjTest_third_contractions (H : R8Matrix) :
    (∫ U : U3,adjTest H U^3 ∂u3Haar)=cubeContraction H traceD+cubeContraction H traceF := by
  rw [adjTest_third_moment]
  unfold cubeContraction cubeLift
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rcases p with ⟨p1,p2,p3⟩
  rcases q with ⟨q1,q2,q3⟩
  dsimp only
  simp only [Matrix.kroneckerMap_apply]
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
  change O a i*(O b j*O c k)*(normTraceRe a b c*(Real.sqrt (20/3))⁻¹)=
    O a i*O b j*O c k*normTraceRe a b c*(Real.sqrt (20/3))⁻¹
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
  change O a i*(O b j*O c k)*(normTraceIm a b c*(Real.sqrt 12)⁻¹)=
    O a i*O b j*O c k*normTraceIm a b c*(Real.sqrt 12)⁻¹
  ring

noncomputable def frameCubicWeights (E : HermFrame) : MomTensor :=
  fun i j k => frameDWeight E i j k+frameFWeight E i j k

private theorem pair_amgm_bound (c a1 b1 a2 b2 : ℝ) (hc : 0 ≤ c) :
    c*a1*a2+c*b1*b2≤(c*(a1^2+b1^2)+c*(a2^2+b2^2))/2 := by
  have h1 : 0≤(a1-a2)^2+(b1-b2)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0≤c*((a1-a2)^2+(b1-b2)^2) := mul_nonneg hc h1
  have h3 : (c*(a1^2+b1^2)+c*(a2^2+b2^2))/2-(c*a1*a2+c*b1*b2)=
      c*((a1-a2)^2+(b1-b2)^2)/2 := by ring
  linarith [h2, h3]

private theorem adjTriple_amgm_sum
    (c a1 b1 a2 b2 : AdjTriple → ℝ) (hc : ∀ p, 0 ≤ c p) :
    (∑ p : AdjTriple, (c p * a1 p * a2 p + c p * b1 p * b2 p)) ≤
      ((∑ p : AdjTriple, c p * (a1 p ^ 2 + b1 p ^ 2)) +
       (∑ p : AdjTriple, c p * (a2 p ^ 2 + b2 p ^ 2))) * (2 : ℝ)⁻¹ := by
  calc (∑ p : AdjTriple, (c p * a1 p * a2 p + c p * b1 p * b2 p))
      ≤ ∑ p : AdjTriple,
          (c p * (a1 p ^ 2 + b1 p ^ 2) + c p * (a2 p ^ 2 + b2 p ^ 2)) * (2 : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p _
        simpa only [div_eq_mul_inv] using
          pair_amgm_bound (c p) (a1 p) (b1 p) (a2 p) (b2 p) (hc p)
    _ = ((∑ p : AdjTriple, c p * (a1 p ^ 2 + b1 p ^ 2)) +
         (∑ p : AdjTriple, c p * (a2 p ^ 2 + b2 p ^ 2))) * (2 : ℝ)⁻¹ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]

private theorem sum_bound_combine (x y b : ℝ) (hx : x ≤ b) (hy : y ≤ b) :
    (x+y)*(2:ℝ)⁻¹≤b := by
  have hxy : x+y≤b+b := add_le_add hx hy
  have hmul : (x+y)*(2:ℝ)⁻¹≤(b+b)*(2:ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right hxy (by norm_num)
  have heq : (b+b)*(2:ℝ)⁻¹=b := by ring
  rwa [heq] at hmul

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
      exact sq_eq_zero_iff.mp hi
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
    change momTri (frameCubicWeights (rotatedHermFrame O hO hO')) v v v≤1/(4*Real.sqrt 8) at hb
    have hms : momTri (frameCubicWeights (rotatedHermFrame O hO hO')) s s s=
        r^3*momTri (frameCubicWeights (rotatedHermFrame O hO hO')) v v v := by
      conv_lhs => rw [hscale]
      exact momTri_scale _ v r
    rw [hms]
    have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.sqrt_nonneg d) 3)
    have heq : r^3*(1/(4*Real.sqrt 8))=d*r/(4*Real.sqrt 8) := by
      rw [pow_succ,hr2]
      ring
    rwa [heq] at hmul

/-- Actual third Haar moment bound, using the SVD of the actual 8 by 8
coefficient matrix. All hypotheses of the scalar certificate are now
supplied by the preceding matrix, frame and Haar theorems. -/
theorem adjTest_sharp_third (H : R8Matrix) :
    (∫ U : U3,adjTest H U^3 ∂u3Haar)≤
      2*(frobSq H/8)*Real.sqrt (frobSq H/8) := by
  obtain ⟨L,R,s,hs,hL,hL',hR,hR',hH⟩ := real_svd_eight H
  have he := adjTest_third_contractions H
  rw [cubeContraction_svd H L R s traceD hH,cubeContraction_svd H L R s traceF hH] at he
  simp_rw [cubeLift_traceD L hL hL',cubeLift_traceD R hR hR',
    cubeLift_traceF L hL hL',cubeLift_traceF R hR hR'] at he
  rw [he,← Finset.sum_add_distrib]
  have hsq_step (E : HermFrame) (p : AdjTriple) :
      (frameD E p.1 p.2.1 p.2.2/Real.sqrt (20/3))^2+
        (frameF E p.1 p.2.1 p.2.2/Real.sqrt 12)^2=
        frameCubicWeights E p.1 p.2.1 p.2.2 := by
    unfold frameCubicWeights frameDWeight frameFWeight
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤20/3),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤12)]
  have hsum_eq (E : HermFrame) :
      (∑ p : AdjTriple,cubeS s p*frameCubicWeights E p.1 p.2.1 p.2.2)=
      momTri (frameCubicWeights E) s s s := by
    simp only [Fintype.sum_prod_type,momTri,cubeS]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hstep := adjTriple_amgm_sum (cubeS s)
    (fun p => frameD (rotatedHermFrame L hL hL') p.1 p.2.1 p.2.2 / Real.sqrt (20 / 3))
    (fun p => frameF (rotatedHermFrame L hL hL') p.1 p.2.1 p.2.2 / Real.sqrt 12)
    (fun p => frameD (rotatedHermFrame R hR hR') p.1 p.2.1 p.2.2 / Real.sqrt (20 / 3))
    (fun p => frameF (rotatedHermFrame R hR hR') p.1 p.2.1 p.2.2 / Real.sqrt 12)
    (fun p => mul_nonneg (hs p.1) (mul_nonneg (hs p.2.1) (hs p.2.2)))
  simp_rw [hsq_step] at hstep
  rw [hsum_eq, hsum_eq] at hstep
  apply hstep.trans
  rw [frobSq_svd H L R s hL hR hH]
  have hd : 0≤∑ i : Fin 8,s i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [Real.sqrt_div hd (8:ℝ)]
  have hBL := rotated_frame_sharp_homogeneous L hL hL' s hs
  have hBR := rotated_frame_sharp_homogeneous R hR hR' s hs
  have hcomb := sum_bound_combine _ _ _ hBL hBR
  have hrhs : (∑ i : Fin 8,s i^2)*Real.sqrt (∑ i : Fin 8,s i^2)/(4*Real.sqrt 8)=
      2*((∑ i : Fin 8,s i^2)/8)*(Real.sqrt (∑ i : Fin 8,s i^2)/Real.sqrt 8) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rwa [hrhs] at hcomb

end QutritWernerHolevo
