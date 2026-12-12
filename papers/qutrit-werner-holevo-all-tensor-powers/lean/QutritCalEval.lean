import QutritCalibration
import QutritUnitary

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def calVec (U : U3Matrix) (p : Coord) : ℂ := U p.1 p.2

noncomputable def calEval (T : CubicCoeffs) (U : U3Matrix) : ℂ :=
  ∑ r : Coord,∑ s : Coord,∑ t : Coord,T r s t*calVec U r*calVec U s*calVec U t

theorem calEval_det (U : U3Matrix) : calEval detCoeffs U=U.det := by
  simp only [calEval,calVec,detCoeffs,Fintype.sum_prod_type,Fin.sum_univ_three,
    ePair,eps,Matrix.det_fin_three]
  norm_num
  ring

noncomputable def calAdjugate (U : U3Matrix) : U3Matrix :=
  fun a i => (∑ s : Coord,∑ t : Coord,
    (ePair (i,a) s t:ℂ)*calVec U s*calVec U t)/2

theorem calAdjugate_mul (U : U3Matrix) :
    calAdjugate U*U=U.det • (1:U3Matrix) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [calAdjugate,calVec,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_three,ePair,eps,Matrix.det_fin_three] <;>
    norm_num <;> ring

theorem calAdjugate_unitary (U : U3) :
    calAdjugate U=(U:U3Matrix).det • (U:U3Matrix)ᴴ := by
  calc
    _ = (calAdjugate U*(U:U3Matrix))*(U:U3Matrix)ᴴ := by
      rw [Matrix.mul_assoc,u3_left_unitary,Matrix.mul_one]
    _ = _ := by rw [calAdjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem calPair_swap23 (r s t : Coord) : ePair r s t=ePair r t s := by
  rcases r with ⟨i,a⟩
  rcases s with ⟨j,b⟩
  rcases t with ⟨k,c⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    fin_cases k <;> fin_cases c <;> decide

noncomputable def calDerivativeFirst (H : CoordMatrix) (U : U3Matrix) : ℂ :=
  ∑ r : Coord,∑ s : Coord,∑ t : Coord,
    (∑ a : Coord,(ePair a s t:ℂ)*H a r)*calVec U r*calVec U s*calVec U t

theorem calEval_derivative_three (H : CoordMatrix) (U : U3Matrix) :
    calEval (detDerivativeCoeffs H) U=calDerivativeFirst H U/2 := by
  let F := calDerivativeFirst H U
  have h2 :
      (∑ r : Coord,∑ s : Coord,∑ t : Coord,
        (∑ a : Coord,(ePair r a t:ℂ)*H a s)*calVec U r*calVec U s*calVec U t)=F := by
    unfold F calDerivativeFirst
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    have he : (∑ a : Coord,(ePair s a t:ℂ)*H a r)=
        ∑ a : Coord,(ePair a s t:ℂ)*H a r := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ePair_swap s a t]
    rw [he]
    ring
  have h3 :
      (∑ r : Coord,∑ s : Coord,∑ t : Coord,
        (∑ a : Coord,(ePair r s a:ℂ)*H a t)*calVec U r*calVec U s*calVec U t)=F := by
    unfold F calDerivativeFirst
    calc
      _ = ∑ r : Coord,∑ t : Coord,∑ s : Coord,
          (∑ a : Coord,(ePair r s a:ℂ)*H a t)*calVec U r*calVec U s*calVec U t := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
      _ = ∑ t : Coord,∑ r : Coord,∑ s : Coord,
          (∑ a : Coord,(ePair r s a:ℂ)*H a t)*calVec U r*calVec U s*calVec U t :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        have he : (∑ a : Coord,(ePair s t a:ℂ)*H a r)=
            ∑ a : Coord,(ePair a s t:ℂ)*H a r := by
          apply Finset.sum_congr rfl
          intro a _
          rw [calPair_swap23 s t a,ePair_swap s a t]
        rw [he]
        ring
  have he : calEval (detDerivativeCoeffs H) U =
      (F+(∑ r : Coord,∑ s : Coord,∑ t : Coord,
        (∑ a : Coord,(ePair r a t:ℂ)*H a s)*calVec U r*calVec U s*calVec U t)+
      (∑ r : Coord,∑ s : Coord,∑ t : Coord,
        (∑ a : Coord,(ePair r s a:ℂ)*H a t)*calVec U r*calVec U s*calVec U t))/6 := by
    unfold F calDerivativeFirst calEval detDerivativeCoeffs
    simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro t _
        ring
      · apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro t _
        ring
    · apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      ring
  rw [he,h2,h3]
  ring

theorem calDerivativeFirst_adjugate (H : CoordMatrix) (U : U3Matrix) :
    calDerivativeFirst H U/2 =
      ∑ r : Coord,∑ a : Coord,calAdjugate U a.2 a.1*H a r*calVec U r := by
  unfold calDerivativeFirst calAdjugate
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ r : Coord,∑ s : Coord,∑ t : Coord,∑ a : Coord,
      ((ePair a s t:ℂ)*H a r*calVec U r*calVec U s*calVec U t)*(2:ℂ)⁻¹ := by
        rfl
    _ = ∑ r : Coord,∑ s : Coord,∑ a : Coord,∑ t : Coord,
      ((ePair a s t:ℂ)*H a r*calVec U r*calVec U s*calVec U t)*(2:ℂ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        exact Finset.sum_comm
    _ = ∑ r : Coord,∑ a : Coord,∑ s : Coord,∑ t : Coord,
      ((ePair a s t:ℂ)*H a r*calVec U r*calVec U s*calVec U t)*(2:ℂ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring

noncomputable def calQuadratic (H : CoordMatrix) (U : U3Matrix) : ℂ :=
  ∑ a : Coord,∑ r : Coord,star (calVec U a)*H a r*calVec U r

theorem calEval_derivative_unitary (H : CoordMatrix) (U : U3) :
    calEval (detDerivativeCoeffs H) U=(U:U3Matrix).det*calQuadratic H U := by
  rw [calEval_derivative_three,calDerivativeFirst_adjugate,calAdjugate_unitary]
  unfold calQuadratic
  rw [Finset.sum_comm]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply,Finset.mul_sum,calVec]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem calDet_unitary (U : U3) :
    star (U:U3Matrix).det*(U:U3Matrix).det=1 := by
  have h := congrArg Matrix.det (u3_right_unitary U)
  simpa [Matrix.det_mul,Matrix.det_conjTranspose] using h

theorem calEval_residual (T : CubicCoeffs) (P : ℂ) (H : CoordMatrix) (U : U3) :
    star (U:U3Matrix).det *
      calEval (fun r s t => T r s t-P*detCoeffs r s t-2*P*detDerivativeCoeffs H r s t) U =
      star (U:U3Matrix).det*calEval T U-P*(1+2*calQuadratic H U) := by
  have h : calEval (fun r s t => T r s t-P*detCoeffs r s t-2*P*detDerivativeCoeffs H r s t) U =
      calEval T U-P*calEval detCoeffs U-2*P*calEval (detDerivativeCoeffs H) U := by
    unfold calEval
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring
    · apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring
  rw [h,calEval_det,calEval_derivative_unitary]
  have hd := calDet_unitary U
  calc
    _ = star (U:U3Matrix).det*calEval T U-
        P*(star (U:U3Matrix).det*(U:U3Matrix).det)*(1+2*calQuadratic H U) := by ring
    _ = _ := by rw [hd,mul_one]

end QutritWernerHolevo
