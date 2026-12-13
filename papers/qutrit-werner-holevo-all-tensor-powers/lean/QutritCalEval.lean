import QutritCalibration
import QutritUnitary

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def calVec (U : U3Matrix) (p : Coord) : ℂ := U p.1 p.2

noncomputable def calEval (T : CubicCoeffs) (U : U3Matrix) : ℂ :=
  ∑ r : Coord,∑ s : Coord,∑ t : Coord,T r s t*calVec U r*calVec U s*calVec U t

private lemma calEval_add (A B : CubicCoeffs) (U : U3Matrix) :
    calEval (fun r s t => A r s t + B r s t) U = calEval A U + calEval B U := by
  simp only [calEval, add_mul, Finset.sum_add_distrib]

private lemma calEval_sub (A B : CubicCoeffs) (U : U3Matrix) :
    calEval (fun r s t => A r s t - B r s t) U = calEval A U - calEval B U := by
  simp only [calEval, sub_mul, Finset.sum_sub_distrib]

private lemma calEval_smul (c : ℂ) (A : CubicCoeffs) (U : U3Matrix) :
    calEval (fun r s t => c * A r s t) U = c * calEval A U := by
  simp only [calEval, Finset.mul_sum, mul_assoc]

private lemma calEval_div_const (A : CubicCoeffs) (c : ℂ) (U : U3Matrix) :
    calEval (fun r s t => A r s t / c) U = calEval A U / c := by
  have h : (fun r s t => A r s t / c) = (fun r s t => c⁻¹ * A r s t) := by
    funext r s t; ring
  rw [h, calEval_smul, div_eq_inv_mul]

private lemma sum_eps_fin3 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (eps i.val j.val k.val : ℂ) * f i j k) =
      f 0 1 2 - f 0 2 1 - f 1 0 2 + f 1 2 0 + f 2 0 1 - f 2 1 0 := by
  simp only [Fin.sum_univ_three]
  norm_num [eps]
  ring

private lemma sum_eps_det (U : U3Matrix) (i j k : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (eps a.val b.val c.val : ℂ) * (U i a * U j b * U k c)) =
      (eps i.val j.val k.val : ℂ) * U.det := by
  rw [sum_eps_fin3]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [eps, Matrix.det_fin_three] <;> ring

theorem calEval_det (U : U3Matrix) : calEval detCoeffs U=U.det := by
  have h1 : calEval detCoeffs U =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (eps i.val j.val k.val : ℂ) *
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (eps a.val b.val c.val : ℂ) * (U i a * U j b * U k c))) / 6 := by
    unfold calEval detCoeffs calVec ePair
    simp only [Fintype.sum_prod_type, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ c : Fin 3,
            (eps i.val j.val k.val : ℂ) * (eps a.val b.val c.val : ℂ) *
              (U i a * U j b * U k c) * (6 : ℂ)⁻¹ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro c _
        ring
      _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (eps i.val j.val k.val : ℂ) * (eps a.val b.val c.val : ℂ) *
              (U i a * U j b * U k c) * (6 : ℂ)⁻¹ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro j _
        exact Finset.sum_comm
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (eps i.val j.val k.val : ℂ) * (eps a.val b.val c.val : ℂ) *
              (U i a * U j b * U k c) * (6 : ℂ)⁻¹ := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (eps i.val j.val k.val : ℂ) * (eps a.val b.val c.val : ℂ) *
              (U i a * U j b * U k c) * (6 : ℂ)⁻¹ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _
        ring
  rw [h1]
  simp_rw [sum_eps_det]
  rw [sum_eps_fin3]
  norm_num [eps]
  ring

noncomputable def calAdjugate (U : U3Matrix) : U3Matrix :=
  fun a i => (∑ s : Coord,∑ t : Coord,
    (ePair (i,a) s t:ℂ)*calVec U s*calVec U t)/2

private lemma sum_eps_pair_fin3 (i : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ j : Fin 3, ∑ k : Fin 3, (eps i.val j.val k.val : ℂ) * f j k) =
      if i = 0 then f 1 2 - f 2 1
      else if i = 1 then f 2 0 - f 0 2
      else f 0 1 - f 1 0 := by
  fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num [eps] <;> ring

private lemma calAdjugate_apply_sum (U : U3Matrix) (a i : Fin 3) :
    calAdjugate U a i =
      (∑ j : Fin 3, ∑ k : Fin 3, (eps i.val j.val k.val : ℂ) *
        ∑ b : Fin 3, ∑ c : Fin 3, (eps a.val b.val c.val : ℂ) * (U j b * U k c)) / 2 := by
  unfold calAdjugate calVec ePair
  simp only [Fintype.sum_prod_type, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ j : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ c : Fin 3,
          (eps i.val j.val k.val : ℂ) * (eps a.val b.val c.val : ℂ) *
            (U j b * U k c) * (2 : ℂ)⁻¹ := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro c _
      ring
    _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (eps i.val j.val k.val : ℂ) * (eps a.val b.val c.val : ℂ) *
            (U j b * U k c) * (2 : ℂ)⁻¹ := by
      apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      ring

theorem calAdjugate_mul (U : U3Matrix) :
    calAdjugate U*U=U.det • (1:U3Matrix) := by
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.det_fin_three]
  simp only [calAdjugate_apply_sum, sum_eps_pair_fin3]
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

theorem calAdjugate_unitary (U : U3) :
    calAdjugate U=(U:U3Matrix).det • (U:U3Matrix)ᴴ := by
  calc
    _ = (calAdjugate U*(U:U3Matrix))*(U:U3Matrix)ᴴ := by
      rw [Matrix.mul_assoc,u3_left_unitary,Matrix.mul_one]
    _ = _ := by rw [calAdjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem calPair_swap23 (r s t : Coord) : ePair r s t=ePair r t s := by
  have h : ∀ a b c : Fin 3, eps a.val b.val c.val = -eps a.val c.val b.val := by decide
  unfold ePair
  rw [h r.1 s.1 t.1, h r.2 s.2 t.2]
  ring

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
    change calEval (fun r s t =>
      ((∑ a : Coord, (ePair a s t : ℂ) * H a r) +
       (∑ a : Coord, (ePair r a t : ℂ) * H a s) +
       (∑ a : Coord, (ePair r s a : ℂ) * H a t)) / 6) U = _
    rw [calEval_div_const, calEval_add, calEval_add]
    rfl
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
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro t _
        apply Finset.sum_congr rfl; intro a _
        ring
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
    rw [calEval_sub, calEval_sub, calEval_smul, calEval_smul]
  rw [h,calEval_det,calEval_derivative_unitary]
  have hd := calDet_unitary U
  calc
    _ = star (U:U3Matrix).det*calEval T U-
        P*(star (U:U3Matrix).det*(U:U3Matrix).det)*(1+2*calQuadratic H U) := by ring
    _ = _ := by rw [hd,mul_one]

end QutritWernerHolevo
