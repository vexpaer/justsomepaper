import CauchyEvenHessian

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

def rectangularDerivative {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  fun i j => normalizedCauchy a d b c i j/(b j-a i)

def oddCauchyDerivative {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i => Fin.lastCases 0 (rectangularDerivative a d b c i)

def padDisplacement {n : ℕ} (w : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.lastCases 0 w

@[simp] theorem oddDerivative_last {n : ℕ} (a d : Fin (n+1) → ℝ)
    (b c : Fin n → ℝ) (i : Fin (n+1)) :
    oddCauchyDerivative a d b c i (Fin.last n)=0 := by simp [oddCauchyDerivative]

@[simp] theorem oddDerivative_actual {n : ℕ} (a d : Fin (n+1) → ℝ)
    (b c : Fin n → ℝ) (i : Fin (n+1)) (j : Fin n) :
    oddCauchyDerivative a d b c i j.castSucc=rectangularDerivative a d b c i j := by
  simp [oddCauchyDerivative]

@[simp] theorem padDisplacement_actual {n : ℕ} (w : Fin n → ℝ) (j : Fin n) :
    padDisplacement w j.castSucc=w j := by simp [padDisplacement]

theorem rectangularDerivative_sq {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j) (i : Fin p) (j : Fin q) :
    (rectangularDerivative a d b c i j)^2=d i*c j/(b j-a i)^4 := by
  unfold rectangularDerivative normalizedCauchy
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (hd i).le,Real.sq_sqrt (hc j).le]
  by_cases hz : b j-a i = 0
  · simp [hz]
  · field_simp [hz] <;> ring

theorem odd_left_coefficient {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (i j : Fin (n+1)) :
    (oddCauchyDerivative a d b c*(augmentedCauchy a d b c)ᵀ) i j =
      Real.sqrt (d i)*Real.sqrt (d j)*rowMoment a b c i j := by
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  simp only [Matrix.transpose_apply,oddDerivative_actual,oddDerivative_last,zero_mul,add_zero,
    augmentedCauchy_column_actual]
  unfold rowMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold rectangularDerivative normalizedCauchy
  calc
    _ = Real.sqrt (d i)*Real.sqrt (d j)*(Real.sqrt (c k))^2/
      ((b k-a i)^2*(b k-a j)) := by
        simp only [div_eq_mul_inv,_root_.mul_inv_rev,pow_two]
        ring
    _ = _ := by rw [Real.sq_sqrt (hc k).le]; ring

theorem odd_left_pair_product {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hdis : ∀ s r, b s ≠ a r)
    (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-1)
    (i j : Fin (n+1)) (hij : i ≠ j) :
    pairProduct (oddCauchyDerivative a d b c*(augmentedCauchy a d b c)ᵀ) i j =
      -1/(a i-a j)^2 := by
  unfold pairProduct
  rw [odd_left_coefficient a d b c hc i j,odd_left_coefficient a d b c hc j i,
    rowMoment_offdiag a d b c hdis ha 1 hrow i j hij,
    rowMoment_offdiag a d b c hdis ha 1 hrow j i hij.symm]
  have hne : a i-a j ≠ 0 := sub_ne_zero.mpr (fun h => hij (ha h))
  have hne' : a j-a i ≠ 0 := sub_ne_zero.mpr (fun h => hij.symm (ha h))
  have he : (Real.sqrt (d i)*Real.sqrt (d j)*(1/(d i*(a i-a j))))*
      (Real.sqrt (d j)*Real.sqrt (d i)*(1/(d j*(a j-a i)))) =
      ((Real.sqrt (d i))^2*(Real.sqrt (d j))^2)/
        (d i*(a i-a j)*(d j*(a j-a i))) := by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
  rw [he,Real.sq_sqrt (hd i).le,Real.sq_sqrt (hd j).le]
  field_simp [(hd i).ne',(hd j).ne',hne,hne'] <;> ring


theorem odd_right_coefficient_raw {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (s t : Fin n) (hst : s ≠ t) :
    ((normalizedCauchy a d b c)ᵀ*rectangularDerivative a d b c) s t =
      Real.sqrt (c s)*Real.sqrt (c t)/(c t*(b s-b t)) := by
  have hne : b s-b t ≠ 0 := sub_ne_zero.mpr (fun h => hst (hb h))
  have hcross := cauchy_offdiag_zero a d (b s) (b t) (hdis s) (hdis t)
    (fun h => hst (hb h)) (by rw [hcol s,hcol t])
  have h : (b s-b t)*(∑ i, d i/((b s-a i)*(b t-a i)^2)) =
      (∑ i, d i/(b t-a i)^2)-(∑ i, d i/((b s-a i)*(b t-a i))) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [sub_ne_zero.mpr (hdis s i),sub_ne_zero.mpr (hdis t i)] <;> ring
  rw [hnorm,hcross,sub_zero] at h
  have he : (∑ i, d i/((b s-a i)*(b t-a i)^2))=1/(c t*(b s-b t)) := by
    calc
      _ = ((b s-b t)*(∑ i, d i/((b s-a i)*(b t-a i)^2)))/(b s-b t) := by
        field_simp [hne]
      _ = _ := by rw [h]; simp only [div_eq_mul_inv,_root_.mul_inv_rev,one_mul]; ring
  calc
    _ = Real.sqrt (c s)*Real.sqrt (c t)*(∑ i, d i/((b s-a i)*(b t-a i)^2)) := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.transpose_apply]
      unfold rectangularDerivative normalizedCauchy
      calc
        _ = (Real.sqrt (d i))^2*Real.sqrt (c s)*Real.sqrt (c t)/
          ((b s-a i)*(b t-a i)^2) := by
            simp only [div_eq_mul_inv,_root_.mul_inv_rev,pow_two]
            ring
        _ = _ := by rw [Real.sq_sqrt (hd i).le]; ring
    _ = _ := by rw [he]; ring


theorem odd_right_pair_product_raw {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (s t : Fin n) (hst : s ≠ t) :
    pairProduct ((normalizedCauchy a d b c)ᵀ*rectangularDerivative a d b c) s t =
      -1/(b s-b t)^2 := by
  unfold pairProduct
  rw [odd_right_coefficient_raw a d b c hd hb hdis hcol hnorm s t hst,
    odd_right_coefficient_raw a d b c hd hb hdis hcol hnorm t s hst.symm]
  have hn : b s-b t ≠ 0 := sub_ne_zero.mpr (fun h => hst (hb h))
  have hn' : b t-b s ≠ 0 := sub_ne_zero.mpr (fun h => hst.symm (hb h))
  have he : (Real.sqrt (c s)*Real.sqrt (c t)/(c t*(b s-b t)))*
      (Real.sqrt (c t)*Real.sqrt (c s)/(c s*(b t-b s))) =
      ((Real.sqrt (c s))^2*(Real.sqrt (c t))^2)/
        (c t*(b s-b t)*(c s*(b t-b s))) := by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
  rw [he,Real.sq_sqrt (hc s).le,Real.sq_sqrt (hc t).le]
  field_simp [(hc s).ne',(hc t).ne',hn,hn'] <;> ring


theorem odd_right_actual {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (s t : Fin n) :
    ((augmentedCauchy a d b c)ᵀ*oddCauchyDerivative a d b c) s.castSucc t.castSucc =
      ((normalizedCauchy a d b c)ᵀ*rectangularDerivative a d b c) s t := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,augmentedCauchy_column_actual,oddDerivative_actual]

theorem odd_right_last {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (s : Fin (n+1)) :
    ((augmentedCauchy a d b c)ᵀ*oddCauchyDerivative a d b c) s (Fin.last n)=0 := by
  simp [Matrix.mul_apply]

theorem odd_mixed_actual {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hdis : ∀ s r, b s ≠ a r)
    (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-1)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (i : Fin (n+1)) (j : Fin n) :
    mixedProduct (augmentedCauchy a d b c)
      (oddCauchyDerivative a d b c*(augmentedCauchy a d b c)ᵀ*oddCauchyDerivative a d b c)
      i j.castSucc =
      2*(rectangularDerivative a d b c i j)^2-1/(b j-a i)^2 := by
  have hm := mixedMoment_identity a d b c hdis ha (fun i => (hd i).ne')
    (fun j => (hc j).ne') 0 (Or.inl rfl) (by simpa using hrow) hcol hnorm i j
  unfold mixedProduct
  rw [augmentedCauchy_column_actual,Matrix.mul_apply,Finset.mul_sum]
  simp only [oddDerivative_actual]
  have he : (∑ k, normalizedCauchy a d b c i j*
      ((oddCauchyDerivative a d b c*(augmentedCauchy a d b c)ᵀ) i k*
        rectangularDerivative a d b c k j)) =
      (d i*c j/(b j-a i))*(∑ k, d k*rowMoment a b c i k/(b j-a k)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [odd_left_coefficient a d b c hc i k]
    unfold rectangularDerivative normalizedCauchy
    calc
      _ = (Real.sqrt (d i))^2*(Real.sqrt (c j))^2/(b j-a i)*
          ((Real.sqrt (d k))^2*rowMoment a b c i k/(b j-a k)^2) := by
            simp only [div_eq_mul_inv,_root_.mul_inv_rev,pow_two]
            ring
      _ = _ := by rw [Real.sq_sqrt (hd i).le,Real.sq_sqrt (hc j).le,Real.sq_sqrt (hd k).le]
  rw [he,hm,rectangularDerivative_sq a d b c hd hc]
  ring

theorem odd_mixed_last {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (i : Fin (n+1)) :
    mixedProduct (augmentedCauchy a d b c)
      (oddCauchyDerivative a d b c*(augmentedCauchy a d b c)ᵀ*oddCauchyDerivative a d b c)
      i (Fin.last n)=0 := by
  simp [mixedProduct,Matrix.mul_apply]

def oddChargeHessianForm {n : ℕ} (a v : Fin (n+1) → ℝ) (b w : Fin n → ℝ) : ℝ :=
  -(1/2:ℝ)*sameChargeForm a v-(1/2:ℝ)*sameChargeForm b w+
    ∑ i, ∑ j, (v i-w j)^2/(b j-a i)^2

def oddResidueEnergy {n : ℕ} (a d v : Fin (n+1) → ℝ) (b c w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, d i*c j/(b j-a i)^4*(v i-w j)^2

theorem odd_charge_hessian_sos {n : ℕ} (a d v : Fin (n+1) → ℝ) (b c w : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (hsum : ∑ i, d i=1) :
    oddChargeHessianForm a v b w =
      2*frobeniusSq (displacementMatrix (oddCauchyDerivative a d b c) v (padDisplacement w))-
      (((augmentedCauchy a d b c)ᵀ*displacementMatrix (oddCauchyDerivative a d b c) v (padDisplacement w))*
       ((augmentedCauchy a d b c)ᵀ*displacementMatrix (oddCauchyDerivative a d b c) v (padDisplacement w))).trace := by
  let U := augmentedCauchy a d b c
  let C := oddCauchyDerivative a d b c
  let z := padDisplacement w
  have hrow := odd_rational_row_gram a d b c hd hc hb hdis hcol hnorm hsum
  rw [cauchy_sos_difference_form U C v z]
  have hAA : diffForm (pairProduct (C*Uᵀ)) v v = -sameChargeForm a v := by
    unfold diffForm sameChargeForm
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i=j
    · subst j; simp
    · rw [odd_left_pair_product a d b c hd hc ha hdis hrow i j hij]
      ring
  have hBB : diffForm (pairProduct (Uᵀ*C)) z z = -sameChargeForm b w := by
    unfold diffForm sameChargeForm
    rw [Fin.sum_univ_castSucc,← Finset.sum_neg_distrib]
    have hlast : (∑ j, pairProduct (Uᵀ*C) (Fin.last n) j*(z (Fin.last n)-z j)^2)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      change ((Uᵀ*C) (Fin.last n) j*(Uᵀ*C) j (Fin.last n))*_=0
      rw [show (Uᵀ*C) j (Fin.last n)=0 from odd_right_last a d b c j]
      ring
    rw [hlast,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc,← Finset.sum_neg_distrib]
    have hzero : pairProduct (Uᵀ*C) i.castSucc (Fin.last n)=0 := by
      unfold pairProduct
      rw [show (Uᵀ*C) i.castSucc (Fin.last n)=0 from odd_right_last a d b c i.castSucc]
      ring
    rw [hzero,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i=j
    · subst j; simp
    · unfold pairProduct
      rw [show (Uᵀ*C) i.castSucc j.castSucc =
        ((normalizedCauchy a d b c)ᵀ*rectangularDerivative a d b c) i j from odd_right_actual a d b c i j,
        show (Uᵀ*C) j.castSucc i.castSucc =
        ((normalizedCauchy a d b c)ᵀ*rectangularDerivative a d b c) j i from odd_right_actual a d b c j i]
      have h := odd_right_pair_product_raw a d b c hd hc hb hdis hcol hnorm i j hij
      unfold pairProduct at h
      rw [h]
      simp only [z,padDisplacement_actual]
      ring
  have hAB : 2*diffForm (entrySquare C) v z-
      diffForm (mixedProduct U (C*Uᵀ*C)) v z=
      ∑ i, ∑ j, (v i-w j)^2/(b j-a i)^2 := by
    unfold diffForm
    simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    have hlast : 2*(entrySquare C i (Fin.last n)*(v i-z (Fin.last n))^2)-
        mixedProduct U (C*Uᵀ*C) i (Fin.last n)*(v i-z (Fin.last n))^2=0 := by
      simp [entrySquare,C,U,odd_mixed_last]
    rw [hlast,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [show mixedProduct U (C*Uᵀ*C) i j.castSucc =
      2*(rectangularDerivative a d b c i j)^2-1/(b j-a i)^2 from
      odd_mixed_actual a d b c hd hc ha hdis hrow hcol hnorm i j]
    simp only [entrySquare,C,oddDerivative_actual,z,padDisplacement_actual]
    ring
  rw [hAA,hBB]
  unfold oddChargeHessianForm
  linarith only [hAB]

theorem odd_charge_hessian_lower {n : ℕ} (a d v : Fin (n+1) → ℝ) (b c w : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (hsum : ∑ i, d i=1) :
    oddResidueEnergy a d v b c w ≤ oddChargeHessianForm a v b w := by
  rw [odd_charge_hessian_sos a d v b c w hd hc ha hb hdis hcol hnorm hsum]
  have h := cauchy_matrix_lower_bound (augmentedCauchy a d b c)
    (displacementMatrix (oddCauchyDerivative a d b c) v (padDisplacement w))
    (augmentedCauchy_row_gram a d b c hd hc hb hdis hcol hnorm hsum)
  rw [displacement_frobenius] at h
  have he : (∑ i, ∑ j, (oddCauchyDerivative a d b c i j)^2*(v i-padDisplacement w j)^2)=
      oddResidueEnergy a d v b c w := by
    unfold oddResidueEnergy
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    simp only [oddDerivative_last,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,add_zero,
      oddDerivative_actual,padDisplacement_actual]
    simp_rw [rectangularDerivative_sq a d b c hd hc]
  rw [he] at h
  simpa only [displacement_frobenius,he] using h

def oddFirstResidue {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  poleResidue a (rootPolynomial b) i

def oddSecondResidue {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ) (j : Fin n) : ℝ :=
  -poleResidue b (rootPolynomial a) j

theorem odd_interlaced_disjoint {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (ha : StrictMono a) (hleft : ∀ j, a j.castSucc < b j)
    (hright : ∀ j, b j < a j.succ) (j : Fin n) (i : Fin (n+1)) :
    b j ≠ a i := by
  rcases lt_or_ge j.castSucc i with h | h
  · have hs : j.succ ≤ i := by
      change j.val+1 ≤ i.val
      change j.val < i.val at h
      omega
    exact ((hright j).trans_le (ha.monotone hs)).ne
  · exact ((ha.monotone h).trans_lt (hleft j)).ne'

theorem odd_interlaced_hessian_lower {n : ℕ} (a v : Fin (n+1) → ℝ) (b w : Fin n → ℝ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hleft : ∀ j, a j.castSucc < b j) (hright : ∀ j, b j < a j.succ) :
    oddResidueEnergy a (oddFirstResidue a b) v b (oddSecondResidue a b) w ≤
      oddChargeHessianForm a v b w := by
  have hdis := odd_interlaced_disjoint a b ha hleft hright
  apply odd_charge_hessian_lower a (oddFirstResidue a b) v b (oddSecondResidue a b) w
    (fun i => odd_a_residue_pos a b ha hleft hright i)
    (fun j => neg_pos.mpr (odd_b_residue_neg a b ha hb hleft hright j))
    ha.injective hb.injective hdis
  · intro j
    exact odd_root_partialFraction a b ha.injective j (hdis j)
  · intro j
    unfold oddFirstResidue oddSecondResidue
    rw [odd_root_squared_sum a b ha.injective hb.injective j (hdis j)]
    ring
  · exact odd_residue_sum_one a b ha.injective

end
end BarryKevrekidis.Spectral
