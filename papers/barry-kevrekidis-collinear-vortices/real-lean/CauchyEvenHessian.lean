import CauchyDifference
import CauchyOrthogonal
import CauchyRoots
import CauchyCoefficients

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

def evenCauchyDerivative {n : ℕ} (a d b c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => normalizedCauchy a d b c i j/(b j-a i)

def sameChargeForm {n : ℕ} (a v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (v i-v j)^2/(a i-a j)^2

def oppositeChargeForm {n : ℕ} (a b v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (v i-w j)^2/(b j-a i)^2

def chargeHessianForm {n : ℕ} (a b v w : Fin n → ℝ) : ℝ :=
  -(1/2:ℝ)*sameChargeForm a v-(1/2:ℝ)*sameChargeForm b w+oppositeChargeForm a b v w

def residueEnergy {n : ℕ} (a d b c v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, d i*c j/(b j-a i)^4*(v i-w j)^2

theorem evenCauchyDerivative_sq {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j) (i j : Fin n) :
    (evenCauchyDerivative a d b c i j)^2=d i*c j/(b j-a i)^4 := by
  unfold evenCauchyDerivative normalizedCauchy
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (hd i).le,Real.sq_sqrt (hc j).le]
  by_cases hz : b j-a i = 0
  · simp [hz]
  · field_simp [hz] <;> ring

theorem cauchy_left_coefficient {n : ℕ} (a d b c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (i j : Fin n) :
    (evenCauchyDerivative a d b c*(normalizedCauchy a d b c)ᵀ) i j =
      Real.sqrt (d i)*Real.sqrt (d j)*rowMoment a b c i j := by
  rw [Matrix.mul_apply]
  unfold rowMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_apply]
  change Real.sqrt (d i)*Real.sqrt (c k)/(b k-a i)/(b k-a i)*
      (Real.sqrt (d j)*Real.sqrt (c k)/(b k-a j)) = _
  calc
    _ = Real.sqrt (d i)*Real.sqrt (d j)*(Real.sqrt (c k))^2/
      ((b k-a i)^2*(b k-a j)) := by
        simp only [div_eq_mul_inv,_root_.mul_inv_rev,pow_two,_root_.mul_inv_rev]
        ring
    _ = _ := by rw [Real.sq_sqrt (hc k).le]; ring

theorem cauchy_left_pair_product {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hdis : ∀ s r, b s ≠ a r)
    (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-0)
    (i j : Fin n) (hij : i ≠ j) :
    pairProduct (evenCauchyDerivative a d b c*(normalizedCauchy a d b c)ᵀ) i j =
      -1/(a i-a j)^2 := by
  unfold pairProduct
  rw [cauchy_left_coefficient a d b c hc i j,cauchy_left_coefficient a d b c hc j i,
    rowMoment_offdiag a d b c hdis ha 0 hrow i j hij,
    rowMoment_offdiag a d b c hdis ha 0 hrow j i hij.symm]
  have hne : a i-a j ≠ 0 := sub_ne_zero.mpr (fun h => hij (ha h))
  have hne' : a j-a i ≠ 0 := sub_ne_zero.mpr (fun h => hij.symm (ha h))
  have he : (Real.sqrt (d i)*Real.sqrt (d j)*(1/(d i*(a i-a j))))*
      (Real.sqrt (d j)*Real.sqrt (d i)*(1/(d j*(a j-a i)))) =
      ((Real.sqrt (d i))^2*(Real.sqrt (d j))^2)/
        (d i*(a i-a j)*(d j*(a j-a i))) := by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
  rw [he,Real.sq_sqrt (hd i).le,Real.sq_sqrt (hd j).le]
  field_simp [(hd i).ne',(hd j).ne',hne,hne'] <;> ring

/-- Right-charge analogue, obtained directly from column inner products. -/
theorem cauchy_right_coefficient {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (s t : Fin n) (hst : s ≠ t) :
    ((normalizedCauchy a d b c)ᵀ*evenCauchyDerivative a d b c) s t =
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
      unfold evenCauchyDerivative normalizedCauchy
      calc
        _ = (Real.sqrt (d i))^2*Real.sqrt (c s)*Real.sqrt (c t)/
          ((b s-a i)*(b t-a i)^2) := by
            simp only [div_eq_mul_inv,_root_.mul_inv_rev,pow_two]
            ring
        _ = _ := by rw [Real.sq_sqrt (hd i).le]; ring
    _ = _ := by rw [he]; ring

theorem cauchy_right_pair_product {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (s t : Fin n) (hst : s ≠ t) :
    pairProduct ((normalizedCauchy a d b c)ᵀ*evenCauchyDerivative a d b c) s t =
      -1/(b s-b t)^2 := by
  unfold pairProduct
  rw [cauchy_right_coefficient a d b c hd hb hdis hcol hnorm s t hst,
    cauchy_right_coefficient a d b c hd hb hdis hcol hnorm t s hst.symm]
  have hn : b s-b t ≠ 0 := sub_ne_zero.mpr (fun h => hst (hb h))
  have hn' : b t-b s ≠ 0 := sub_ne_zero.mpr (fun h => hst.symm (hb h))
  have he : (Real.sqrt (c s)*Real.sqrt (c t)/(c t*(b s-b t)))*
      (Real.sqrt (c t)*Real.sqrt (c s)/(c s*(b t-b s))) =
      ((Real.sqrt (c s))^2*(Real.sqrt (c t))^2)/
        (c t*(b s-b t)*(c s*(b t-b s))) := by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
  rw [he,Real.sq_sqrt (hc s).le,Real.sq_sqrt (hc t).le]
  field_simp [(hc s).ne',(hc t).ne',hn,hn'] <;> ring

theorem cauchy_mixed_product {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hdis : ∀ s r, b s ≠ a r)
    (hrow : ∀ r t, (∑ s, c s/((b s-a r)*(b s-a t))) =
      (if r=t then 1/d r else 0)-0)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (i j : Fin n) :
    mixedProduct (normalizedCauchy a d b c)
      (evenCauchyDerivative a d b c*(normalizedCauchy a d b c)ᵀ*evenCauchyDerivative a d b c) i j =
      2*(evenCauchyDerivative a d b c i j)^2-1/(b j-a i)^2 := by
  have hm := mixedMoment_identity a d b c hdis ha (fun i => (hd i).ne')
    (fun j => (hc j).ne') 1 (Or.inr rfl) (by simpa using hrow) hcol hnorm i j
  unfold mixedProduct
  rw [Matrix.mul_apply,Finset.mul_sum]
  have he : (∑ k, normalizedCauchy a d b c i j*
      ((evenCauchyDerivative a d b c*(normalizedCauchy a d b c)ᵀ) i k*
        evenCauchyDerivative a d b c k j)) =
      (d i*c j/(b j-a i))*(∑ k, d k*rowMoment a b c i k/(b j-a k)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [cauchy_left_coefficient a d b c hc i k]
    unfold evenCauchyDerivative normalizedCauchy
    calc
      _ = (Real.sqrt (d i))^2*(Real.sqrt (c j))^2/(b j-a i)*
          ((Real.sqrt (d k))^2*rowMoment a b c i k/(b j-a k)^2) := by
            simp only [div_eq_mul_inv,_root_.mul_inv_rev,pow_two]
            ring
      _ = _ := by rw [Real.sq_sqrt (hd i).le,Real.sq_sqrt (hc j).le,Real.sq_sqrt (hd k).le]
  rw [he,hm,evenCauchyDerivative_sq a d b c hd hc]
  ring

/-- The actual signed two-charge Hessian quadratic is the orthogonal
Cauchy SOS for square interlaced data. This theorem does not postulate
the desired comparison as a hypothesis. -/
theorem even_charge_hessian_sos {n : ℕ} (a d b c v w : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j) :
    chargeHessianForm a b v w =
      2*frobeniusSq (displacementMatrix (evenCauchyDerivative a d b c) v w)-
      (((normalizedCauchy a d b c)ᵀ*displacementMatrix (evenCauchyDerivative a d b c) v w)*
       ((normalizedCauchy a d b c)ᵀ*displacementMatrix (evenCauchyDerivative a d b c) v w)).trace := by
  let U := normalizedCauchy a d b c
  let C := evenCauchyDerivative a d b c
  have hrow := even_rational_row_gram a d b c hd hc hb hdis hcol hnorm
  rw [cauchy_sos_difference_form U C v w]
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
    · rw [cauchy_left_pair_product a d b c hd hc ha hdis hrow i j hij]
      ring
  have hBB : diffForm (pairProduct (Uᵀ*C)) w w = -sameChargeForm b w := by
    unfold diffForm sameChargeForm
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i=j
    · subst j; simp
    · rw [cauchy_right_pair_product a d b c hd hc hb hdis hcol hnorm i j hij]
      ring
  have hAB : 2*diffForm (entrySquare C) v w-
      diffForm (mixedProduct U (C*Uᵀ*C)) v w=oppositeChargeForm a b v w := by
    unfold diffForm oppositeChargeForm
    simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cauchy_mixed_product a d b c hd hc ha hdis hrow hcol hnorm i j]
    unfold entrySquare
    ring
  rw [hAA,hBB]
  unfold chargeHessianForm
  linarith only [hAB]

theorem even_charge_hessian_lower {n : ℕ} (a d b c v w : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hdis : ∀ s r, b s ≠ a r)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j) :
    residueEnergy a d b c v w ≤ chargeHessianForm a b v w := by
  rw [even_charge_hessian_sos a d b c v w hd hc ha hb hdis hcol hnorm]
  have h := cauchy_matrix_lower_bound (normalizedCauchy a d b c)
    (displacementMatrix (evenCauchyDerivative a d b c) v w)
    (normalizedCauchy_row_gram a d b c hd hc hb hdis 1 hcol hnorm)
  rw [displacement_frobenius] at h
  simp_rw [evenCauchyDerivative_sq a d b c hd hc] at h
  simpa only [residueEnergy,displacement_frobenius,evenCauchyDerivative_sq a d b c hd hc] using h

/-- Concrete positive residues of the square interlaced roots. -/
def evenFirstResidue {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) : ℝ :=
  -poleResidue a (rootPolynomial b) i

def evenSecondResidue {n : ℕ} (a b : Fin n → ℝ) (j : Fin n) : ℝ :=
  poleResidue b (rootPolynomial a) j

theorem even_interlaced_disjoint {n : ℕ} (a b : Fin n → ℝ)
    (ha : StrictMono a) (hab : ∀ i, a i < b i)
    (hba : ∀ i j, i < j → b i < a j) (j i : Fin n) :
    b j ≠ a i := by
  rcases lt_or_ge j i with h | h
  · exact (hba j i h).ne
  · exact ((ha.monotone h).trans_lt (hab j)).ne'

theorem even_interlaced_column_sum {n : ℕ} (a b : Fin n → ℝ)
    (ha : StrictMono a) (hab : ∀ i, a i < b i)
    (hba : ∀ i j, i < j → b i < a j) (j : Fin n) :
    (∑ i, evenFirstResidue a b i/(b j-a i))=1 := by
  unfold evenFirstResidue
  simp_rw [neg_div,Finset.sum_neg_distrib]
  rw [even_root_partialFraction a b ha.injective j (even_interlaced_disjoint a b ha hab hba j)]
  norm_num

theorem even_interlaced_column_norm {n : ℕ} (a b : Fin n → ℝ)
    (ha : StrictMono a) (hab : ∀ i, a i < b i)
    (hba : ∀ i j, i < j → b i < a j) (j : Fin n) :
    (∑ i, evenFirstResidue a b i/(b j-a i)^2)=1/evenSecondResidue a b j := by
  unfold evenFirstResidue evenSecondResidue
  simp_rw [neg_div,Finset.sum_neg_distrib]
  rw [even_root_squared_sum a b ha.injective j (even_interlaced_disjoint a b ha hab hba j)]
  ring

/-- The actual even interlaced two-charge Hessian dominates its concrete
Cauchy residue energy. Only ordinary interlacing/order is assumed. -/
theorem even_interlaced_hessian_lower {n : ℕ} (a b v w : Fin n → ℝ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hab : ∀ i, a i < b i) (hba : ∀ i j, i < j → b i < a j) :
    residueEnergy a (evenFirstResidue a b) b (evenSecondResidue a b) v w ≤
      chargeHessianForm a b v w := by
  apply even_charge_hessian_lower a (evenFirstResidue a b) b (evenSecondResidue a b) v w
    (fun i => neg_pos.mpr (even_a_residue_neg a b ha hab hba i))
    (fun i => even_b_residue_pos a b hb hab hba i) ha.injective hb.injective
    (even_interlaced_disjoint a b ha hab hba)
    (even_interlaced_column_sum a b ha hab hba)
    (even_interlaced_column_norm a b ha hab hba)


end
end BarryKevrekidis.Spectral
