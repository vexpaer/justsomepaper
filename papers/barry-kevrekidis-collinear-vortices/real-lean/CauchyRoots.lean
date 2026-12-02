import CauchyFractions

namespace BarryKevrekidis.Spectral
open BigOperators Polynomial
noncomputable section
set_option maxHeartbeats 4000000

theorem poleResidue_prod_formula {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (i : Fin p) :
    poleResidue a (rootPolynomial b) i =
      (∏ j, (a i-b j))/(∏ j ∈ Finset.univ.erase i, (a i-a j)) := by
  unfold poleResidue rootPolynomial
  rw [Lagrange.eval_nodal,Lagrange.nodalWeight,Finset.prod_inv_distrib,div_eq_mul_inv]

theorem poleResidue_ne_zero {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (ha : Function.Injective a) (hdis : ∀ i j, a i ≠ b j) (i : Fin p) :
    poleResidue a (rootPolynomial b) i ≠ 0 := by
  rw [poleResidue_prod_formula]
  apply div_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (hdis i j))
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (ha h).symm)

/-- Even alternating interlacing, in a common index order. -/
theorem even_a_residue_neg {n : ℕ} (a b : Fin n → ℝ)
    (ha : StrictMono a) (hab : ∀ i, a i < b i)
    (hba : ∀ i j, i < j → b i < a j) (i : Fin n) :
    poleResidue a (rootPolynomial b) i < 0 := by
  rw [poleResidue_prod_formula,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [mul_comm (∏ j ∈ Finset.univ.erase i, (a i-b j)) (a i-b i),
    mul_div_assoc,← Finset.prod_div_distrib]
  apply mul_neg_of_neg_of_pos (sub_neg.mpr (hab i))
  apply Finset.prod_pos
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos (sub_pos.mpr (hba j i h)) (sub_pos.mpr (ha h))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr ((ha h).trans (hab j))) (sub_neg.mpr (ha h))

theorem even_b_residue_pos {n : ℕ} (a b : Fin n → ℝ)
    (hb : StrictMono b) (hab : ∀ i, a i < b i)
    (hba : ∀ i j, i < j → b i < a j) (i : Fin n) :
    0 < poleResidue b (rootPolynomial a) i := by
  rw [poleResidue_prod_formula,← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [mul_comm (∏ j ∈ Finset.univ.erase i, (b i-a j)) (b i-a i),
    mul_div_assoc,← Finset.prod_div_distrib]
  apply mul_pos (sub_pos.mpr (hab i))
  apply Finset.prod_pos
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with h | h
  · exact div_pos (sub_pos.mpr ((hab j).trans (hb h))) (sub_pos.mpr (hb h))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (hba i j h)) (sub_neg.mpr (hb h))

/-- In the odd case, the omitted a node is exactly the succAbove embedding. -/
theorem odd_a_residue_pos {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (ha : StrictMono a) (hleft : ∀ j, a j.castSucc < b j)
    (hright : ∀ j, b j < a j.succ) (i : Fin (n+1)) :
    0 < poleResidue a (rootPolynomial b) i := by
  rw [poleResidue_prod_formula]
  have hprod : (∏ j ∈ Finset.univ.erase i, (a i-a j)) =
      ∏ j : Fin n, (a i-a (i.succAbove j)) := by
    let f : Fin (n+1) → ℝ := fun j => if j=i then 1 else a i-a j
    have h1 : (∏ j, f j) = ∏ j ∈ Finset.univ.erase i, (a i-a j) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [f,if_pos rfl,mul_one]
      apply Finset.prod_congr rfl
      intro j hj
      simp [f,(Finset.mem_erase.mp hj).1]
    have h2 : (∏ j, f j) = ∏ j : Fin n, (a i-a (i.succAbove j)) := by
      rw [Fin.prod_univ_succAbove f i]
      simp [f,Fin.succAbove_ne]
    exact h1.symm.trans h2
  rw [hprod,← Finset.prod_div_distrib]
  apply Finset.prod_pos
  intro j _
  rcases lt_or_ge j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have hs : j.succ ≤ i := by
      change j.val+1 ≤ i.val
      change j.val < i.val at h
      omega
    exact div_pos (sub_pos.mpr ((hright j).trans_le (ha.monotone hs))) (sub_pos.mpr (ha h))
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    have hs : i < j.succ := by
      change i.val < j.val+1
      change i.val ≤ j.val at h
      omega
    exact div_pos_of_neg_of_neg (sub_neg.mpr ((ha.monotone h).trans_lt (hleft j))) (sub_neg.mpr (ha hs))

theorem odd_b_residue_neg {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hleft : ∀ j, a j.castSucc < b j)
    (hright : ∀ j, b j < a j.succ) (i : Fin n) :
    poleResidue b (rootPolynomial a) i < 0 := by
  rw [poleResidue_prod_formula,Fin.prod_univ_castSucc]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : ((∏ j ∈ Finset.univ.erase i, (b i-a j.castSucc))*(b i-a i.castSucc)*
      (b i-a (Fin.last n)))/(∏ j ∈ Finset.univ.erase i, (b i-b j)) =
      (b i-a i.castSucc)*(b i-a (Fin.last n))*
      (∏ j ∈ Finset.univ.erase i, (b i-a j.castSucc)/(b i-b j)) := by
    rw [Finset.prod_div_distrib]
    ring
  rw [he]
  have hlast : i.succ ≤ Fin.last n := Fin.le_last _
  apply mul_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr (hleft i))
      (sub_neg.mpr ((hright i).trans_le (ha.monotone hlast)))
  · apply Finset.prod_pos
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_pos (sub_pos.mpr ((hleft j).trans (hb h))) (sub_pos.mpr (hb h))
    · have hs : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        change i.val < j.val at h
        omega
      exact div_pos_of_neg_of_neg (sub_neg.mpr ((hright i).trans_le (ha.monotone hs)))
        (sub_neg.mpr (hb h))

theorem odd_residue_sum_one {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (ha : Function.Injective a) :
    ∑ i, poleResidue a (rootPolynomial b) i=1 := by
  have h := Lagrange.leadingCoeff_eq_sum (v := a) (s := Finset.univ)
    (P := rootPolynomial b) ha.injOn (by simp [rootPolynomial_degree])
  have hm : (rootPolynomial b).Monic := Lagrange.nodal_monic
  rw [hm.leadingCoeff] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [poleResidue_prod_formula]
  unfold rootPolynomial
  rw [Lagrange.eval_nodal]

/-- At every opposite root the signed squared-denominator sum is minus
the reciprocal of the opposite residue. -/
theorem odd_root_squared_sum {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (j : Fin n) (hdis : ∀ i, b j ≠ a i) :
    (∑ i, poleResidue a (rootPolynomial b) i/(b j-a i)^2) =
      -1/poleResidue b (rootPolynomial a) j := by
  have h := partialFraction_derivative a (rootPolynomial b) ha
    (by rw [rootPolynomial_degree]; exact_mod_cast Nat.lt_succ_self n) (b j) hdis
  have hzero : (rootPolynomial b).eval (b j)=0 := Lagrange.eval_nodal_at_node (Finset.mem_univ j)
  rw [poleResidue_derivative_formula]
  have hn := rootPolynomial_eval_ne_zero a (b j) hdis
  rw [hzero,zero_mul,zero_sub] at h
  rw [h]
  field_simp [hn] <;> ring

theorem even_root_squared_sum {n : ℕ} (a b : Fin n → ℝ)
    (ha : Function.Injective a) (j : Fin n) (hdis : ∀ i, b j ≠ a i) :
    (∑ i, poleResidue a (rootPolynomial b) i/(b j-a i)^2) =
      -1/poleResidue b (rootPolynomial a) j := by
  have he (i : Fin n) :
      poleResidue a (rootPolynomial b-rootPolynomial a) i = poleResidue a (rootPolynomial b) i := by
    unfold poleResidue
    rw [Polynomial.eval_sub,show (rootPolynomial a).eval (a i)=0 from
      Lagrange.eval_nodal_at_node (Finset.mem_univ i),sub_zero]
  have h := partialFraction_derivative a (rootPolynomial b-rootPolynomial a) ha
    (rootPolynomial_sub_degree a b) (b j) hdis
  simp_rw [he] at h
  rw [Polynomial.eval_sub,Polynomial.derivative_sub,Polynomial.eval_sub,
    show (rootPolynomial b).eval (b j)=0 from Lagrange.eval_nodal_at_node (Finset.mem_univ j),
    zero_sub] at h
  rw [h,poleResidue_derivative_formula]
  have hn := rootPolynomial_eval_ne_zero a (b j) hdis
  field_simp [hn] <;> ring

end
end BarryKevrekidis.Spectral
