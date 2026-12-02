import CauchyFractions

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

def normalizedCauchy {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  fun r s => Real.sqrt (d r)*Real.sqrt (c s)/(b s-a r)

theorem normalizedCauchy_column_gram {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (eps : ℝ) (hcol : ∀ j, (∑ i, d i/(b j-a i))=eps)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j) :
    (normalizedCauchy a d b c)ᵀ * normalizedCauchy a d b c = 1 := by
  ext j k
  change (∑ i, (Real.sqrt (d i)*Real.sqrt (c j)/(b j-a i))*
    (Real.sqrt (d i)*Real.sqrt (c k)/(b k-a i))) = _
  rw [cauchy_columns_orthonormal a d b c hd hc hb hdis eps hcol hnorm]
  simp [Matrix.one_apply]

theorem normalizedCauchy_row_gram {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (eps : ℝ) (hcol : ∀ j, (∑ i, d i/(b j-a i))=eps)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j) :
    normalizedCauchy a d b c * (normalizedCauchy a d b c)ᵀ = 1 :=
  mul_eq_one_comm.mp (normalizedCauchy_column_gram a d b c hd hc hb hdis eps hcol hnorm)

def augmentedCauchy {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun r => Fin.lastCases (Real.sqrt (d r)) (normalizedCauchy a d b c r)

theorem augmentedCauchy_column_last {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (r : Fin (n+1)) : augmentedCauchy a d b c r (Fin.last n)=Real.sqrt (d r) := by
  simp [augmentedCauchy]

theorem augmentedCauchy_column_actual {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (r : Fin (n+1)) (j : Fin n) :
    augmentedCauchy a d b c r j.castSucc=normalizedCauchy a d b c r j := by
  simp [augmentedCauchy]

theorem augmented_cross_inner_zero {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hd : ∀ i, 0 < d i) (j : Fin q) (hcol : ∑ i, d i/(b j-a i)=0) :
    ∑ i, Real.sqrt (d i)*normalizedCauchy a d b c i j=0 := by
  have h : (∑ i, Real.sqrt (d i)*normalizedCauchy a d b c i j)=
      Real.sqrt (c j)*(∑ i, d i/(b j-a i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold normalizedCauchy
    calc
      _ = (Real.sqrt (d i))^2*Real.sqrt (c j)/(b j-a i) := by ring
      _ = _ := by rw [Real.sq_sqrt (hd i).le]; ring
  rw [h,hcol,mul_zero]

theorem augmentedCauchy_column_gram {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (hsum : ∑ i, d i=1) :
    (augmentedCauchy a d b c)ᵀ * augmentedCauchy a d b c = 1 := by
  ext j k
  change (∑ i, augmentedCauchy a d b c i j * augmentedCauchy a d b c i k)=_
  refine Fin.lastCases ?_ (fun j => ?_) j <;> refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [augmentedCauchy_column_last,← pow_two]
    simp_rw [Real.sq_sqrt (hd _).le]
    simpa using hsum
  · simp only [augmentedCauchy_column_last,augmentedCauchy_column_actual]
    have h := augmented_cross_inner_zero a d b c hd k (hcol k)
    rw [h,Matrix.one_apply]
    have hne : Fin.last n ≠ k.castSucc := by
      intro he
      have hh := congrArg Fin.val he
      simp at hh
      omega
    simp [hne]
  · simp only [augmentedCauchy_column_last,augmentedCauchy_column_actual]
    have h := augmented_cross_inner_zero a d b c hd j (hcol j)
    simp_rw [mul_comm (normalizedCauchy a d b c _ j) (Real.sqrt (d _))]
    rw [h,Matrix.one_apply]
    simp
  · simp only [augmentedCauchy_column_actual]
    have h := cauchy_columns_orthonormal a d b c hd hc hb hdis 0 hcol hnorm j k
    change _=_ at h
    rw [show (∑ i, normalizedCauchy a d b c i j*normalizedCauchy a d b c i k)=
      if j=k then 1 else 0 from h]
    simp [Matrix.one_apply]

theorem augmentedCauchy_row_gram {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (hsum : ∑ i, d i=1) :
    augmentedCauchy a d b c * (augmentedCauchy a d b c)ᵀ = 1 :=
  mul_eq_one_comm.mp (augmentedCauchy_column_gram a d b c hd hc hb hdis hcol hnorm hsum)

theorem normalizedCauchy_row_inner {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hc : ∀ j, 0 < c j) (r t : Fin p) :
    (∑ j, normalizedCauchy a d b c r j * normalizedCauchy a d b c t j) =
      Real.sqrt (d r)*Real.sqrt (d t)*(∑ j, c j/((b j-a r)*(b j-a t))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold normalizedCauchy
  calc
    _ = Real.sqrt (d r)*Real.sqrt (d t)*(Real.sqrt (c j))^2*
      (1/((b j-a r)*(b j-a t))) := by simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring
    _ = _ := by rw [Real.sq_sqrt (hc j).le]; ring

theorem rational_row_gram_of_normalized {p q : ℕ} (a d : Fin p → ℝ) (b c : Fin q → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (e : ℝ) (h : ∀ r t, (∑ j, normalizedCauchy a d b c r j*normalizedCauchy a d b c t j)+
      e*Real.sqrt (d r)*Real.sqrt (d t) = if r=t then 1 else 0)
    (r t : Fin p) :
    (∑ j, c j/((b j-a r)*(b j-a t)))=(if r=t then 1/d r else 0)-e := by
  have hh := h r t
  rw [normalizedCauchy_row_inner a d b c hc r t] at hh
  have hpos := mul_pos (Real.sqrt_pos.2 (hd r)) (Real.sqrt_pos.2 (hd t))
  apply mul_left_cancel₀ hpos.ne'
  calc
    _ = (if r=t then 1 else 0)-e*Real.sqrt (d r)*Real.sqrt (d t) := by linarith only [hh]
    _ = _ := by
      by_cases hrt : r=t
      · subst t
        simp only [ite_true,← pow_two,Real.sq_sqrt (hd r).le]
        field_simp [(hd r).ne'] <;> (try rw [Real.sq_sqrt (hd r).le]) <;> ring
      · simp only [if_neg hrt,zero_sub]
        ring

theorem even_rational_row_gram {n : ℕ} (a d b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=1)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (r t : Fin n) :
    (∑ j, c j/((b j-a r)*(b j-a t)))=(if r=t then 1/d r else 0)-0 := by
  apply rational_row_gram_of_normalized a d b c hd hc 0
  intro i j
  have h := congrFun (congrFun (normalizedCauchy_row_gram a d b c hd hc hb hdis 1 hcol hnorm) i) j
  change (∑ k, normalizedCauchy a d b c i k*normalizedCauchy a d b c j k)=_ at h
  simpa [Matrix.one_apply] using h

theorem odd_rational_row_gram {n : ℕ} (a d : Fin (n+1) → ℝ) (b c : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hc : ∀ j, 0 < c j)
    (hb : Function.Injective b) (hdis : ∀ j i, b j ≠ a i)
    (hcol : ∀ j, (∑ i, d i/(b j-a i))=0)
    (hnorm : ∀ j, (∑ i, d i/(b j-a i)^2)=1/c j)
    (hsum : ∑ i, d i=1) (r t : Fin (n+1)) :
    (∑ j, c j/((b j-a r)*(b j-a t)))=(if r=t then 1/d r else 0)-1 := by
  apply rational_row_gram_of_normalized a d b c hd hc 1
  intro i j
  have h := congrFun (congrFun (augmentedCauchy_row_gram a d b c hd hc hb hdis hcol hnorm hsum) i) j
  change (∑ k, augmentedCauchy a d b c i k*augmentedCauchy a d b c j k)=_ at h
  rw [Fin.sum_univ_castSucc] at h
  simpa [augmentedCauchy_column_actual,augmentedCauchy_column_last,Matrix.one_apply] using h

end
end BarryKevrekidis.Spectral
