import Existence
import Interpolation

namespace BarryKevrekidis.RealModel

open BigOperators

noncomputable section
set_option maxHeartbeats 4000000

def ratio {n : ℕ} (x y : Fin n → ℝ) (p : Fin n × Fin n) : ℝ :=
  if p.1 < p.2 then (x p.2-x p.1)/(y p.2-y p.1) else 1

def signedWeight {n : ℕ} (p : Fin n × Fin n) : ℝ :=
  if p.1 < p.2 then (-1:ℝ)^(p.1.val+p.2.val+1) else 0

theorem ratio_pos {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (p : Fin n × Fin n) : 0 < ratio x y p := by
  unfold ratio
  split
  · exact div_pos (sub_pos.mpr (hx ‹_›)) (sub_pos.mpr (hy ‹_›))
  · norm_num

theorem ratio_swap {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (p : Fin n × Fin n) : ratio y x p = 1/ratio x y p := by
  unfold ratio
  by_cases h : p.1 < p.2
  · simp only [h, if_true]
    have h1 := (sub_pos.mpr (hx h)).ne'
    have h2 := (sub_pos.mpr (hy h)).ne'
    field_simp [h1,h2]
  · simp [h]

theorem div_hinge (a d t : ℝ) (hd : 0 < d) :
    (1/d)*max (a-t*d) 0 = max (a/d-t) 0 := by
  by_cases h : 0 ≤ a-t*d
  · have hp : 0 ≤ a/d-t := by
      apply sub_nonneg.mpr
      exact (le_div_iff₀ hd).2 (by linarith)
    rw [max_eq_left h,max_eq_left hp]
    field_simp [hd.ne']
    <;> ring
  · have hn : a/d-t ≤ 0 := by
      apply sub_nonpos.mpr
      exact (div_le_iff₀ hd).2 (by linarith)
    rw [max_eq_right (le_of_not_ge h),max_eq_right hn,mul_zero]

theorem actual_hinge_nonneg {n : ℕ} (x y : Fin n → ℝ) (hy : StrictMono y) (t : ℝ) :
    0 ≤ ∑ p : Fin n × Fin n, signedWeight p * max (ratio x y p-t) 0 := by
  have h := Cuts.reciprocal_hinge_nonneg n (extend y)
    (fun i => extend x i-t*extend y i)
    (by
      intro i j hij hj
      have hi : i < n := by omega
      simp only [extend,dif_pos hi,dif_pos hj]
      exact hy (show (⟨i,hi⟩ : Fin n) < ⟨j,hj⟩ from hij))
  rw [Fintype.sum_prod_type]
  have he : (∑ i : Fin n, ∑ j : Fin n, signedWeight (i,j)*max (ratio x y (i,j)-t) 0) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j then (-1:ℝ)^(i+j+1)*(1/(extend y j-extend y i))*
        Cuts.posDiff (extend x i-t*extend y i) (extend x j-t*extend y j) else 0 := by
    let K : ℕ → ℕ → ℝ := fun i j =>
      if i < j then (-1:ℝ)^(i+j+1)*(1/(extend y j-extend y i))*
        Cuts.posDiff (extend x i-t*extend y i) (extend x j-t*extend y j) else 0
    have hconv : (∑ i : Fin n, ∑ j : Fin n, K i.val j.val) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K i j := by
      calc
        _ = ∑ i : Fin n, ∑ j ∈ Finset.range n, K i.val j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Fin.sum_univ_eq_sum_range (K i.val) n
        _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, K i j) n
    change _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K i j
    rw [← hconv]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold K
    by_cases hij : i < j
    · have hval : i.val < j.val := hij
      simp only [signedWeight,ratio,Prod.fst,Prod.snd,hij,hval,if_true,extend_apply]
      unfold Cuts.posDiff
      have hdiff : x j-t*y j-(x i-t*y i) = (x j-x i)-t*(y j-y i) := by ring
      rw [hdiff, mul_assoc, div_hinge _ _ _ (sub_pos.mpr (hy hij))]
    · have hval : ¬ i.val < j.val := hij
      simp [signedWeight,hij,hval]
  rw [he]
  exact h

theorem actual_penalty_nonneg {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 ≤ ∑ p : Fin n × Fin n, signedWeight p * Cuts.ratioPenalty (ratio x y p) := by
  have h1 := Cuts.right_sum_nonneg (ratio x y) (@signedWeight n)
    (fun t _ => actual_hinge_nonneg x y hy t)
  have h2 := Cuts.right_sum_nonneg (ratio y x) (@signedWeight n)
    (fun t _ => actual_hinge_nonneg y x hx t)
  have he : (∑ p : Fin n × Fin n, signedWeight p * Cuts.ratioPenalty (ratio x y p)) =
      (∑ p : Fin n × Fin n, signedWeight p * Cuts.rightPenalty (ratio x y p))+
      (∑ p : Fin n × Fin n, signedWeight p * Cuts.rightPenalty (ratio y x p)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Cuts.penalty_reciprocal _ (ratio_pos x y hx hy p), ← ratio_swap x y hx hy p]
    ring
  rw [he]
  exact add_nonneg h1 h2

def secantKernel {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ((x i-y i)-(x j-y j))*(pairTerm x i j-pairTerm y i j)

theorem secantKernel_swap {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    secantKernel x y i j = secantKernel x y j i := by
  unfold secantKernel
  rw [pairTerm_swap x j i,pairTerm_swap y j i]
  ring

theorem secantKernel_self {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    secantKernel x y i i = 0 := by simp [secantKernel]

theorem symmetric_double_upper {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2*(∑ i, ∑ j, if i < j then f i j else 0) := by
  have hp (i j : Fin n) : f i j = (if i < j then f i j else 0)+(if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,not_lt_of_ge h.le]
    · subst j
      simp [hd]
    · simp [h,not_lt_of_ge h.le,hs i j]
  have hsplit : (∑ i, ∑ j, f i j)=
      (∑ i, ∑ j, if i < j then f i j else 0)+(∑ i, ∑ j, if j < i then f j i else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then f i j else 0)+(if j < i then f j i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hp i j
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, if j < i then f j i else 0)=
      ∑ i, ∑ j, if i < j then f i j else 0 := Finset.sum_comm
  rw [hsplit,hswap]
  ring

theorem secant_double_force {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i, ∑ j, secantKernel x y i j)=
      2*(∑ i, (x i-y i)*(force x i-force y i)) := by
  let v : Fin n → ℝ := fun i => x i-y i
  have h : (∑ i, ∑ j, secantKernel x y i j)=
      -(∑ i, ∑ j, (v j-v i)*pairTerm x i j)+(∑ i, ∑ j, (v j-v i)*pairTerm y i j) := by
    rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold secantKernel v
    ring
  rw [h,pairEnergy_deriv_sum,pairEnergy_deriv_sum]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  change -(-2*(∑ i,v i*force x i)) + -2*(∑ i,v i*force y i)=
    2*((∑ i,v i*force x i)-(∑ i,v i*force y i))
  ring

theorem secantKernel_penalty {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (i j : Fin n) (hij : i < j) :
    secantKernel x y i j= -signedWeight (i,j)*Cuts.ratioPenalty (ratio x y (i,j)) := by
  have ha := (sub_pos.mpr (hx hij)).ne'
  have hb := (sub_pos.mpr (hy hij)).ne'
  unfold secantKernel pairTerm signedWeight ratio Cuts.ratioPenalty
  simp only [Prod.fst,Prod.snd,hij,if_true,pow_succ,mul_neg_one,neg_neg]
  field_simp [ha,hb]
  <;> ring

/-- The concrete, unconditional force inequality on the full ordered chamber. -/
theorem force_antimonotone (n : ℕ) : ForceAntimonotone n := by
  intro x y hx hy
  have h1 := secant_double_force x y
  have h2 := symmetric_double_upper (secantKernel x y)
    (secantKernel_swap x y) (secantKernel_self x y)
  have h3 : (∑ i, ∑ j, if i < j then secantKernel x y i j else 0)=
      -(∑ p : Fin n × Fin n, signedWeight p * Cuts.ratioPenalty (ratio x y p)) := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · rw [if_pos hij,secantKernel_penalty x y hx hy i j hij,neg_mul]
    · simp [hij,signedWeight]
  have h4 := actual_penalty_nonneg x y hx hy
  linarith

/-- Main all-dimensional theorem: actual existence and uniqueness. -/
theorem uniqueEquilibria_proved : UniqueEquilibria := by
  intro n hn
  obtain ⟨x,hx⟩ := equilibrium_exists n hn
  exact ⟨x,hx,fun y hy => equilibrium_unique_of_antimonotone (force_antimonotone n) hy hx⟩

/-- Full Conjecture 4.5, on the actual reciprocal point-vortex equations. -/
theorem conjecture45_proved : Conjecture45 :=
  conjecture45_of_uniqueEquilibria uniqueEquilibria_proved

end
end BarryKevrekidis.RealModel
