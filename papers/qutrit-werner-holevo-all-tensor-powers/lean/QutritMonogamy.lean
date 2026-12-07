import QutritCore

open scoped BigOperators Matrix
namespace QutritWernerHolevo

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-! An elementary Bell-fiber monogamy route. The weighted Cauchy-Schwarz
bound does not use quantum de Finetti or permutation symmetry. -/

def matchCount {k : ℕ} (s : Finset (Fin k)) (a : Fin 3) (b : QWord k) : ℝ :=
  ∑ i ∈ s, if b i=a then 1 else 0

theorem matchCount_nonneg {k : ℕ} (s : Finset (Fin k)) (a : Fin 3) (b : QWord k) :
    0 ≤ matchCount s a b := by
  apply Finset.sum_nonneg
  intro i hi
  split <;> norm_num

theorem matchCount_update_pos {k : ℕ} (s : Finset (Fin k))
    (j : Fin k) (hj : j ∈ s) (a : Fin 3) (b : QWord k) :
    0 < matchCount s a (Function.update b j a) := by
  have h := Finset.single_le_sum (f := fun i : Fin k =>
    if Function.update b j a i=a then (1:ℝ) else 0)
    (fun i hi => by split <;> norm_num) hj
  simp only [Function.update_self,if_true] at h
  exact lt_of_lt_of_le (by norm_num) h

theorem matchCount_fiber_sum {k : ℕ} (s : Finset (Fin k)) (j : Fin k)
    (hj : j ∈ s) (b : QWord k) :
    (∑ a : Fin 3, matchCount s a (Function.update b j a)) = (s.card:ℝ)+2 := by
  unfold matchCount
  rw [Finset.sum_comm]
  have he (i : Fin k) :
      (∑ a : Fin 3, if Function.update b j a i=a then (1:ℝ) else 0) =
      1 + if i=j then 2 else 0 := by
    by_cases h : i=j
    · subst i
      simp
    · simp [Function.update_of_ne h,h,eq_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [hj]

abbrev BellRest {k : ℕ} (j : Fin k) := {b : QWord k // b j=0}

noncomputable def bellFiber {k : ℕ} (X : Fin 3 → QWord k → ℂ)
    (j : Fin k) (b : BellRest j) : ℂ :=
  ∑ a : Fin 3, X a (Function.update b.val j a)

theorem bell_fiber_bound {k : ℕ} (X : Fin 3 → QWord k → ℂ)
    (s : Finset (Fin k)) (j : Fin k) (hj : j ∈ s) (b : BellRest j) :
    ‖bellFiber X j b‖^2 ≤ ((s.card:ℝ)+2) *
      ∑ a : Fin 3, ‖X a (Function.update b.val j a)‖^2 /
        matchCount s a (Function.update b.val j a) := by
  have ht : ‖bellFiber X j b‖ ≤ ∑ a : Fin 3, ‖X a (Function.update b.val j a)‖ :=
    norm_sum_le _ _
  have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun a : Fin 3 => ‖X a (Function.update b.val j a)‖)
    (g := fun a => matchCount s a (Function.update b.val j a))
    (fun a _ => matchCount_update_pos s j hj a b.val)
  rw [matchCount_fiber_sum s j hj b.val] at hc
  have h := (div_le_iff₀ (by positivity : 0 < (s.card:ℝ)+2)).1 hc
  exact ht2.trans (by simpa [mul_comm] using h)

def bellRestEquiv {k : ℕ} (j : Fin k) (a : Fin 3) :
    BellRest j ≃ {b : QWord k // b j=a} where
  toFun b := ⟨Function.update b.val j a,Function.update_self _ _ _⟩
  invFun b := ⟨Function.update b.val j 0,Function.update_self _ _ _⟩
  left_inv b := by
    apply Subtype.ext
    simp only [Function.update_idem]
    rw [← b.property,Function.update_eq_self]
  right_inv b := by
    apply Subtype.ext
    simp only [Function.update_idem]
    rw [← b.property,Function.update_eq_self]

theorem bell_rest_reindex {k : ℕ} (j : Fin k) (a : Fin 3) (F : QWord k → ℝ) :
    (∑ b : BellRest j, F (Function.update b.val j a)) =
      ∑ b : QWord k, if b j=a then F b else 0 := by
  classical
  calc
    _ = ∑ b : {b : QWord k // b j=a}, F b.val := by
      exact Fintype.sum_equiv (bellRestEquiv j a) _ _ (fun _ => rfl)
    _ = ∑ b ∈ (Finset.univ.filter fun b : QWord k => b j=a), F b := by
      symm
      apply Finset.sum_subtype
      intro b
      simp
    _ = _ := by rw [Finset.sum_filter]

theorem match_count_cancel {k : ℕ} (s : Finset (Fin k)) (a : Fin 3)
    (b : QWord k) (r : ℝ) (hr : 0 ≤ r) :
    (∑ j ∈ s, if b j=a then r/matchCount s a b else 0) ≤ r := by
  have he : (∑ j ∈ s, if b j=a then r/matchCount s a b else 0) =
      matchCount s a b * (r/matchCount s a b) := by
    unfold matchCount
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp
  rw [he]
  by_cases h : matchCount s a b=0
  · simpa [h] using hr
  · rw [mul_comm,div_mul_cancel₀ _ h]

/-- For every subset of sites and every global complex vector X, the sum
of unnormalized Bell projection expectations is at most |s|+2 times
the squared global norm. This is the operator monogamy inequality. -/
theorem bell_monogamy_qutrit {k : ℕ} (X : Fin 3 → QWord k → ℂ)
    (s : Finset (Fin k)) :
    (∑ j ∈ s, ∑ b : BellRest j, ‖bellFiber X j b‖^2) ≤
      ((s.card:ℝ)+2)*(∑ a : Fin 3, ∑ b : QWord k, ‖X a b‖^2) := by
  classical
  let F : Fin 3 → QWord k → ℝ := fun a b =>
    ‖X a b‖^2 / matchCount s a b
  calc
    _ ≤ ∑ j ∈ s, ∑ b : BellRest j, ((s.card:ℝ)+2) *
        ∑ a : Fin 3, F a (Function.update b.val j a) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro b _
      exact bell_fiber_bound X s j hj b
    _ = ((s.card:ℝ)+2) * ∑ j ∈ s, ∑ a : Fin 3,
        ∑ b : BellRest j, F a (Function.update b.val j a) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ = ((s.card:ℝ)+2) * ∑ j ∈ s, ∑ a : Fin 3, ∑ b : QWord k,
        if b j=a then F a b else 0 := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro a ha
      exact bell_rest_reindex j a (F a)
    _ = ((s.card:ℝ)+2) * ∑ a : Fin 3, ∑ b : QWord k,
        ∑ j ∈ s, if b j=a then F a b else 0 := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact match_count_cancel s a b _ (sq_nonneg _)

end QutritWernerHolevo
