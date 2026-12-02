import Bridge

namespace BarryKevrekidis.Cuts

open BigOperators Finset

noncomputable section
set_option maxHeartbeats 4000000

def mixed (W : ℕ → ℕ → ℝ) (a c : ℕ) : ℝ :=
  W (a+1) (c+1)-W a (c+1)-W (a+1) c+W a c

theorem mixed_telescope (W : ℕ → ℕ → ℝ) (hl : ∀ c, W 0 c = 0)
    (hr : ∀ a, W a 0 = 0) (I J : ℕ) :
    ∑ a ∈ range I, ∑ c ∈ range J, mixed W a c = W I J := by
  have hrow (a J : ℕ) :
      ∑ c ∈ range J, mixed W a c = W (a+1) J-W a J := by
    induction J with
    | zero => simp [hr]
    | succ J ih => rw [sum_range_succ, ih]; unfold mixed; ring
  simp_rw [hrow]
  induction I with
  | zero => simp [hl]
  | succ I ih => rw [sum_range_succ, ih]; ring

def reciprocalPrefix (N : ℕ) (x : ℕ → ℝ) (a c : ℕ) : ℝ :=
  if a = 0 ∨ c = 0 then 0 else 1/(x (N-c)-x (a-1))

/-- Clamp the coefficient for unused intervals. On every nonempty pair
block it is already nonnegative. -/
def blockWeight (N : ℕ) (x : ℕ → ℝ) (a c : ℕ) : ℝ :=
  max 0 (mixed (reciprocalPrefix N x) a c)

theorem blockWeight_nonneg (N : ℕ) (x : ℕ → ℝ) (a c : ℕ) :
    0 ≤ blockWeight N x a c := le_max_left _ _

theorem reciprocalPrefix_mixed_nonneg (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i j, i < j → j < N → x i < x j)
    (a c : ℕ) (hac : a+c+1 < N) :
    0 ≤ mixed (reciprocalPrefix N x) a c := by
  let b := N-(c+1)
  have hab : a < b := by dsimp [b]; omega
  have hb : b < N := by dsimp [b]; omega
  have hd : 0 < x b-x a := sub_pos.mpr (hx a b hab hb)
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · subst c
      simp [mixed, reciprocalPrefix, b]
      exact sub_nonneg.mp (by simpa [b] using hd.le)
    · have hbc : N-c = b+1 := by dsimp [b]; omega
      have hb1 : b+1 < N := by omega
      have hq := hx b (b+1) (by omega) hb1
      have hle : x b-x 0 ≤ x (b+1)-x 0 := by linarith
      simp [mixed, reciprocalPrefix, hc, hbc, ← show N-(c+1) = b from rfl]
      simpa [one_div, b] using (one_div_le_one_div_of_le hd hle)
  · have hp : 0 < x a-x (a-1) := sub_pos.mpr (hx (a-1) a (by omega) (by omega))
    by_cases hc : c = 0
    · subst c
      have hle : x b-x a ≤ x b-x (a-1) := by linarith
      simp [mixed, reciprocalPrefix, ha, b]
      simpa [one_div, b] using (one_div_le_one_div_of_le hd hle)
    · have hbc : N-c = b+1 := by dsimp [b]; omega
      have hb1 : b+1 < N := by omega
      have hq : 0 < x (b+1)-x b := sub_pos.mpr (hx b (b+1) (by omega) hb1)
      have h := reciprocal_mixed_nonneg (x b-x a) (x a-x (a-1)) (x (b+1)-x b) hd hp.le hq.le
      have h1 : (x b-x a)+(x a-x (a-1)) = x b-x (a-1) := by ring
      have h2 : (x b-x a)+(x (b+1)-x b) = x (b+1)-x a := by ring
      have h3 : (x b-x a)+(x a-x (a-1))+(x (b+1)-x b) = x (b+1)-x (a-1) := by ring
      rw [h3,h1,h2] at h
      simpa [mixed, reciprocalPrefix, ha, hc, hbc, ← show N-(c+1) = b from rfl] using h

theorem reciprocal_recover (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i j, i < j → j < N → x i < x j)
    (i j : ℕ) (hij : i < j) (hj : j < N) :
    1/(x j-x i) = ∑ a ∈ range (i+1), ∑ c ∈ range (N-j), blockWeight N x a c := by
  have he : (∑ a ∈ range (i+1), ∑ c ∈ range (N-j), blockWeight N x a c) =
      ∑ a ∈ range (i+1), ∑ c ∈ range (N-j), mixed (reciprocalPrefix N x) a c := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro c hc
    have ha' := mem_range.mp ha
    have hc' := mem_range.mp hc
    exact max_eq_right (reciprocalPrefix_mixed_nonneg N x hx a c (by omega))
  rw [he, mixed_telescope _ (by intro c; simp [reciprocalPrefix]) (by intro a; simp [reciprocalPrefix])]
  simp [reciprocalPrefix, show N-j≠0 by omega, show N-(N-j) = j by omega]

theorem reciprocal_recover_full (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i j, i < j → j < N → x i < x j)
    (i j : ℕ) (hij : i < j) (hj : j < N) :
    1/(x j-x i) = ∑ a ∈ range N, ∑ c ∈ range N,
      if a ≤ i ∧ j < N-c then blockWeight N x a c else 0 := by
  have ha : (range N).filter (fun a => a ≤ i) = range (i+1) := by
    ext a
    simp
    omega
  have hc : (range N).filter (fun c => j < N-c) = range (N-j) := by
    ext c
    simp
    omega
  rw [reciprocal_recover N x hx i j hij hj, ← ha, ← hc, sum_filter]
  apply sum_congr rfl
  intro a _
  rw [sum_filter]
  by_cases h : a ≤ i
  · simp [h]
  · simp [h]

/-- Nonnegativity of the signed positive-increment sum on a contiguous block. -/
theorem block_hinge_nonneg (N : ℕ) (u : ℕ → ℝ) (a c : ℕ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
      if i < j ∧ a ≤ i ∧ j < N-c then (-1:ℝ)^(i+j+1)*posDiff (u i) (u j) else 0 := by
  let K := fun i j : ℕ => if i < j then (-1:ℝ)^(i+j+1)*posDiff (u i) (u j) else 0
  let s := Ico a (N-c)
  have hs : s ⊆ range N := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 (Nat.sub_le _ _))
  have he : (∑ i ∈ range N, ∑ j ∈ range N,
      if i < j ∧ a ≤ i ∧ j < N-c then (-1:ℝ)^(i+j+1)*posDiff (u i) (u j) else 0) =
      ∑ i ∈ s, ∑ j ∈ s, K i j := by
    symm
    calc
      (∑ i ∈ s, ∑ j ∈ s, K i j) =
          ∑ i ∈ s, ∑ j ∈ range N,
          if i < j ∧ a ≤ i ∧ j < N-c then (-1:ℝ)^(i+j+1)*posDiff (u i) (u j) else 0 := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_Ico.mp hi
        calc
          (∑ j ∈ s, K i j) =
              ∑ j ∈ s, if i < j ∧ a ≤ i ∧ j < N-c then (-1:ℝ)^(i+j+1)*posDiff (u i) (u j) else 0 := by
            apply sum_congr rfl
            intro j hj
            simp [K, hi'.1, (mem_Ico.mp hj).2]
          _ = _ := by
            apply sum_subset hs
            intro j hj hjs
            have hn : ¬(i < j ∧ a ≤ i ∧ j < N-c) := by
              intro h
              exact hjs (mem_Ico.mpr ⟨by omega,h.2.2⟩)
            simp [hn]
      _ = _ := by
        apply sum_subset hs
        intro i hi his
        apply sum_eq_zero
        intro j hj
        have hn : ¬(i < j ∧ a ≤ i ∧ j < N-c) := by
          intro h
          exact his (mem_Ico.mpr ⟨h.2.1,by omega⟩)
        simp [hn]
  rw [he]
  let m := N-c-a
  let v : Fin m → ℝ := fun i => u (a+i.val)
  have hscore := score_posDiff_nonneg (List.ofFn v)
  rw [score_ofFn] at hscore
  have hsum : (∑ i ∈ s, ∑ j ∈ s, K i j) =
      ∑ i, ∑ j, upperKernel posDiff v i j := by
    unfold s
    simp_rw [sum_Ico_eq_sum_range]
    have hconv : (∑ i : Fin m, ∑ j : Fin m, K (a+i.val) (a+j.val)) =
        ∑ i ∈ range m, ∑ j ∈ range m, K (a+i) (a+j) := by
      calc
        (∑ i : Fin m, ∑ j : Fin m, K (a+i.val) (a+j.val)) =
            ∑ i : Fin m, ∑ j ∈ range m, K (a+i.val) (a+j) := by
          apply sum_congr rfl
          intro i _
          exact Fin.sum_univ_eq_sum_range (fun j : ℕ => K (a+i.val) (a+j)) m
        _ = _ := Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j ∈ range m, K (a+i) (a+j)) m
    change (∑ i ∈ range m, ∑ j ∈ range m, K (a+i) (a+j)) = _
    rw [← hconv]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp only [K, upperKernel, v, Fin.lt_def]
    have hpow : (-1:ℝ)^((a+i.val)+(a+j.val)+1) = (-1:ℝ)^(i.val+j.val+1) := by
      rw [show (a+i.val)+(a+j.val)+1 = i.val+j.val+1+2*a by omega,pow_add,pow_mul]
      norm_num
    by_cases hij : i.val < j.val
    · have h' : a+i.val < a+j.val := by omega
      simp [hij,h',hpow]
    · have h' : ¬ a+i.val < a+j.val := by omega
      simp [hij,h']
  rw [hsum]
  exact hscore

theorem sum4_swap (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ a ∈ range N, ∑ c ∈ range N, f i j a c) =
      ∑ a ∈ range N, ∑ c ∈ range N, ∑ i ∈ range N, ∑ j ∈ range N, f i j a c := by
  calc
    _ = ∑ i ∈ range N, ∑ a ∈ range N, ∑ j ∈ range N, ∑ c ∈ range N, f i j a c := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ a ∈ range N, ∑ i ∈ range N, ∑ j ∈ range N, ∑ c ∈ range N, f i j a c := sum_comm
    _ = ∑ a ∈ range N, ∑ i ∈ range N, ∑ c ∈ range N, ∑ j ∈ range N, f i j a c := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      exact sum_comm

/-- Actual reciprocal-weighted alternating hinge inequality on any
finite ordered configuration. -/
theorem reciprocal_hinge_nonneg (N : ℕ) (x u : ℕ → ℝ)
    (hx : ∀ i j, i < j → j < N → x i < x j) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
      if i < j then (-1:ℝ)^(i+j+1)*(1/(x j-x i))*posDiff (u i) (u j) else 0 := by
  let K := fun i j a c : ℕ => if i < j ∧ a ≤ i ∧ j < N-c then
    (-1:ℝ)^(i+j+1)*posDiff (u i) (u j) else 0
  have he : (∑ i ∈ range N, ∑ j ∈ range N,
      if i < j then (-1:ℝ)^(i+j+1)*(1/(x j-x i))*posDiff (u i) (u j) else 0) =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ a ∈ range N, ∑ c ∈ range N,
      blockWeight N x a c * K i j a c := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases hij : i < j
    · rw [if_pos hij, reciprocal_recover_full N x hx i j hij (mem_range.mp hj)]
      calc
        _ = (∑ a ∈ range N, ∑ c ∈ range N,
            if a ≤ i ∧ j < N-c then blockWeight N x a c else 0) *
            ((-1:ℝ)^(i+j+1)*posDiff (u i) (u j)) := by ring
        _ = ∑ a ∈ range N, ∑ c ∈ range N,
            (if a ≤ i ∧ j < N-c then blockWeight N x a c else 0) *
            ((-1:ℝ)^(i+j+1)*posDiff (u i) (u j)) := by simp_rw [sum_mul]
        _ = _ := by
          apply sum_congr rfl
          intro a _
          apply sum_congr rfl
          intro c _
          by_cases h : a ≤ i ∧ j < N-c <;> simp [K,hij,h]
    · simp [K,hij]
  rw [he, sum4_swap]
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro c _
  have h : (∑ i ∈ range N, ∑ j ∈ range N, blockWeight N x a c * K i j a c) =
      blockWeight N x a c * (∑ i ∈ range N, ∑ j ∈ range N, K i j a c) := by
    simp_rw [mul_sum]
  rw [h]
  exact mul_nonneg (blockWeight_nonneg N x a c) (block_hinge_nonneg N u a c)

end
end BarryKevrekidis.Cuts
