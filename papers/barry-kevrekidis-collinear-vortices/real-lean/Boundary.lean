import Mathlib

/-! A collision barrier using adjacent log ratios. No Cauchy determinant
or continuous Hessian differentiation is needed for this part. -/
namespace BarryKevrekidis.Boundary

open BigOperators Finset

noncomputable section

/-- Pair consecutive terms in an alternating row, beginning with a minus sign. -/
def row : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, y => -y 0
  | k+2, y => -y 0 + y 1 + row k (fun t => y (t+2))

theorem row_lower (k : ℕ) (y : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i j, i ≤ j → j < k → y i ≤ y j)
    (hb : ∀ i, i < k → y i ≤ B) : -B ≤ row k y := by
  induction k using Nat.strong_induction_on generalizing y with
  | ind k ih =>
    cases k with
    | zero => simpa [row] using neg_nonpos.mpr hB
    | succ k =>
      cases k with
      | zero =>
        simp only [row]
        exact neg_le_neg (hb 0 (by omega))
      | succ k =>
        rw [row]
        have htail := ih k (by omega) (fun t => y (t+2))
          (fun i j hij hj => hm (i+2) (j+2) (by omega) (by omega))
          (fun i hi => hb (i+2) (by omega))
        have hfirst := hm 0 1 (by omega) (by omega)
        linarith

theorem row_lower_first (k : ℕ) (hk : 2 ≤ k) (y : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hm : ∀ i j, i ≤ j → j < k → y i ≤ y j)
    (hb : ∀ i, i < k → y i ≤ B) :
    y 1 - y 0 - B ≤ row k y := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l+2 := ⟨k-2, by omega⟩
  rw [row]
  have h := row_lower l (fun t => y (t+2)) B hB
    (fun i j hij hj => hm (i+2) (j+2) (by omega) (by omega))
    (fun i hi => hb (i+2) (by omega))
  linarith

/-- If each row pays the next adjacent log ratio, its total controls
every gap, not just the total diameter. -/
theorem telescope_barrier (n : ℕ) (g r : ℕ → ℝ) (B : ℝ)
    (hbase : ∀ j, j < n → -B ≤ r j)
    (hstep : ∀ j, j < n → g (j+1) - g j - B ≤ r j)
    (hlast : r n = -g n) (i : ℕ) (hi : i ≤ n) :
    -g i - (n : ℝ)*B ≤ ∑ j ∈ range (n+1), r j := by
  have hprefix : ∀ m, m ≤ n →
      -(m : ℝ)*B ≤ ∑ j ∈ range m, r j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ, Nat.cast_succ]
      have h1 := ih (by omega)
      have h2 := hbase m (by omega)
      linarith
  have htel : ∀ m, i ≤ m → m ≤ n →
      g m - g i - (m : ℝ)*B ≤ ∑ j ∈ range m, r j := by
    intro m
    induction m with
    | zero =>
      intro him _
      have h : i = 0 := by omega
      subst i
      simp
    | succ m ih =>
      intro him hmn
      by_cases h : i ≤ m
      · rw [sum_range_succ, Nat.cast_succ]
        have h1 := ih h (by omega)
        have h2 := hstep m (by omega)
        linarith
      · have heq : i = m+1 := by omega
        rw [heq, sub_self, zero_sub]
        simpa only [neg_mul] using hprefix (m+1) hmn
  rw [sum_range_succ, hlast]
  have h := htel n hi (by omega)
  linarith

/-- N = n+2 positions indexed from 0 through n+1, with n+1 gaps. -/
def logGap (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log (x (j+1) - x j)

def logRow (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  row (n+1-j) (fun t => Real.log (x (j+1+t) - x j))

def logPotential (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n+1), logRow n x j

/-- Uniform collision barrier on a bounded chamber. B can be any nonnegative
upper bound for the logarithm of the diameter. -/
theorem logPotential_gap_lower (n : ℕ) (x : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ i j, i < j → j ≤ n+1 → x i < x j)
    (hD : Real.log (x (n+1) - x 0) ≤ B)
    (i : ℕ) (hi : i ≤ n) :
    -logGap x i - (n : ℝ)*B ≤ logPotential n x := by
  have hweak : ∀ a b, a ≤ b → b ≤ n+1 → x a ≤ x b := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with h | h
    · simp [h]
    · exact (hx a b h hb).le
  have hm (j : ℕ) (hj : j ≤ n) :
      ∀ a b, a ≤ b → b < n+1-j →
        Real.log (x (j+1+a) - x j) ≤ Real.log (x (j+1+b) - x j) := by
    intro a b hab hb
    apply Real.log_le_log
    · exact sub_pos.mpr (hx j (j+1+a) (by omega) (by omega))
    · exact sub_le_sub_right (hweak (j+1+a) (j+1+b) (by omega) (by omega)) _
  have hb (j : ℕ) (hj : j ≤ n) :
      ∀ a, a < n+1-j → Real.log (x (j+1+a) - x j) ≤ B := by
    intro a ha
    apply le_trans _ hD
    apply Real.log_le_log
    · exact sub_pos.mpr (hx j (j+1+a) (by omega) (by omega))
    · exact sub_le_sub (hweak (j+1+a) (n+1) (by omega) (by omega))
        (hweak 0 j (by omega) (by omega))
  unfold logPotential
  apply telescope_barrier n (logGap x) (logRow n x) B
  · intro j hj
    exact row_lower _ _ B hB (hm j (by omega)) (hb j (by omega))
  · intro j hj
    have hr := row_lower_first (n+1-j) (by omega)
      (fun t => Real.log (x (j+1+t) - x j)) B hB
      (hm j (by omega)) (hb j (by omega))
    have hh : Real.log (x (j+1+1) - x (j+1)) ≤
        Real.log (x (j+1+1) - x j) := by
      apply Real.log_le_log
      · exact sub_pos.mpr (hx (j+1) (j+1+1) (by omega) (by omega))
      · exact sub_le_sub_left (hx j (j+1) (by omega) (by omega)).le _
    simp only [logGap, Nat.add_zero]
    unfold logRow
    simp only [Nat.add_zero] at hr
    linarith
  · unfold logRow logGap
    rw [show n+1-n=1 by omega]
    simp [row]
  · exact hi

end
end BarryKevrekidis.Boundary
