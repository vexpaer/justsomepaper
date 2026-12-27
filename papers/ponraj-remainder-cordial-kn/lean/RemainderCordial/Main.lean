/-
RemainderCordial/Main.lean
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry).
Resolves the Ponraj–Annathurai–Kala (2017) conjecture
(Gallian Dynamic Survey, 29th ed., Nov. 2026, §3.7, p. 108, ref. [2858]):
  The complete graph K_n is remainder cordial if and only if n ≤ 3.
-/
import RemainderCordial.RowSums
namespace RemainderCordial
/-! ### 1. Sum comparison and explicit lower-bound identities -/
private theorem sum1_le_sum1 {n : Nat} {g h : Nat → Int}
    (hle : ∀ a, 1 ≤ a → a ≤ n → g a ≤ h a) :
    sum1 n g ≤ sum1 n h := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sum1]
    have h1 := ih (fun a ha1 ha2 => hle a ha1 (Nat.le_succ_of_le ha2))
    have h2 := hle (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_refl _)
    omega
private theorem sum1_lbOdd (n k : Nat) (hk : 1 ≤ k) :
    sum1 k (fun a => if a = 1 then (n : Int) - 1 else if a % 2 = 0 then -1 else 0) =
    (n : Int) - 1 - ((k / 2 : Nat) : Int) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [sum1]
    · have hm1 : 1 ≤ m := by omega
      simp only [sum1]
      rw [ih hm1]
      have hpar : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
        simp [hm, h0, hdiv]
        omega
      · have hne0 : (m + 1) % 2 ≠ 0 := by omega
        have hdiv : (m + 1) / 2 = m / 2 := by omega
        simp [hm, hne0, hdiv]
private theorem sum1_one_indicator (n k : Nat) (hk : 1 ≤ k) :
    sum1 k (fun a => if a = 1 then (n : Int) - 1 else 0) = (n : Int) - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [sum1]
    · have hm1 : 1 ≤ m := by omega
      simp only [sum1, ih hm1]
      simp [hm]
private theorem sum1_oddTailCount (n k : Nat) :
    sum1 k (fun a => if a % 2 = 1 ∧ n < 2 * a then (1 : Int) else 0) =
    (((k + 1) / 2 : Nat) : Int) - (((Nat.min k (n / 2) + 1) / 2 : Nat) : Int) := by
  induction k with
  | zero => simp [sum1]
  | succ m ih =>
    simp only [sum1, ih]
    by_cases hle : m + 1 ≤ n / 2
    · have hmin1 : Nat.min (m + 1) (n / 2) = m + 1 := Nat.min_eq_left hle
      have hmin0 : Nat.min m (n / 2) = m := Nat.min_eq_left (by omega)
      have hnot : ¬ (n < 2 * (m + 1)) := by omega
      simp [hnot, hmin1, hmin0]
    · have hgt : n / 2 ≤ m := by omega
      have hmin1 : Nat.min (m + 1) (n / 2) = n / 2 := Nat.min_eq_right (by omega)
      have hmin0 : Nat.min m (n / 2) = n / 2 := Nat.min_eq_right hgt
      have hlt : n < 2 * (m + 1) := by omega
      have hpar : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have hne : (m + 1) % 2 ≠ 1 := by omega
        have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
        simp [hne, hmin1, hmin0, hdiv]
      · have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
        simp [h1, hlt, hmin1, hmin0, hdiv]
        omega
/-! ### 2. Lower bound Δ(n) ≥ 2 for all n ≥ 4 -/
theorem canonicalDelta_ge_two_odd (n : Nat) (hn_odd : n % 2 = 1) (hn5 : 5 ≤ n) :
    2 ≤ canonicalDelta n := by
  rw [canonicalDelta_eq_sum_rowSum]
  let lb : Nat → Int := fun a =>
    if a = 1 then (n : Int) - 1 else if a % 2 = 0 then -1 else 0
  have hle : sum1 n lb ≤ sum1 n (fun a => rowSum n a) := by
    apply sum1_le_sum1
    intro a ha1 han
    dsimp [lb]
    by_cases h1 : a = 1
    · subst h1
      simp [rowSum_one n (by omega)]
    · have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hpar with heven | hodd
      · simp only [h1, heven, ↓reduceIte]
        rw [rowSum_even n a ha1 heven han, hn_odd]
        omega
      · have hne0 : a % 2 ≠ 0 := by omega
        simp only [h1, hne0, ↓reduceIte]
        by_cases h2a : 2 * a ≤ n
        · exact rowSum_odd_nonneg n a ha1 hodd h2a
        · have hlt : n < 2 * a := by omega
          rw [rowSum_odd_tail_odd_n n a hn_odd ha1 hodd han hlt]
          exact Int.le_refl 0
  have hlb : sum1 n lb = (n : Int) - 1 - ((n / 2 : Nat) : Int) :=
    sum1_lbOdd n n (by omega)
  omega
theorem canonicalDelta_ge_two_even (n : Nat) (hn_even : n % 2 = 0) (hn4 : 4 ≤ n) :
    2 ≤ canonicalDelta n := by
  rw [canonicalDelta_eq_sum_rowSum]
  let lb : Nat → Int := fun a =>
    (if a = 1 then (n : Int) - 1 else 0) + (if a % 2 = 1 ∧ n < 2 * a then -1 else 0)
  have hle : sum1 n lb ≤ sum1 n (fun a => rowSum n a) := by
    apply sum1_le_sum1
    intro a ha1 han
    dsimp [lb]
    by_cases h1 : a = 1
    · subst h1
      have hnot : ¬ (n < 2 * 1) := by omega
      simp [hnot, rowSum_one n (by omega)]
    · have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hpar with heven | hodd
      · have hne1 : a % 2 ≠ 1 := by omega
        simp only [h1, hne1, false_and, ↓reduceIte]
        rw [rowSum_even n a ha1 heven han, hn_even]
        omega
      · by_cases hlt : n < 2 * a
        · simp only [h1, hodd, hlt, and_self, ↓reduceIte]
          have hge := rowSum_odd_ge_neg_one n a ha1 hodd han
          omega
        · simp only [h1, hodd, hlt, and_false, ↓reduceIte]
          have h2a : 2 * a ≤ n := by omega
          have hnn := rowSum_odd_nonneg n a ha1 hodd h2a
          omega
  have hsum : sum1 n lb =
      sum1 n (fun a => if a = 1 then (n : Int) - 1 else 0) +
      sum1 n (fun a => if a % 2 = 1 ∧ n < 2 * a then -1 else 0) :=
    sum1_add n _ _
  have hneg :
      sum1 n (fun a => if a % 2 = 1 ∧ n < 2 * a then (-1 : Int) else 0) =
      - sum1 n (fun a => if a % 2 = 1 ∧ n < 2 * a then (1 : Int) else 0) := by
    have gen : ∀ (P : Nat → Prop) [DecidablePred P] (k : Nat),
        sum1 k (fun a => if P a then (-1 : Int) else 0) =
        - sum1 k (fun a => if P a then (1 : Int) else 0) := by
      intro P _ k
      induction k with
      | zero => rfl
      | succ m ih =>
        simp only [sum1]
        rw [ih]
        split <;> omega
    exact gen (fun a => a % 2 = 1 ∧ n < 2 * a) n
  have h1 := sum1_one_indicator n n (by omega)
  have h2 := sum1_oddTailCount n n
  have hmin : Nat.min n (n / 2) = n / 2 := Nat.min_eq_right (Nat.div_le_self n 2)
  rw [hmin] at h2
  omega
theorem canonicalDelta_ge_two (n : Nat) (hn4 : 4 ≤ n) : 2 ≤ canonicalDelta n := by
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with heven | hodd
  · exact canonicalDelta_ge_two_even n heven hn4
  · exact canonicalDelta_ge_two_odd n hodd (by omega)
/-! ### 3. Impossibility for n ≥ 4 and explicit witnesses for n ∈ {1, 2, 3} -/
theorem not_remainder_cordial_ge4 (n : Nat) (hn4 : 4 ≤ n) : ¬ IsRemainderCordialKn n := by
  rintro ⟨f, hf, hcord⟩
  have hdiff := edgeCount_diff_eq_canonicalDelta n f hf
  have hdelta := canonicalDelta_ge_two n hn4
  rw [hdiff] at hcord
  omega
private theorem idBijection (n : Nat) : IsBijectionTo1N n (fun i => i + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; omega
  · intro i j _ _ heq; omega
  · intro y hy1 hy2
    exact ⟨y - 1, by omega, by omega⟩
theorem remainder_cordial_1 : IsRemainderCordialKn 1 :=
  ⟨fun i => i + 1, idBijection 1, by decide⟩
theorem remainder_cordial_2 : IsRemainderCordialKn 2 :=
  ⟨fun i => i + 1, idBijection 2, by decide⟩
theorem remainder_cordial_3 : IsRemainderCordialKn 3 :=
  ⟨fun i => i + 1, idBijection 3, by decide⟩
/-! ### 4. Main Theorem: Complete Characterization of Remainder Cordiality of K_n -/
theorem kn_remainder_cordial_iff (n : Nat) (hn : 1 ≤ n) :
    IsRemainderCordialKn n ↔ n ≤ 3 := by
  constructor
  · intro hcord
    by_cases hle : n ≤ 3
    · exact hle
    · exfalso
      exact not_remainder_cordial_ge4 n (by omega) hcord
  · intro hle
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact remainder_cordial_1
    · exact remainder_cordial_2
    · exact remainder_cordial_3
end RemainderCordial
