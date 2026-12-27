import Std
namespace A394576Gap

/-- Three indexed phase blocks plus a final singleton. -/
def X (i : Nat) : Nat := if i % 3 = 0 then 1 else 0
def Y (i : Nat) : Nat := if i % 3 < 2 then 1 else 0

def gapWord (A B C i : Nat) : Nat :=
  if i < 3*A then X i
  else if i < 3*(A+B) then Y i
  else if i < 3*(A+B+C) then X i
  else 1

def countBridge (e g : Nat → Nat) : Prop :=
  ∀ n q, 1 ≤ q → (3*q + e q < n ↔ q ≤ g n)

/-- The complementary count lies at q or q−1.
The input is exactly p_star_lt_iff_le_g_star and e_star_le_M at m=3. -/
theorem deficit_of_bridge (e g : Nat → Nat) (he : ∀ q, e q ≤ 2)
    (hg : countBridge e g) (q r : Nat) (hq : 1 ≤ q) (hr : 1 ≤ r) (hr' : r ≤ 3) :
    ((4 * (3*q+r)-1)/3) - (3*q+r+g (3*q+r)) =
      if r ≤ e q then 1 else 0 := by
  have hql : g (3*q+r) ≤ q := by
    apply Nat.le_of_not_gt
    intro hn
    have hh := (hg (3*q+r) (q+1) (by omega)).2 (by omega)
    omega
  have hqb : q-1 ≤ g (3*q+r) := by
    by_cases hq1 : q = 1
    · omega
    · have hq' : 1 ≤ q-1 := by omega
      have hp : 3*(q-1)+e (q-1) < 3*q+r := by have := he (q-1); omega
      exact (hg (3*q+r) (q-1) hq').1 hp
  by_cases h : r ≤ e q
  · have hlt : g (3*q+r) < q := by
      by_cases hn : g (3*q+r) < q
      · exact hn
      · have hp := (hg (3*q+r) q hq).2 (by omega)
        omega
    rw [if_pos h]
    omega
  · have hp : 3*q+e q < 3*q+r := by omega
    have hge := (hg (3*q+r) q hq).1 hp
    rw [if_neg h]
    omega

/-- A ceiling step is one before reaching the first positive plateau. -/
theorem ceil_step_one {u d q : Nat}
    (hd : 1 ≤ d) (hlo : u+1 ≤ q) (hhi : q ≤ u+d) :
    (q-u+d-1)/d = 1 := by
  have h₁ : d ≤ q-u+d-1 := by omega
  have h₂ : q-u+d-1 < d*2 := by omega
  have hlow : 1 ≤ (q-u+d-1)/d :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using h₁)
  have hhigh : (q-u+d-1)/d < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Nat.mul_comm] using h₂)
  omega

/-- Gap structure with explicit phase starts and spans.
The e hypotheses correspond to the odd rising case, M plateau, even fall,
all with strict interval endpoints. -/
theorem wave_gap_word (e g : Nat → Nat) (he : ∀ q, e q ≤ 2)
    (hg : countBridge e g)
    {u A B C : Nat}
    (hX₁ : ∀ q, u+1 ≤ q → q ≤ u+A → e q = 1)
    (hY : ∀ q, u+A+1 ≤ q → q ≤ u+A+B → e q = 2)
    (hX₂ : ∀ q, u+A+B+1 ≤ q → q ≤ u+A+B+C+1 → e q = 1)
    (i : Nat) (hi : i < 3*(A+B+C)+1) :
    let n := 3*(u+1)+1+i
    ((4*n-1)/3) - (n+g n) = gapWord A B C i := by
  let q := u+1+i/3
  let r := 1+i%3
  have hq : 1 ≤ q := by omega
  have hr : 1 ≤ r := by omega
  have hr' : r ≤ 3 := by omega
  have hn : 3*(u+1)+1+i = 3*q+r := by
    dsimp [q,r]
    have := Nat.mod_add_div i 3
    omega
  dsimp
  rw [hn, deficit_of_bridge e g he hg q r hq hr hr']
  unfold gapWord
  by_cases h₁ : i < 3*A
  · rw [if_pos h₁,hX₁ q (by omega) (by omega)]
    dsimp [X,r]
    split <;> split <;> omega
  · rw [if_neg h₁]
    by_cases h₂ : i < 3*(A+B)
    · rw [if_pos h₂,hY q (by omega) (by omega)]
      dsimp [Y,r]
      split <;> split <;> omega
    · rw [if_neg h₂]
      by_cases h₃ : i < 3*(A+B+C)
      · rw [if_pos h₃,hX₂ q (by omega) (by omega)]
        dsimp [X,r]
        split <;> split <;> omega
      · rw [if_neg h₃,hX₂ q (by omega) (by omega)]
        have : r = 1 := by dsimp [r]; omega
        rw [this]
        rfl

/-- Arithmetic identities for the closed OEIS exponents and the number of ones. -/
theorem gap_count_formula (p A B C : Nat) (hp : 0 < p)
    (hA : 4*A+1=p) (hB : B=p) (hC : 4*C+3=3*p) :
    A=(p-1)/4 ∧ C=3*((p-1)/4) ∧
      3*(A+B+C)+1=6*p-2 ∧ A+2*B+C+1=3*p := by omega

/-- Sum of a word indexed by 0,...,n-1. -/
def sumRange (f : Nat → Nat) (n : Nat) : Nat := ((List.range n).map f).sum

theorem sumRange_succ (f : Nat → Nat) (n : Nat) :
    sumRange f (n+1) = sumRange f n + f n := by
  unfold sumRange
  simp [List.range_succ]

theorem sumRange_add (f : Nat → Nat) (n m : Nat) :
    sumRange f (n+m) = sumRange f n + sumRange (fun i => f (n+i)) m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [Nat.add_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i<n, f i=g i) : sumRange f n = sumRange g n := by
  unfold sumRange
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem sum_X (A : Nat) : sumRange X (3*A) = A := by
  induction A with
  | zero => rfl
  | succ A ih =>
    rw [show 3*(A+1)=3*A+1+1+1 by omega, sumRange_succ,sumRange_succ,sumRange_succ,ih]
    unfold X
    have h0 : 3*A % 3 = 0 := by omega
    have h1 : (3*A+1)%3 ≠ 0 := by omega
    have h2 : (3*A+1+1)%3 ≠ 0 := by omega
    simp [h0]

theorem sum_Y (B : Nat) : sumRange Y (3*B) = 2*B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [show 3*(B+1)=3*B+1+1+1 by omega, sumRange_succ,sumRange_succ,sumRange_succ,ih]
    unfold Y
    have h0 : 3*B % 3 < 2 := by omega
    have h1 : (3*B+1)%3 < 2 := by omega
    have h2 : ¬ (3*B+1+1)%3 < 2 := by omega
    simp
    omega

theorem gapWord_sum (A B C : Nat) :
    sumRange (gapWord A B C) (3*(A+B+C)+1) = A+2*B+C+1 := by
  rw [sumRange_succ]
  have ht : gapWord A B C (3*(A+B+C))=1 := by
    unfold gapWord
    simp only [show ¬ 3*(A+B+C)<3*A by omega,show ¬ 3*(A+B+C)<3*(A+B) by omega,
      Nat.lt_irrefl,if_false]
  rw [ht,show 3*(A+B+C)=3*A+3*B+3*C by omega,sumRange_add,sumRange_add]
  have hX1 : sumRange (gapWord A B C) (3*A) = sumRange X (3*A) := by
    apply sumRange_congr
    intro i hi
    unfold gapWord
    rw [if_pos hi]
  have hY : sumRange (fun i => gapWord A B C (3*A+i)) (3*B) = sumRange Y (3*B) := by
    apply sumRange_congr
    intro i hi
    unfold gapWord
    rw [if_neg (by omega),if_pos (by omega)]
    unfold Y
    rw [show (3*A+i)%3=i%3 by omega]
  have hX2 : sumRange (fun i => gapWord A B C (3*A+3*B+i)) (3*C) = sumRange X (3*C) := by
    apply sumRange_congr
    intro i hi
    unfold gapWord
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    unfold X
    rw [show (3*A+3*B+i)%3=i%3 by omega]
  rw [hX1,hY,hX2,sum_X,sum_Y,sum_X]

#print axioms gapWord_sum
#print axioms deficit_of_bridge
#print axioms ceil_step_one
#print axioms wave_gap_word
#print axioms gap_count_formula
end A394576Gap
