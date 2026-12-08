/-
MO513798/Basic.lean
Core definitions: reduced words for the longest permutation revList n,
Matsumoto braid/commutation equivalence, and half-edge indexing.
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

namespace MO513798

def revList (n : Nat) : List Nat :=
  (List.range n).reverse

theorem revList_length (n : Nat) : (revList n).length = n := by
  dsimp [revList]; rw [List.length_reverse, List.length_range]

theorem revList_mem_lt (n x : Nat) (hx : x ∈ revList n) : x < n := by
  dsimp [revList] at hx
  rw [List.mem_reverse, List.mem_range] at hx
  exact hx

def swapAdj : Nat → List Nat → List Nat
  | _, [] => []
  | _, [a] => [a]
  | 0, a :: b :: rest => b :: a :: rest
  | k + 1, a :: b :: rest => a :: swapAdj k (b :: rest)

theorem swapAdj_length (k : Nat) : ∀ xs : List Nat, (swapAdj k xs).length = xs.length
  | [] => by cases k <;> rfl
  | [_] => by cases k <;> rfl
  | a :: b :: rest => by
    cases k with
    | zero => rfl
    | succ k =>
      dsimp [swapAdj, List.length]
      have ih := swapAdj_length k (b :: rest)
      dsimp [List.length] at ih
      omega

theorem swapAdj_mem_iff (k x : Nat) : ∀ xs : List Nat, x ∈ swapAdj k xs ↔ x ∈ xs
  | [] => by cases k <;> exact Iff.rfl
  | [_] => by cases k <;> exact Iff.rfl
  | a :: b :: rest => by
    cases k with
    | zero =>
      dsimp [swapAdj]
      constructor <;> intro h <;> rcases List.mem_cons.mp h with h1 | h2
      · exact List.mem_cons_of_mem _ (h1 ▸ List.mem_cons_self)
      · rcases List.mem_cons.mp h2 with h3 | h4
        · exact h3 ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)
      · exact List.mem_cons_of_mem _ (h1 ▸ List.mem_cons_self)
      · rcases List.mem_cons.mp h2 with h3 | h4
        · exact h3 ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)
    | succ k =>
      dsimp [swapAdj]
      have ih := swapAdj_mem_iff k x (b :: rest)
      constructor <;> intro h <;> rcases List.mem_cons.mp h with h1 | h2
      · exact h1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.mp h2)
      · exact h1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.mpr h2)

def applySwaps : List Nat → List Nat → List Nat
  | [], xs => xs
  | k :: ks, xs => applySwaps ks (swapAdj k xs)

theorem applySwaps_length (w xs : List Nat) : (applySwaps w xs).length = xs.length := by
  induction w generalizing xs with
  | nil => rfl
  | cons k ks ih => dsimp [applySwaps]; rw [ih, swapAdj_length]

theorem applySwaps_append (u v xs : List Nat) :
    applySwaps (u ++ v) xs = applySwaps v (applySwaps u xs) := by
  induction u generalizing xs with
  | nil => rfl
  | cons k ks ih => dsimp [List.cons_append, applySwaps]; exact ih (swapAdj k xs)

def ValidWord (n : Nat) : List Nat → Prop
  | [] => True
  | k :: ks => k + 1 < n ∧ ValidWord n ks

def invCount : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (y < x))).length + invCount xs

def IsReducedFor (xs : List Nat) (w : List Nat) : Prop :=
  ValidWord xs.length w ∧
  applySwaps w xs = List.range xs.length ∧
  w.length = invCount xs

inductive WordStep : List Nat → List Nat → Prop
  | comm (j k : Nat) (h : j + 2 ≤ k ∨ k + 2 ≤ j) (xs : List Nat) :
      WordStep (j :: k :: xs) (k :: j :: xs)
  | braidL (k : Nat) (xs : List Nat) :
      WordStep (k :: (k + 1) :: k :: xs) ((k + 1) :: k :: (k + 1) :: xs)
  | braidR (k : Nat) (xs : List Nat) :
      WordStep ((k + 1) :: k :: (k + 1) :: xs) (k :: (k + 1) :: k :: xs)
  | congr (a : Nat) {u v : List Nat} (h : WordStep u v) :
      WordStep (a :: u) (a :: v)

inductive WordEquiv : List Nat → List Nat → Prop
  | refl (u : List Nat) : WordEquiv u u
  | step {u v : List Nat} (h : WordStep u v) : WordEquiv u v
  | symm {u v : List Nat} (h : WordEquiv u v) : WordEquiv v u
  | trans {u v w : List Nat} (h1 : WordEquiv u v) (h2 : WordEquiv v w) : WordEquiv u w

def pairIdx (a b : Nat) : Nat :=
  if a < b then b * (b - 1) / 2 + a else a * (a - 1) / 2 + b

theorem pairIdx_comm (a b : Nat) : pairIdx a b = pairIdx b a := by
  dsimp [pairIdx]
  by_cases h1 : a < b <;> by_cases h2 : b < a
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · have : a = b := by omega
    subst this; simp

theorem tri_succ (k : Nat) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]; omega
    change (k + 1 + 1) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1)
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

theorem tri_mono (a b : Nat) (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have h1 := tri_succ m
    change a * (a - 1) / 2 ≤ (m + 1) * m / 2
    omega

theorem pairIdx_lt {a b n : Nat} (hab : a < b) (hb : b < n) : pairIdx a b < n * (n - 1) / 2 := by
  dsimp [pairIdx]
  simp only [hab, ↓reduceIte]
  have h1 : b * (b - 1) / 2 + a < (b + 1) * b / 2 := by rw [tri_succ b]; omega
  have h2 : (b + 1) * b / 2 ≤ n * (n - 1) / 2 := by
    have := tri_mono (b + 1) n (by omega); simpa using this
  omega

def halfEdgeOf (n a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Fin (n * (n - 1)) :=
  let idx := 2 * pairIdx a b + (if a < b then 0 else 1)
  have hlt : idx < n * (n - 1) := by
    have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
    by_cases h : a < b
    · have hp : pairIdx a b < n * (n - 1) / 2 := pairIdx_lt h hb
      dsimp [idx]; simp [h]; omega
    · have hba : b < a := by omega
      have hp : pairIdx a b < n * (n - 1) / 2 := by
        rw [pairIdx_comm]; exact pairIdx_lt hba ha
      dsimp [idx]; simp [h]; omega
  ⟨idx, hlt⟩

end MO513798
