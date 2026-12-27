/-
RemainderCordial/Defs.lean
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry).
Exact formal definitions of remainder cordial labelings on complete graphs K_n,
bijection conditions onto {1, ..., n}, edge parity counts, and canonical delta sum.
-/
namespace RemainderCordial
/-- Remainder edge label of two vertex labels x and y:
    max(x, y) mod min(x, y). -/
def remLabel (x y : Nat) : Nat :=
  if y ≤ x then x % y else y % x
theorem remLabel_comm (x y : Nat) : remLabel x y = remLabel y x := by
  simp only [remLabel]
  by_cases h1 : y ≤ x
  · by_cases h2 : x ≤ y
    · have hxy : x = y := Nat.le_antisymm h2 h1
      subst hxy; rfl
    · simp [h1, h2]
  · have h2 : x ≤ y := Nat.le_of_not_le h1
    simp [h1, h2]
theorem remLabel_of_lt {a b : Nat} (hab : a < b) : remLabel a b = b % a := by
  simp only [remLabel]
  have h : ¬ (b ≤ a) := Nat.not_le_of_gt hab
  simp [h]
/-- Sign of a remainder: +1 if r is even, -1 if r is odd. -/
def paritySign (r : Nat) : Int :=
  if r % 2 = 0 then 1 else -1
/-- Signed contribution of an unordered/ordered pair with distinct labels. -/
def remSign (x y : Nat) : Int :=
  if x = y then 0 else paritySign (remLabel x y)
theorem remSign_comm (x y : Nat) : remSign x y = remSign y x := by
  simp only [remSign]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun hxy => h hxy.symm
    simp [h, h', remLabel_comm]
theorem remSign_self (x : Nat) : remSign x x = 0 := by
  simp [remSign]
theorem remSign_of_lt {a b : Nat} (hab : a < b) : remSign a b = paritySign (b % a) := by
  have hne : a ≠ b := Nat.ne_of_lt hab
  simp [remSign, hne, remLabel_of_lt hab]
/-- A function f : Nat → Nat is a bijection from {0, ..., n-1} to {1, ..., n}. -/
structure IsBijectionTo1N (n : Nat) (f : Nat → Nat) : Prop where
  bounds : ∀ i, i < n → 1 ≤ f i ∧ f i ≤ n
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  surj : ∀ y, 1 ≤ y → y ≤ n → ∃ i, i < n ∧ f i = y
/-- Standard finite sum ∑_{i=0}^{n-1} g i in Nat. -/
def natSum0 (n : Nat) (g : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => natSum0 k g + g k
/-- Standard finite sum ∑_{i=0}^{n-1} g i in Int. -/
def sum0 (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sum0 k g + g k
/-- Standard finite sum ∑_{a=1}^{n} g a in Int. -/
def sum1 (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sum1 k g + g (k + 1)
/-- Number of edges {i, j} (0 ≤ i < j < n) of K_n with even remainder label under f. -/
def edgeEvenCount (n : Nat) (f : Nat → Nat) : Nat :=
  natSum0 n (fun i => natSum0 n (fun j => if i < j ∧ remLabel (f i) (f j) % 2 = 0 then 1 else 0))
/-- Number of edges {i, j} (0 ≤ i < j < n) of K_n with odd remainder label under f. -/
def edgeOddCount (n : Nat) (f : Nat → Nat) : Nat :=
  natSum0 n (fun i => natSum0 n (fun j => if i < j ∧ remLabel (f i) (f j) % 2 = 1 then 1 else 0))
/-- Clean recursive formulation of edge signed sum over 0 ≤ i < j < n. -/
def edgeSignedSum (n : Nat) (f : Nat → Nat) : Int :=
  sum0 n (fun i => sum0 n (fun j => if i < j then paritySign (remLabel (f i) (f j)) else 0))
/-- Canonical signed sum Δ(n) = ∑_{1 ≤ a < b ≤ n} (-1)^{b mod a}. -/
def canonicalDelta (n : Nat) : Int :=
  sum1 n (fun a => sum1 n (fun b => if a < b then paritySign (b % a) else 0))
/-- K_n is remainder cordial if there exists a bijection f : {0..n-1} → {1..n}
    with |η_e(f) - η_o(f)| ≤ 1. -/
def IsRemainderCordialKn (n : Nat) : Prop :=
  ∃ f : Nat → Nat, IsBijectionTo1N n f ∧
    Int.natAbs ((edgeEvenCount n f : Int) - (edgeOddCount n f : Int)) ≤ 1
end RemainderCordial
