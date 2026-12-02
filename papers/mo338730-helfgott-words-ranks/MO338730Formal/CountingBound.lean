import MO338730Formal.RankBoundary

/-!
# Combinatorial Counting Bounds for Signed Chord Diagrams (Theorem 3)

Pure Lean 4.36.0 (zero Mathlib) formalization of the explicit counting upper bound
arising from the dual spanning-tree injection for signed chord diagrams of Euler
genus `γ = n + 1 - b_d(w) ≤ 3 * r`:

  genusUpperBound n r := ∑_{γ = 0}^{min n (3 * r)}
      4 * n * catalan (n - γ) * binom (2 * n) (2 * γ) * doubleFact γ * 2 ^ γ

We prove:
1. `binom_le_two_pow`: `binom m k ≤ 2 ^ m`.
2. `catalan_le_four_pow`: `catalan m ≤ 4 ^ m`.
3. `doubleFact_mono`: `a ≤ b → doubleFact a ≤ doubleFact b`.
4. `genusUpperBound_le`: For all `n, r : Nat`,
   `genusUpperBound n r ≤ 4 * n * (3 * r + 1) * 32 ^ n * doubleFact (3 * r)`.
-/

namespace MO338730Formal

/-- Binomial coefficient `C(n, k)` on `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Double factorial `(2 * k - 1)!!`, i.e., number of chord diagrams on `2 * k` points. -/
def doubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * doubleFact k

/-- Catalan number `C_m = binom (2 * m) m / (m + 1)`. -/
def catalan (m : Nat) : Nat :=
  binom (2 * m) m / (m + 1)

theorem binom_le_two_pow : ∀ m k : Nat, binom m k ≤ 2 ^ m
  | 0, 0 => by decide
  | 0, _ + 1 => by simp [binom]
  | m + 1, 0 => by
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
    exact hpos
  | m + 1, k + 1 => by
    simp only [binom]
    have h1 := binom_le_two_pow m k
    have h2 := binom_le_two_pow m (k + 1)
    rw [Nat.pow_succ]
    omega

theorem catalan_le_four_pow (m : Nat) : catalan m ≤ 4 ^ m := by
  unfold catalan
  have h1 : binom (2 * m) m / (m + 1) ≤ binom (2 * m) m := Nat.div_le_self _ _
  have h2 : binom (2 * m) m ≤ 2 ^ (2 * m) := binom_le_two_pow (2 * m) m
  have h3 : 2 ^ (2 * m) = 4 ^ m := by
    rw [Nat.pow_mul]
  omega

theorem doubleFact_pos : ∀ k : Nat, 1 ≤ doubleFact k
  | 0 => by decide
  | k + 1 => by
    have ih := doubleFact_pos k
    simp only [doubleFact]
    have : 1 * 1 ≤ (2 * k + 1) * doubleFact k := Nat.mul_le_mul (by omega) ih
    omega

theorem doubleFact_mono : ∀ {a b : Nat}, a ≤ b → doubleFact a ≤ doubleFact b
  | a, 0, h => by
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | a, b + 1, h => by
    by_cases hab : a = b + 1
    · subst hab; exact Nat.le_refl _
    · have ih := doubleFact_mono (a := a) (b := b) (by omega)
      simp only [doubleFact]
      have h1 : doubleFact b ≤ (2 * b + 1) * doubleFact b :=
        Nat.le_mul_of_pos_left (doubleFact b) (by omega)
      exact Nat.le_trans ih h1

/-- Single-genus upper bound from the dual spanning-tree injection:
    `4 * n * C_{n - γ} * binom (2 * n) (2 * γ) * (2 * γ - 1)!! * 2 ^ γ`. -/
def genusTerm (n γ : Nat) : Nat :=
  4 * n * catalan (n - γ) * binom (2 * n) (2 * γ) * doubleFact γ * 2 ^ γ

/-- Cumulative upper bound over all Euler genera `0 ≤ γ ≤ min n (3 * r)`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | m + 1 => sumUpTo f m + f (m + 1)

def genusUpperBound (n r : Nat) : Nat :=
  sumUpTo (genusTerm n) (min n (3 * r))

theorem sumUpTo_le (f : Nat → Nat) (M : Nat) :
    ∀ m : Nat, (∀ k ≤ m, f k ≤ M) → sumUpTo f m ≤ (m + 1) * M
  | 0, h => by
    simp only [sumUpTo, Nat.zero_add, Nat.one_mul]
    exact h 0 (Nat.le_refl 0)
  | m + 1, h => by
    have ih := sumUpTo_le f M m (fun k hk => h k (by omega))
    have hm := h (m + 1) (Nat.le_refl _)
    simp only [sumUpTo]
    have hmul : (m + 1 + 1) * M = (m + 1) * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem genusTerm_le (n r γ : Nat) (hγn : γ ≤ n) (hγr : γ ≤ 3 * r) :
    genusTerm n γ ≤ 4 * n * 32 ^ n * doubleFact (3 * r) := by
  unfold genusTerm
  have hc : catalan (n - γ) ≤ 4 ^ n :=
    Nat.le_trans (catalan_le_four_pow (n - γ))
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.sub_le n γ))
  have hb : binom (2 * n) (2 * γ) ≤ 4 ^ n := by
    have h1 := binom_le_two_pow (2 * n) (2 * γ)
    have h2 : 2 ^ (2 * n) = 4 ^ n := by rw [Nat.pow_mul]
    omega
  have hd : doubleFact γ ≤ doubleFact (3 * r) := doubleFact_mono hγr
  have hp : 2 ^ γ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hγn
  have h32 : 4 ^ n * 4 ^ n * 2 ^ n = 32 ^ n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
  calc
    4 * n * catalan (n - γ) * binom (2 * n) (2 * γ) * doubleFact γ * 2 ^ γ
      ≤ 4 * n * 4 ^ n * 4 ^ n * doubleFact (3 * r) * 2 ^ n := by
        have m1 : 4 * n * catalan (n - γ) ≤ 4 * n * 4 ^ n := Nat.mul_le_mul_left _ hc
        have m2 : 4 * n * catalan (n - γ) * binom (2 * n) (2 * γ) ≤ 4 * n * 4 ^ n * 4 ^ n :=
          Nat.mul_le_mul m1 hb
        have m3 : 4 * n * catalan (n - γ) * binom (2 * n) (2 * γ) * doubleFact γ ≤
                  4 * n * 4 ^ n * 4 ^ n * doubleFact (3 * r) :=
          Nat.mul_le_mul m2 hd
        exact Nat.mul_le_mul m3 hp
    _ = 4 * n * (4 ^ n * 4 ^ n * 2 ^ n) * doubleFact (3 * r) := by
        grind
    _ = 4 * n * 32 ^ n * doubleFact (3 * r) := by
        rw [h32]

/-- **Theorem 3 (Explicit Global Counting Bound)**:
    For all `n, r : Nat`,
    `genusUpperBound n r ≤ 4 * n * (3 * r + 1) * 32 ^ n * doubleFact (3 * r)`. -/
theorem genusUpperBound_le (n r : Nat) :
    genusUpperBound n r ≤ 4 * n * (3 * r + 1) * 32 ^ n * doubleFact (3 * r) := by
  unfold genusUpperBound
  let M := 4 * n * 32 ^ n * doubleFact (3 * r)
  have hsum := sumUpTo_le (genusTerm n) M (min n (3 * r)) (fun γ hγ =>
    genusTerm_le n r γ (Nat.le_trans hγ (Nat.min_le_left n (3 * r)))
                       (Nat.le_trans hγ (Nat.min_le_right n (3 * r))))
  have hmin : min n (3 * r) + 1 ≤ 3 * r + 1 :=
    Nat.add_le_add_right (Nat.min_le_right n (3 * r)) 1
  have hmul : (min n (3 * r) + 1) * M ≤ (3 * r + 1) * M :=
    Nat.mul_le_mul_right M hmin
  have hrearr : (3 * r + 1) * M = 4 * n * (3 * r + 1) * 32 ^ n * doubleFact (3 * r) := by
    dsimp only [M]; grind
  rw [← hrearr]
  exact Nat.le_trans hsum hmul

end MO338730Formal

#print axioms MO338730Formal.genusUpperBound_le
