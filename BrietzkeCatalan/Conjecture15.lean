module
public import BrietzkeCatalan.Basic

/-!
# Complete Proof of Conjecture 15 of Brietzke (JIS 2024, Art. 24.3.4, p. 18)

For every `n : Nat`,
`b(n) := ∑_{j = 0}^n (d(n, 4j) - d(n, 4j + 2)) = 2^n`.

Proved purely over `Int` via antisymmetry `dTilde n (-k - 2) = -dTilde n k`
and the 4-multisection Pascal rotation `U(N + 2) = -2 V(N)`, `V(N + 2) = 2 U(N)`.
-/

@[expose] public section

namespace BrietzkeCatalan

/-! ## 1. Mod-4 Multisections of Pascal's Triangle -/

/-- `S4 N r = ∑_{m ≡ r (mod 4)} C(N, m)`. -/
def S4 (N : Nat) (r : Nat) : Int :=
  sumInt 0 (N + 1) (fun x => if x % 4 = ((r % 4 : Nat) : Int) then binom N x else 0)

theorem S4_zero (r : Nat) : S4 0 r = if r % 4 = 0 then 1 else 0 := by
  unfold S4
  simp only [sumInt, binom_zero]
  split <;> split <;> first | omega | (split <;> omega)

/-- Cyclic Pascal recurrence `S4 (N + 1) r = S4 N r + S4 N (r + 3)`. -/
theorem S4_succ (N r : Nat) : S4 (N + 1) r = S4 N r + S4 N (r + 3) := by
  unfold S4
  have h1 : sumInt 0 (N + 1 + 1) (fun x =>
      if x % 4 = ((r % 4 : Nat) : Int) then binom (N + 1) x else 0) =
    sumInt 0 (N + 1 + 1) (fun x =>
      (if x % 4 = ((r % 4 : Nat) : Int) then binom N x else 0) +
      (if x % 4 = ((r % 4 : Nat) : Int) then binom N (x - 1) else 0)) := by
    apply sumInt_congr
    intro x _ _
    by_cases hmod : x % 4 = ((r % 4 : Nat) : Int)
    · simp only [hmod, ↓reduceIte, binom_succ]
    · simp only [hmod, ↓reduceIte, Int.add_zero]
  rw [h1, sumInt_add]
  have hA : sumInt 0 (N + 1 + 1) (fun x =>
      if x % 4 = ((r % 4 : Nat) : Int) then binom N x else 0) =
    sumInt 0 (N + 1) (fun x => if x % 4 = ((r % 4 : Nat) : Int) then binom N x else 0) := by
    rw [sumInt_succ]
    have hz : binom N (0 + ((N + 1 : Nat) : Int)) = 0 := binom_gt N (by omega)
    simp only [hz, ite_self, Int.add_zero]
  have hB : sumInt 0 (N + 1 + 1) (fun x =>
      if x % 4 = ((r % 4 : Nat) : Int) then binom N (x - 1) else 0) =
    sumInt 0 (N + 1) (fun x => if x % 4 = (((r + 3) % 4 : Nat) : Int) then binom N x else 0) := by
    rw [sumInt_succ_left]
    have hz0 : binom N ((0 : Int) - 1) = 0 := binom_neg N (by omega)
    simp only [hz0, ite_self, Int.zero_add]
    have hsh := sumInt_shift 0 1 (N + 1)
      (fun x => if x % 4 = ((r % 4 : Nat) : Int) then binom N (x - 1) else 0)
    have h01 : (0 : Int) + 1 = 1 := by omega
    rw [h01] at hsh
    rw [← hsh]
    apply sumInt_congr
    intro x hx1 _
    have hsub : x + 1 - 1 = x := by omega
    rw [hsub]
    have hmod_iff : (x + 1) % 4 = ((r % 4 : Nat) : Int) ↔ x % 4 = (((r + 3) % 4 : Nat) : Int) := by
      omega
    by_cases hm : x % 4 = (((r + 3) % 4 : Nat) : Int)
    · have hm' : (x + 1) % 4 = ((r % 4 : Nat) : Int) := hmod_iff.mpr hm
      simp only [hm, hm', ↓reduceIte]
    · have hne : (x + 1) % 4 ≠ ((r % 4 : Nat) : Int) := fun h => hm (hmod_iff.mp h)
      simp only [hm, hne, ↓reduceIte]
  rw [hA, hB]

/-! ## 2. Real and Imaginary Parts of `(1 + i)^N` Purely over `Int` -/

def U4 (N : Nat) : Int := S4 N 0 - S4 N 2
def V4 (N : Nat) : Int := S4 N 1 - S4 N 3

theorem U4_zero : U4 0 = 1 := by simp [U4, S4_zero]
theorem V4_zero : V4 0 = 0 := by simp [V4, S4_zero]

theorem U4_succ (N : Nat) : U4 (N + 1) = U4 N - V4 N := by
  unfold U4 V4
  have h0 := S4_succ N 0
  have h2 := S4_succ N 2
  have hmod3 : S4 N (0 + 3) = S4 N 3 := rfl
  have hmod1 : S4 N (2 + 3) = S4 N 1 := by unfold S4; rfl
  rw [h0, h2, hmod3, hmod1]
  omega

theorem V4_succ (N : Nat) : V4 (N + 1) = V4 N + U4 N := by
  unfold U4 V4
  have h1 := S4_succ N 1
  have h3 := S4_succ N 3
  have hmod0 : S4 N (1 + 3) = S4 N 0 := by unfold S4; rfl
  have hmod2 : S4 N (3 + 3) = S4 N 2 := by unfold S4; rfl
  rw [h1, h3, hmod0, hmod2]
  omega

theorem U4_add_two (N : Nat) : U4 (N + 2) = -2 * V4 N := by
  rw [U4_succ, U4_succ, V4_succ]; omega

theorem V4_add_two (N : Nat) : V4 (N + 2) = 2 * U4 N := by
  rw [V4_succ, V4_succ, U4_succ]; omega

/-- The rotated linear combination `R4 n` equals `2^(n+1)` for every `n : Nat`. -/
def R4 (n : Nat) : Int :=
  match n % 4 with
  | 0 => U4 (2 * n + 1) + V4 (2 * n + 1)
  | 1 => -U4 (2 * n + 1) + V4 (2 * n + 1)
  | 2 => -U4 (2 * n + 1) - V4 (2 * n + 1)
  | _ => U4 (2 * n + 1) - V4 (2 * n + 1)

theorem R4_eq_pow (n : Nat) : R4 n = (2 : Int) ^ (n + 1) := by
  induction n with
  | zero =>
    unfold R4
    simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add, U4_succ, V4_succ, U4_zero, V4_zero]
    rfl
  | succ n ih =>
    have hpow : (2 : Int) ^ (n + 1 + 1) = 2 * (2 : Int) ^ (n + 1) := by
      rw [Int.pow_succ]; omega
    rw [hpow, ← ih]
    unfold R4
    have h2 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [h2, U4_add_two, V4_add_two]
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have h1 : (n + 1) % 4 = 1 := by omega
      simp [h, h1]; omega
    · have h1 : (n + 1) % 4 = 2 := by omega
      simp [h, h1]; omega
    · have h1 : (n + 1) % 4 = 3 := by omega
      simp [h, h1]; omega
    · have h1 : (n + 1) % 4 = 0 := by omega
      simp [h, h1]; omega

/-! ## 3. Exact Link to Brietzke's `b(n)` and Proof of Conjecture 15 -/

/--
`bSeq n = ∑_{j = 0}^n (d(n, 4j) - d(n, 4j + 2))`.
Since `d(n, k) = 0` for `k > n`, this equals the infinite sum `∑_{j=0}^∞ (d(n, 4j) - d(n, 4j + 2))`.
-/
def bSeq (n : Nat) : Int :=
  sumInt 0 (n + 1) (fun j => dTrunc n (4 * j) - dTrunc n (4 * j + 2))

/-- Range independence: extending the upper limit beyond `n` does not change `bSeq n`. -/
theorem bSeq_eq_any_upper (n M : Nat) (hM : n < M) :
    sumInt 0 M (fun j => dTrunc n (4 * j) - dTrunc n (4 * j + 2)) = bSeq n := by
  unfold bSeq
  apply sumInt_extend (by omega) (by omega)
  intro j hj
  rcases hj with hlt | hge
  · unfold dTrunc
    have h1 : ¬ (0 ≤ 4 * j ∧ 4 * j ≤ (n : Int)) := by omega
    have h2 : ¬ (0 ≤ 4 * j + 2 ∧ 4 * j + 2 ≤ (n : Int)) := by omega
    simp only [h1, h2, ↓reduceIte, Int.sub_self]
  · have h1 : (n : Int) < 4 * j := by omega
    have h2 : (n : Int) < 4 * j + 2 := by omega
    rw [dTrunc_eq_dTilde_of_nonneg n (by omega), dTrunc_eq_dTilde_of_nonneg n (by omega)]
    rw [dTilde_eq_zero_of_gt n h1, dTilde_eq_zero_of_gt n h2]
    omega

/-- Doubling via antisymmetry `dTilde n (-k - 2) = -dTilde n k`. -/
theorem two_mul_bSeq (n : Nat) :
    2 * bSeq n = sumInt (-(n : Int) - 1) (2 * n + 2)
      (fun j => dTilde n (4 * j) - dTilde n (4 * j + 2)) := by
  have hlen : 2 * n + 2 = (n + 1) + (n + 1) := by omega
  rw [hlen, sumInt_split]
  have hmid : -(n : Int) - 1 + ((n + 1 : Nat) : Int) = 0 := by omega
  rw [hmid]
  have hpos : sumInt 0 (n + 1) (fun j => dTilde n (4 * j) - dTilde n (4 * j + 2)) = bSeq n := by
    unfold bSeq
    apply sumInt_congr
    intro j hj1 _
    rw [dTrunc_eq_dTilde_of_nonneg n (by omega), dTrunc_eq_dTilde_of_nonneg n (by omega)]
  have hneg : sumInt (-(n : Int) - 1) (n + 1) (fun j => dTilde n (4 * j) - dTilde n (4 * j + 2)) =
      bSeq n := by
    rw [← hpos]
    have hrev := sumInt_reverse (-(n : Int) - 1) (n + 1)
      (fun j => dTilde n (4 * j) - dTilde n (4 * j + 2))
    rw [← hrev]
    have hsh := sumInt_shift (-(n : Int) - 1) ((n + 1 : Nat) : Int) (n + 1)
      (fun j => dTilde n (4 * j) - dTilde n (4 * j + 2))
    have h0 : -(n : Int) - 1 + ((n + 1 : Nat) : Int) = 0 := by omega
    rw [h0] at hsh
    rw [← hsh]
    apply sumInt_congr
    intro j _ _
    have hk1 : 4 * (2 * (-(n : Int) - 1) + ((n + 1 : Nat) : Int) - 1 - j) =
        -(4 * (j + ((n + 1 : Nat) : Int)) + 2) - 2 := by omega
    have hk2 : 4 * (2 * (-(n : Int) - 1) + ((n + 1 : Nat) : Int) - 1 - j) + 2 =
        -(4 * (j + ((n + 1 : Nat) : Int))) - 2 := by omega
    rw [hk2, hk1, dTilde_reflect, dTilde_reflect]
    omega
  rw [hpos, hneg]
  omega

/-- Reindexing each binomial progression in `2 * bSeq n` onto `S4 (2 * n + 1)`. -/
theorem two_mul_bSeq_eq_R4 (n : Nat) : 2 * bSeq n = R4 n := by
  rw [two_mul_bSeq]
  have hrew : sumInt (-(n : Int) - 1) (2 * n + 2)
      (fun j => dTilde n (4 * j) - dTilde n (4 * j + 2)) =
    sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) + (-4) * j)) -
    sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - 1 + (-4) * j)) -
    sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - 2 + (-4) * j)) +
    sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - 3 + (-4) * j)) := by
    rw [← sumInt_sub, ← sumInt_sub, ← sumInt_add]
    apply sumInt_congr
    intro j _ _
    unfold dTilde
    have e1 : (n : Int) - 4 * j = (n : Int) + (-4) * j := by omega
    have e2 : (n : Int) - 4 * j - 1 = (n : Int) - 1 + (-4) * j := by omega
    have e3 : (n : Int) - (4 * j + 2) = (n : Int) - 2 + (-4) * j := by omega
    have e4 : (n : Int) - (4 * j + 2) - 1 = (n : Int) - 3 + (-4) * j := by omega
    rw [e2, e4, e1, e3]
    omega
  rw [hrew]
  have hfilt : ∀ (off : Int) (r : Nat), r < 4 → ((n : Int) - off) % 4 = (r : Int) →
      0 ≤ off → off ≤ 3 →
      sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - off + (-4) * j)) =
      S4 (2 * n + 1) r := by
    intro off r hr hmod ho1 ho2
    unfold S4
    have hrm : r % 4 = r := Nat.mod_eq_of_lt hr
    rw [hrm]
    exact sumInt_filter_affine (2 * n + 1) 4 (by omega) r hr (-(n : Int) - 1) (2 * n + 2)
      ((n : Int) - off) (-4) (Or.inr rfl) hmod (binom (2 * n + 1))
      (fun x hx => by rcases hx with hlt | hgt; exact binom_neg _ hlt; exact binom_gt _ hgt)
      (fun x hx1 hx2 hxmod => by
        refine ⟨((n : Int) - off - x) / 4, ?_, ?_, ?_⟩ <;> omega)
  have hS0 : sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) + (-4) * j)) =
      S4 (2 * n + 1) (n % 4) := by
    have h := hfilt 0 (n % 4) (Nat.mod_lt n (by omega)) (by omega) (by omega) (by omega)
    simpa using h
  have hS1 : sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - 1 + (-4) * j)) =
      S4 (2 * n + 1) ((n + 3) % 4) :=
    hfilt 1 ((n + 3) % 4) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)
  have hS2 : sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - 2 + (-4) * j)) =
      S4 (2 * n + 1) ((n + 2) % 4) :=
    hfilt 2 ((n + 2) % 4) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)
  have hS3 : sumInt (-(n : Int) - 1) (2 * n + 2) (fun j => binom (2 * n + 1) ((n : Int) - 3 + (-4) * j)) =
      S4 (2 * n + 1) ((n + 1) % 4) :=
    hfilt 3 ((n + 1) % 4) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)
  rw [hS0, hS1, hS2, hS3]
  unfold R4 U4 V4
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · have e1 : (n + 3) % 4 = 3 := by omega
    have e2 : (n + 2) % 4 = 2 := by omega
    have e3 : (n + 1) % 4 = 1 := by omega
    simp [h, e1, e2, e3]; omega
  · have e1 : (n + 3) % 4 = 0 := by omega
    have e2 : (n + 2) % 4 = 3 := by omega
    have e3 : (n + 1) % 4 = 2 := by omega
    simp [h, e1, e2, e3]; omega
  · have e1 : (n + 3) % 4 = 1 := by omega
    have e2 : (n + 2) % 4 = 0 := by omega
    have e3 : (n + 1) % 4 = 3 := by omega
    simp [h, e1, e2, e3]; omega
  · have e1 : (n + 3) % 4 = 2 := by omega
    have e2 : (n + 2) % 4 = 1 := by omega
    have e3 : (n + 1) % 4 = 0 := by omega
    simp [h, e1, e2, e3]; omega

/--
**Headline Theorem (Conjecture 15 of Brietzke, JIS 2024, Art. 24.3.4, p. 18)**:
For every `n : Nat`,
`∑_{j = 0}^n (d(n, 4j) - d(n, 4j + 2)) = 2^n`.
-/
theorem conjecture_15 (n : Nat) : bSeq n = (2 : Int) ^ n := by
  have h1 := two_mul_bSeq_eq_R4 n
  rw [R4_eq_pow] at h1
  have h2 : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by
    rw [Int.pow_succ]; omega
  rw [h2] at h1
  omega

end BrietzkeCatalan
