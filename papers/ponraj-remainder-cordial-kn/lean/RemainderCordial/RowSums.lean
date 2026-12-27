/-
RemainderCordial/RowSums.lean
Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry).
Exact closed-form evaluation of the row sums
  rowSum n a = ∑_{b = a+1}^{n} (-1)^{b mod a}
for a = 1, even a, and odd a.
-/
import RemainderCordial.BijectionInvariance
namespace RemainderCordial
/-- Row sum S(n, a) = ∑_{b=1}^{n} (if a < b then paritySign (b % a) else 0). -/
def rowSum (n a : Nat) : Int :=
  sum1 n (fun b => if a < b then paritySign (b % a) else 0)
theorem canonicalDelta_eq_sum_rowSum (n : Nat) :
    canonicalDelta n = sum1 n (fun a => rowSum n a) :=
  rfl
theorem rowSum_le_self (n a : Nat) (h : n ≤ a) : rowSum n a = 0 := by
  unfold rowSum
  have hzero : sum1 n (fun b => if a < b then paritySign (b % a) else 0) = sum1 n (fun _ => (0 : Int)) := by
    apply sum1_congr
    intro b _ hbn
    have hna : ¬ (a < b) := by omega
    simp [hna]
  rw [hzero]
  clear h hzero
  induction n with
  | zero => rfl
  | succ k ih => simp only [sum1, ih]; omega
theorem rowSum_succ_of_le (k a : Nat) (hak : a ≤ k) :
    rowSum (k + 1) a = rowSum k a + paritySign ((k + 1) % a) := by
  unfold rowSum
  simp only [sum1]
  have hlt : a < k + 1 := by omega
  simp [hlt]
/-- Exact formula for a = 1: S(n, 1) = n - 1 for all n ≥ 1. -/
theorem rowSum_one (n : Nat) (hn : 1 ≤ n) : rowSum n 1 = (n : Int) - 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      decide
    · have hk1 : 1 ≤ k := by omega
      rw [rowSum_succ_of_le k 1 hk1, ih hk1]
      have hmod : (k + 1) % 1 = 0 := Nat.mod_one (k + 1)
      have hp : paritySign ((k + 1) % 1) = 1 := by simp [hmod, paritySign]
      rw [hp]
      omega
/-- Modulo an even number preserves parity. -/
theorem mod_even_parity (b a : Nat) (ha : a % 2 = 0) : (b % a) % 2 = b % 2 := by
  have hdiv := Nat.div_add_mod b a
  have ha2 : a = 2 * (a / 2) := by omega
  have hmul : a * (b / a) = 2 * ((a / 2) * (b / a)) := by
    calc a * (b / a) = (2 * (a / 2)) * (b / a) := by rw [← ha2]
      _ = 2 * ((a / 2) * (b / a)) := Nat.mul_assoc 2 (a / 2) (b / a)
  omega
/-- Exact formula for even a ≥ 2 and n ≥ a: S(n, a) = -(n % 2). -/
theorem rowSum_even (n a : Nat) (ha_pos : 1 ≤ a) (ha_even : a % 2 = 0) (han : a ≤ n) :
    rowSum n a = -((n % 2 : Nat) : Int) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hka : k + 1 = a
    · rw [hka, rowSum_le_self a a (Nat.le_refl a), ha_even]
      rfl
    · have hak : a ≤ k := by omega
      rw [rowSum_succ_of_le k a hak, ih hak]
      have hpar : ((k + 1) % a) % 2 = (k + 1) % 2 := mod_even_parity (k + 1) a ha_even
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have hp : paritySign ((k + 1) % a) = -1 := by
          have hne : ((k + 1) % a) % 2 ≠ 0 := by omega
          simp [paritySign, hne]
        rw [hp, h0, hk1]
        omega
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hp : paritySign ((k + 1) % a) = 1 := by
          have heq : ((k + 1) % a) % 2 = 0 := by omega
          simp [paritySign, heq]
        rw [hp, h1, hk1]
        omega
/-- Unified exact formula for odd a ≥ 1 and n ≥ a:
    S(n, a) = ⌊n / a⌋ - 1 - ((n mod a) mod 2). -/
theorem rowSum_odd (n a : Nat) (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1) (han : a ≤ n) :
    rowSum n a = ((n / a : Nat) : Int) - 1 - (((n % a) % 2 : Nat) : Int) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hka : k + 1 = a
    · rw [hka, rowSum_le_self a a (Nat.le_refl a)]
      have hdiv : a / a = 1 := Nat.div_self ha_pos
      have hmod : a % a = 0 := Nat.mod_self a
      rw [hdiv, hmod]
      omega
    · have hak : a ≤ k := by omega
      rw [rowSum_succ_of_le k a hak, ih hak]
      have hdivmod_k := Nat.div_add_mod k a
      have hk_rem : k % a < a := Nat.mod_lt k ha_pos
      by_cases hwrap : k % a + 1 = a
      · -- Wrapping from qa + (a - 1) to (q + 1)a + 0
        have hk1_mul : k + 1 = a * (k / a + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hq1 : (k + 1) / a = k / a + 1 := by
          rw [hk1_mul, Nat.mul_div_right _ ha_pos]
        have hr1 : (k + 1) % a = 0 := by
          rw [hk1_mul, Nat.mul_mod_right]
        have hr0_even : (k % a) % 2 = 0 := by omega
        have hp : paritySign ((k + 1) % a) = 1 := by simp [hr1, paritySign]
        rw [hp, hq1, hr1, hr0_even]
        omega
      · -- Non-wrapping: k % a + 1 < a
        have hlt : k % a + 1 < a := by omega
        have hk1_eq : k + 1 = a * (k / a) + (k % a + 1) := by omega
        have hq1 : (k + 1) / a = k / a := by
          have hdiv_eq : (k + 1) / a = (a * (k / a) + (k % a + 1)) / a := congrArg (· / a) hk1_eq
          rw [hdiv_eq, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hlt]
          omega
        have hr1 : (k + 1) % a = k % a + 1 := by
          have hmod_eq : (k + 1) % a = (a * (k / a) + (k % a + 1)) % a := congrArg (· % a) hk1_eq
          rw [hmod_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hpar : (k % a) % 2 = 0 ∨ (k % a) % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · have hne : ((k + 1) % a) % 2 ≠ 0 := by omega
          have hp : paritySign ((k + 1) % a) = -1 := by simp [paritySign, hne]
          have hmod1 : ((k + 1) % a) % 2 = 1 := by omega
          rw [hp, hq1, h0, hmod1]
          omega
        · have heq : ((k + 1) % a) % 2 = 0 := by omega
          have hp : paritySign ((k + 1) % a) = 1 := by simp [paritySign, heq]
          rw [hp, hq1, h1, heq]
          omega
/-- Non-negativity of rowSum n a for odd a with 2a ≤ n. -/
theorem rowSum_odd_nonneg (n a : Nat) (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1) (h2a : 2 * a ≤ n) :
    0 ≤ rowSum n a := by
  have han : a ≤ n := by omega
  rw [rowSum_odd n a ha_pos ha_odd han]
  have hdiv : 2 ≤ n / a := (Nat.le_div_iff_mul_le ha_pos).mpr h2a
  have hmod : (n % a) % 2 ≤ 1 := by omega
  omega
/-- For odd n and odd a with a ≤ n < 2a, rowSum n a = 0. -/
theorem rowSum_odd_tail_odd_n (n a : Nat) (hn_odd : n % 2 = 1)
    (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1) (han : a ≤ n) (hlt : n < 2 * a) :
    rowSum n a = 0 := by
  rw [rowSum_odd n a ha_pos ha_odd han]
  have hdiv : n / a = 1 := by
    have h1 : 1 ≤ n / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by omega)
    have h2 : n / a < 2 := (Nat.div_lt_iff_lt_mul ha_pos).mpr (by omega)
    omega
  have hdivmod := Nat.div_add_mod n a
  have hrem_even : (n % a) % 2 = 0 := by
    have h1 : n = a * 1 + n % a := by rw [← hdiv]; exact hdivmod.symm
    omega
  rw [hdiv, hrem_even]
  omega
/-- For any odd a with a ≤ n, rowSum n a ≥ -1. -/
theorem rowSum_odd_ge_neg_one (n a : Nat) (ha_pos : 1 ≤ a) (ha_odd : a % 2 = 1) (han : a ≤ n) :
    -1 ≤ rowSum n a := by
  rw [rowSum_odd n a ha_pos ha_odd han]
  have hdiv : 1 ≤ n / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by omega)
  have hmod : (n % a) % 2 ≤ 1 := by omega
  omega
end RemainderCordial
