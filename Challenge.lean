module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Push
@[expose] public section

namespace ForbiddenSumComplementary
open Finset
def M_val (m : ℕ) : ℕ := (m + 1) * (m - 2) / 2

def delta_val (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if t % 2 = 0 then m * delta_val m t - 1 else m * delta_val m t + 1

def u_val (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if t % 2 = 0 then m * u_val m t + M_val m else m * u_val m t + 1

def v_val (m t : ℕ) : ℕ := u_val m t + (M_val m - 1) * delta_val m t

def phaseOf (m k : ℕ) : ℕ :=
  if h : 1 ≤ k then
    ((Finset.range (k + 1)).filter (fun t => u_val m t ≤ k)).max' (by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simpa [u_val] using h)
  else 0

def e_star (m k : ℕ) : ℕ :=
  let t := phaseOf m k
  let u := u_val m t
  let d := delta_val m t
  let steps := min (M_val m) ((k - u + d - 1) / d)
  if t % 2 = 0 then M_val m - steps else steps

def p_star (m k : ℕ) : ℕ := m * k + e_star m k

def b_star (m k : ℕ) : ℕ := p_star m k + k

def g_star (m n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => p_star m k < n)).card

def a_star (m n : ℕ) : ℕ := n + g_star m n

structure IsForbiddenSumPair (m : ℕ) (a b : ℕ → ℕ) : Prop where
  a_strictMono : ∀ n₁ n₂, 1 ≤ n₁ → n₁ < n₂ → a n₁ < a n₂
  b_strictMono : ∀ k₁ k₂, 1 ≤ k₁ → k₁ < k₂ → b k₁ < b k₂
  a_pos : ∀ n ≥ 1, 1 ≤ a n
  b_eq_sum : ∀ k ≥ 1, b k = ∑ j ∈ Finset.range m, a (k + j)
  complementary : ∀ x ≥ 1, (∃ n ≥ 1, a n = x) ↔ ¬ (∃ k ≥ 1, b k = x)

def S_block (m k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else m * v_val m (2 * (k - 2)) + 2

def E_block (m k : ℕ) : ℕ :=
  if k ≤ 1 then m else m * (u_val m (2 * (k - 2) + 1) + 1)

open Finset
theorem echo_law (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (g_star m (k + m) : ℤ) - (g_star m k : ℤ) =
      1 + ((e_star m (k + 1) : ℤ) - (e_star m k : ℤ)) := by sorry
theorem b_star_eq_sum_a_star (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    b_star m k = ∑ j ∈ Finset.range m, a_star m (k + j) := by sorry
theorem forbidden_sum_pair_exists (m : ℕ) (hm : 3 ≤ m) :
    IsForbiddenSumPair m (a_star m) (b_star m) := by sorry
theorem forbidden_sum_pair_unique (m : ℕ) (hm : 3 ≤ m) {a b : ℕ → ℕ}
    (h : IsForbiddenSumPair m a b) :
    (∀ n ≥ 1, a n = a_star m n) ∧ (∀ k ≥ 1, b k = b_star m k) := by sorry
theorem universal_envelope_bounds (m : ℕ) (hm : 3 ≤ m) {a b : ℕ → ℕ}
    (h : IsForbiddenSumPair m a b) :
    (∀ n ≥ 1, a n ≤ ((m + 1) * n - 1) / m ∧ ((m + 1) * n - 1) / m ≤ a n + m / 2) ∧
    (∀ j : ℕ, ∃ n ≥ u_val m (2 * j + 2), ((m + 1) * n - 1) / m = a n + m / 2) := by sorry
theorem stable_blocks_exact (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) {a b : ℕ → ℕ}
    (h : IsForbiddenSumPair m a b) :
    (∀ n, S_block m k ≤ n → n ≤ E_block m k → a n = ((m + 1) * n - 1) / m) ∧
    a (E_block m k + 1) < ((m + 1) * (E_block m k + 1) - 1) / m ∧
    (2 ≤ k → a (S_block m k - 1) < ((m + 1) * (S_block m k - 1) - 1) / m) := by sorry
theorem a394676_complete_resolution {a b : ℕ → ℕ} (h : IsForbiddenSumPair 4 a b) :
    (∀ n ≥ 1, a n ≤ (5 * n - 1) / 4 ∧ (5 * n - 1) / 4 ≤ a n + 2) ∧
    (∀ k ≥ 1, E_block 4 k - S_block 4 k + 1 = 16 ^ (k - 1) + 3 ∧
      (∀ n, S_block 4 k ≤ n → n ≤ E_block 4 k → a n = (5 * n - 1) / 4)) ∧
    (∀ k ≥ 2, 5 * S_block 4 k + 2 = 7 * 16 ^ (k - 1) ∧ 5 * E_block 4 k = 12 * 16 ^ (k - 1) + 8) ∧
    (S_block 4 1 = 1 ∧ E_block 4 1 = 4 ∧
     S_block 4 2 = 22 ∧ E_block 4 2 = 40 ∧
     S_block 4 3 = 358 ∧ E_block 4 3 = 616 ∧
     S_block 4 4 = 5734 ∧ E_block 4 4 = 9832 ∧
     S_block 4 5 = 91750 ∧ E_block 4 5 = 157288) := by sorry
end ForbiddenSumComplementary
