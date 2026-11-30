import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Core SU(2) MacWilliams LP Duality & Racah Alternating-Series Bounds (Open Quantum Problem A41)

This module formalizes:
1. `SU2MacWilliamsFeasible`: the Kubischta–Teixeira / Giannisis Manes–Subramanian–Jiang
   SU(2) MacWilliams linear program for a `K`-dimensional permutation-invariant qubit code
   of length `n` and distance `d`.
2. `macWilliams_dual_infeasible`: the exact Farkas dual infeasibility theorem.
3. `racahTerm` and `racahP`: the exact `₄F₃(-l, l+1, -t, t+1; 1, -n, n+2; 1)` hypergeometric
   representation of the normalized Wigner `6j` entry `P_l^(n)(t) = (n+1) R_n(l, t)`.
4. `alternating_sum_ge_partial3` and `racahP_ge_lb3`: the unconditional alternating-series
   lower bound `P_l^(n)(t) ≥ 1 - T₁ + T₂ - T₃` whenever `(n + 1)² ≥ M⁴ + 16` and `l, t ≤ 2M - 2`.
-/

namespace A41PICodes

open Finset
noncomputable section

/-! ### 1. SU(2) MacWilliams LP Feasibility and Dual Infeasibility -/

/-- Feasibility of the SU(2) MacWilliams linear program for a `K`-dimensional code in `H_n`
detecting spin sectors `0, 1, ..., d - 1` (Kubischta–Teixeira Theorem A1;
Giannisis Manes–Subramanian–Jiang Corollary 6). -/
def SU2MacWilliamsFeasible (n d K : ℕ) (M_mat : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  ∃ A B : Fin (n + 1) → ℝ,
    (∀ t, 0 ≤ A t) ∧
    0 < A ⟨0, Nat.zero_lt_succ n⟩ ∧
    (∀ l, B l = ∑ t : Fin (n + 1), M_mat l t * A t) ∧
    (∀ l, l.val < d → A l = (K : ℝ) * B l) ∧
    (∀ l, A l ≤ (K : ℝ) * B l)

/-- **Theorem 1 (MacWilliams LP Dual Infeasibility)**:
If `α : Fin (n + 1) → ℝ` vanishes for `l ≥ d`, satisfies `α t ≤ K * (M_matᵀ α) t` for all `t`,
and satisfies the strict inequality at `t = 0`, then no feasible `(A, B)` exists. -/
theorem macWilliams_dual_infeasible (n d K : ℕ) (M_mat : Fin (n + 1) → Fin (n + 1) → ℝ)
    (α : Fin (n + 1) → ℝ)
    (hsupp : ∀ l : Fin (n + 1), d ≤ l.val → α l = 0)
    (hge : ∀ t : Fin (n + 1), α t ≤ (K : ℝ) * ∑ l : Fin (n + 1), M_mat l t * α l)
    (hgt0 : α ⟨0, Nat.zero_lt_succ n⟩ <
      (K : ℝ) * ∑ l : Fin (n + 1), M_mat l ⟨0, Nat.zero_lt_succ n⟩ * α l) :
    ¬ SU2MacWilliamsFeasible n d K M_mat := by
  rintro ⟨A, B, hA_nonneg, hA0_pos, hB_eq, hdet, _⟩
  -- Step 1: ∑ l, α l * A l = K * ∑ t, (∑ l, M_mat l t * α l) * A t
  have hEq : (∑ l : Fin (n + 1), α l * A l) =
      ∑ t : Fin (n + 1), ((K : ℝ) * ∑ l : Fin (n + 1), M_mat l t * α l) * A t := by
    have h1 : (∑ l : Fin (n + 1), α l * A l) = ∑ l : Fin (n + 1), α l * ((K : ℝ) * B l) := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hld : l.val < d
      · rw [hdet l hld]
      · rw [hsupp l (Nat.le_of_not_lt hld), zero_mul, zero_mul]
    rw [h1]
    have h2 : (∑ l : Fin (n + 1), α l * ((K : ℝ) * B l)) =
        ∑ l : Fin (n + 1), ∑ t : Fin (n + 1), (K : ℝ) * (M_mat l t * α l) * A t := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hB_eq l, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [h2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum, Finset.sum_mul]
  -- Step 2: Strict inequality ∑ t, α t * A t < ∑ t, (K * (M^T α)_t) * A t
  have hLt : (∑ t : Fin (n + 1), α t * A t) <
      ∑ t : Fin (n + 1), ((K : ℝ) * ∑ l : Fin (n + 1), M_mat l t * α l) * A t := by
    apply Finset.sum_lt_sum
    · intro t _
      exact mul_le_mul_of_nonneg_right (hge t) (hA_nonneg t)
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _, mul_lt_mul_of_pos_right hgt0 hA0_pos⟩
  linarith

/-! ### 2. Exact `₄F₃` Hypergeometric Representation of `P_l^(n)(t)` -/

/-- The `r`-th unsigned term `T_r(l, t, n)` of the `₄F₃(-l, l+1, -t, t+1; 1, -n, n+2; 1)` series. -/
def racahTerm (l t n : ℕ) : ℕ → ℝ
  | 0 => 1
  | r + 1 =>
    racahTerm l t n r *
      ((((l : ℝ) - r) * ((l : ℝ) + 1 + r) * ((t : ℝ) - r) * ((t : ℝ) + 1 + r)) /
       (((r + 1 : ℝ) ^ 2) * (((n : ℝ) - r) * ((n : ℝ) + 2 + r))))

/-- The normalized Wigner `6j` entry `P_l^(n)(t) = (-1)^(n+l+t) (n+1) {n/2 n/2 l; n/2 n/2 t}`. -/
def racahP (l t n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (min l t + 1), (-1 : ℝ) ^ r * racahTerm l t n r

/-- The SU(2) MacWilliams matrix `[M_n]_{l, t} = ((2l + 1) / (n + 1)) P_l^(n)(t)`. -/
def macWilliamsMat (n : ℕ) (l t : Fin (n + 1)) : ℝ :=
  ((2 * (l.val : ℝ) + 1) / ((n : ℝ) + 1)) * racahP l.val t.val n

/-- Alternating sum lower bound: for any nonnegative sequence `a` that is nonincreasing
from index `3` onward, every finite partial sum of length `K + 1 ≥ 4` is `≥ a 0 - a 1 + a 2 - a 3`. -/
lemma alternating_sum_ge_partial3 (a : ℕ → ℝ) (hnn : ∀ r, 0 ≤ a r)
    (hdec : ∀ r, 3 ≤ r → a (r + 1) ≤ a r) (K : ℕ) (hK : 3 ≤ K) :
    a 0 - a 1 + a 2 - a 3 ≤ ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * a r := by
  have htail : ∀ k : ℕ, 0 ≤ ∑ r ∈ Finset.range k, (-1 : ℝ) ^ (r + 4) * a (r + 4) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [Finset.sum_range_one, zero_add]
        have h1 : (-1 : ℝ) ^ 4 = 1 := by norm_num
        rw [h1, one_mul]
        exact hnn 4
      | k' + 2 =>
        have hstep : ∑ r ∈ Finset.range (k' + 2), (-1 : ℝ) ^ (r + 4) * a (r + 4) =
            (∑ r ∈ Finset.range k', (-1 : ℝ) ^ (r + 4) * a (r + 4)) +
            ((-1 : ℝ) ^ (k' + 4) * a (k' + 4) + (-1 : ℝ) ^ (k' + 5) * a (k' + 5)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        -- Even cleaner: peel off the FIRST two terms (r = 0 and r = 1) of the tail!
        have hpeel : ∀ (m : ℕ) (b : ℕ → ℝ), (∀ j, 0 ≤ b j) → (∀ j, b (j + 1) ≤ b j) →
            0 ≤ ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * b r := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ihm =>
            intro b hbnn hbdec
            match m with
            | 0 => simp
            | 1 => simp [hbnn 0]
            | m' + 2 =>
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              have hpair : 0 ≤ (-1 : ℝ) ^ 0 * b 0 + (-1 : ℝ) ^ 1 * b 1 := by
                have := hbdec 0; norm_num; linarith
              have hrest : 0 ≤ ∑ r ∈ Finset.range m', (-1 : ℝ) ^ r * b (r + 2) :=
                ihm m' (by omega) (fun j => b (j + 2)) (fun j => hbnn (j + 2)) (fun j => hbdec (j + 2))
              have hshift : (∑ x ∈ Finset.range m', (-1 : ℝ) ^ (x + 1 + 1) * b (x + 1 + 1)) =
                  ∑ x ∈ Finset.range m', (-1 : ℝ) ^ x * b (x + 2) := by
                apply Finset.sum_congr rfl
                intro x _
                have hpow : (-1 : ℝ) ^ (x + 1 + 1) = (-1 : ℝ) ^ x := by
                  rw [pow_succ, pow_succ]; ring
                rw [hpow]
              rw [hshift]; simp only [zero_add] at *; linarith
        have hpeel_applied := hpeel (k' + 2) (fun j => a (j + 4))
          (fun j => hnn (j + 4)) (fun j => hdec (j + 4) (by omega))
        have hconv : (∑ r ∈ Finset.range (k' + 2), (-1 : ℝ) ^ (r + 4) * a (r + 4)) =
            ∑ r ∈ Finset.range (k' + 2), (-1 : ℝ) ^ r * a (r + 4) := by
          apply Finset.sum_congr rfl
          intro r _
          have : (-1 : ℝ) ^ (r + 4) = (-1 : ℝ) ^ r := by rw [pow_succ, pow_succ]; ring
          rw [this]
        rw [hconv]
        exact hpeel_applied
  have hsplit : ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * a r =
      (∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * a r) +
      ∑ r ∈ Finset.range (K - 3), (-1 : ℝ) ^ (r + 4) * a (r + 4) := by
    have hKeq : K + 1 = 4 + (K - 3) := by omega
    rw [hKeq, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [add_comm 4 r]
  rw [hsplit]
  have h4 : ∑ r ∈ Finset.range 4, (-1 : ℝ) ^ r * a r = a 0 - a 1 + a 2 - a 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [h4]
  linarith [htail (K - 3)]

/-- `racahTerm l t n r` is nonnegative for `r ≤ min l t` and `min l t ≤ n`, and `0` for `r > min l t`. -/
lemma racahTerm_nonneg_and_zero (l t n : ℕ) (hn : min l t < n) :
    (∀ r, 0 ≤ racahTerm l t n r) ∧ (∀ r, min l t < r → racahTerm l t n r = 0) := by
  have h1 : ∀ r, 0 ≤ racahTerm l t n r ∧ (min l t < r → racahTerm l t n r = 0) := by
    intro r
    induction r with
    | zero =>
      exact ⟨by simp [racahTerm], by intro h; omega⟩
    | succ k ih =>
      rcases ih with ⟨ihnn, ihz⟩
      by_cases hk : min l t < k
      · have hk0 := ihz hk
        simp [racahTerm, hk0]
      · by_cases hkeq : k = min l t
        · -- Then either l = k or t = k, so (l - k)*(t - k) = 0!
          have hzero : ((l : ℝ) - k) * ((t : ℝ) - k) = 0 := by
            rcases min_choice l t with hmin | hmin
            · rw [hmin] at hkeq; rw [hkeq]; ring
            · rw [hmin] at hkeq; rw [hkeq]; ring
          have hterm0 : racahTerm l t n (k + 1) = 0 := by
            unfold racahTerm
            have hnum : (((l : ℝ) - k) * ((l : ℝ) + 1 + k) * ((t : ℝ) - k) * ((t : ℝ) + 1 + k)) = 0 := by
              calc _ = (((l : ℝ) - k) * ((t : ℝ) - k)) * (((l : ℝ) + 1 + k) * ((t : ℝ) + 1 + k)) := by ring
                _ = 0 := by rw [hzero, zero_mul]
            rw [hnum, zero_div, mul_zero]
          exact ⟨by rw [hterm0], fun _ => hterm0⟩
        · have hklt : k < min l t := by omega
          have hkl : k < l := lt_of_lt_of_le hklt (Nat.min_le_left l t)
          have hkt : k < t := lt_of_lt_of_le hklt (Nat.min_le_right l t)
          have hkn : k < n := lt_trans hklt hn
          have hfac : 0 ≤ (((l : ℝ) - k) * ((l : ℝ) + 1 + k) * ((t : ℝ) - k) * ((t : ℝ) + 1 + k)) /
              (((k + 1 : ℝ) ^ 2) * (((n : ℝ) - k) * ((n : ℝ) + 2 + k))) := by
            apply div_nonneg
            · have hl' : (0 : ℝ) ≤ (l : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ l by omega))
              have ht' : (0 : ℝ) ≤ (t : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ t by omega))
              positivity
            · have hn' : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ n by omega))
              positivity
          refine ⟨mul_nonneg ihnn hfac, fun h => by omega⟩
  exact ⟨fun r => (h1 r).1, fun r h => (h1 r).2 h⟩

/-- **Theorem 2 (`racahP_ge_lb3`)**:
Whenever `M ≥ 2`, `l ≤ 2M - 2`, `t ≤ 2M - 2`, and `(n + 1)² ≥ M⁴ + 16` (with `2M - 2 < n`),
we have `racahP l t n ≥ 1 - T₁ + T₂ - T₃`. -/
theorem racahP_ge_lb3 (M l t n : ℕ) (hM : 2 ≤ M)
    (hl : l ≤ 2 * M - 2) (ht : t ≤ 2 * M - 2)
    (hn_gt : 2 * M - 2 < n) (hn_sq : M ^ 4 + 16 ≤ (n + 1) ^ 2) :
    racahTerm l t n 0 - racahTerm l t n 1 + racahTerm l t n 2 - racahTerm l t n 3 ≤
      racahP l t n := by
  have hmin_lt : min l t < n := lt_of_le_of_lt (le_trans (Nat.min_le_left l t) hl) hn_gt
  rcases racahTerm_nonneg_and_zero l t n hmin_lt with ⟨hnn, hzero⟩
  -- Extend the sum up to max (min l t) 3 without changing its value
  let K := max (min l t) 3
  have hsum_eq : racahP l t n = ∑ r ∈ Finset.range (K + 1), (-1 : ℝ) ^ r * racahTerm l t n r := by
    unfold racahP
    have hle : min l t + 1 ≤ K + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    intro r hr hnot
    rw [Finset.mem_range] at hr hnot
    rw [hzero r (by omega), mul_zero]
  rw [hsum_eq]
  apply alternating_sum_ge_partial3 (racahTerm l t n) hnn _ K (by omega)
  -- Show racahTerm l t n (r + 1) ≤ racahTerm l t n r for all r ≥ 3
  intro r hr
  by_cases hrm : min l t ≤ r
  · -- Then r + 1 > min l t, so racahTerm (r + 1) = 0 ≤ racahTerm r
    rw [hzero (r + 1) (by omega)]
    exact hnn r
  · have hrl : r < l := lt_of_lt_of_le (by omega) (Nat.min_le_left l t)
    have hrt : r < t := lt_of_lt_of_le (by omega) (Nat.min_le_right l t)
    have hrn : r < n := lt_trans (by omega) hmin_lt
    -- Bound the ratio ≤ 1:
    -- (l - r)(l + 1 + r) ≤ (2M - 2 - 3)(2M - 2 + 4) = (2M - 5)(2M + 2) ≤ 4 M²
    -- Wait: for ANY r ≥ 3 and l ≤ 2M - 2, (l - r)(l + 1 + r) = l(l+1) - r(r+1) ≤ (2M-2)(2M-1) - 12 ≤ 4M²!
    -- And (r + 1)² ≥ 16, and (n - r)(n + 2 + r) = (n+1)² - (r+1)² ≥ (n+1)² - (2M-2)²?
    -- Wait: r < l ≤ 2M - 2, so r + 1 ≤ 2M - 2!
    -- Check: (r+1)² * ((n+1)² - (r+1)²) ≥ 16 * ((n+1)² - 16) when 4 ≤ r+1 ≤ 2M-2 ≤ sqrt((n+1)² - 16)!!
    -- Since f(u) = u * ((n+1)² - u) is concave on [16, (2M-2)²], its min is at an endpoint:
    --   at u = 16: 16 * ((n+1)² - 16) ≥ 16 M⁴!
    --   at u = (2M-2)² ≤ 4M²: 4M² * ((n+1)² - 4M²) ≥ 4M² * (M⁴ + 16 - 4M²) ≥ 16 M⁴ (for M ≥ 3; and for M=2, l ≤ 2 < 3 so vacuous!)
    have hM3 : 3 ≤ M := by omega
    have hnum_l : ((l : ℝ) - r) * ((l : ℝ) + 1 + r) ≤ 4 * (M : ℝ) ^ 2 := by
      have hlR : (l : ℝ) ≤ 2 * (M : ℝ) - 2 := by
        have : l + 2 ≤ 2 * M := by omega
        have : (l : ℝ) + 2 ≤ 2 * (M : ℝ) := by exact_mod_cast this
        linarith
      have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hnum_t : ((t : ℝ) - r) * ((t : ℝ) + 1 + r) ≤ 4 * (M : ℝ) ^ 2 := by
      have htR : (t : ℝ) ≤ 2 * (M : ℝ) - 2 := by
        have : t + 2 ≤ 2 * M := by omega
        have : (t : ℝ) + 2 ≤ 2 * (M : ℝ) := by exact_mod_cast this
        linarith
      have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hden_ge : 16 * (M : ℝ) ^ 4 ≤ ((r + 1 : ℝ) ^ 2) * (((n : ℝ) - r) * ((n : ℝ) + 2 + r)) := by
      have hnsqR : (M : ℝ) ^ 4 + 16 ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hn_sq
      have hr1_lo : (16 : ℝ) ≤ (r + 1 : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (show 4 ≤ r + 1 by omega)
        nlinarith
      have hr1_hi : (r + 1 : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
        have : (r : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (show r + 1 ≤ 2 * M by omega)
        have : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      have hM3R : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      have hM2_ge : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have hident : ((n : ℝ) - r) * ((n : ℝ) + 2 + r) = ((n : ℝ) + 1) ^ 2 - (r + 1 : ℝ) ^ 2 := by ring
      rw [hident]
      -- Concave quadratic u * (A - u) ≥ min(16*(A-16), 4M²*(A-4M²)) ≥ 16 M⁴
      have hA_ge : (M : ℝ) ^ 4 + 16 ≤ ((n : ℝ) + 1) ^ 2 := hnsqR
      have h1 : 0 ≤ ((r + 1 : ℝ) ^ 2 - 16) * (4 * (M : ℝ) ^ 2 - (r + 1 : ℝ) ^ 2) := by
        apply mul_nonneg <;> linarith
      have h2 : 16 * (M : ℝ) ^ 4 ≤ 16 * (((n : ℝ) + 1) ^ 2 - 16) := by linarith
      have h3 : 16 * (M : ℝ) ^ 4 ≤ 4 * (M : ℝ) ^ 2 * (((n : ℝ) + 1) ^ 2 - 4 * (M : ℝ) ^ 2) := by
        have hM4 : 4 * (M : ℝ) ^ 2 + 4 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 + 16 := by nlinarith
        nlinarith
      -- u*(A - u) = 16*(A - 16) + (u - 16)*(A - 16 - u) ≥ ...
      -- Since u ≤ 4M² and A ≥ M⁴ + 16 ≥ 4M² + 16 (for M ≥ 3: M⁴ ≥ 9M² ≥ 4M²!), A - 16 - u ≥ M⁴ - 4M² ≥ 0!
      have hM4_ge : 4 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by nlinarith
      have hstep : 0 ≤ ((r + 1 : ℝ) ^ 2 - 16) * (((n : ℝ) + 1) ^ 2 - 16 - (r + 1 : ℝ) ^ 2) := by
        apply mul_nonneg <;> linarith
      nlinarith
    have hden_pos : 0 < ((r + 1 : ℝ) ^ 2) * (((n : ℝ) - r) * ((n : ℝ) + 2 + r)) := by
      have : (0 : ℝ) < 16 * (M : ℝ) ^ 4 := by positivity
      linarith
    have hnum_le : ((l : ℝ) - r) * ((l : ℝ) + 1 + r) * (((t : ℝ) - r) * ((t : ℝ) + 1 + r)) ≤
        16 * (M : ℝ) ^ 4 := by
      have hl_nn : 0 ≤ ((l : ℝ) - r) * ((l : ℝ) + 1 + r) := by
        have : (0 : ℝ) ≤ (l : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast (show r ≤ l by omega))
        positivity
      have ht_nn : 0 ≤ ((t : ℝ) - r) * ((t : ℝ) + 1 + r) := by
        have : (0 : ℝ) ≤ (t : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast (show r ≤ t by omega))
        positivity
      nlinarith
    have hratio : (((l : ℝ) - r) * ((l : ℝ) + 1 + r) * ((t : ℝ) - r) * ((t : ℝ) + 1 + r)) /
        (((r + 1 : ℝ) ^ 2) * (((n : ℝ) - r) * ((n : ℝ) + 2 + r))) ≤ 1 := by
      rw [div_le_one hden_pos]
      have : ((l : ℝ) - r) * ((l : ℝ) + 1 + r) * ((t : ℝ) - r) * ((t : ℝ) + 1 + r) =
          ((l : ℝ) - r) * ((l : ℝ) + 1 + r) * (((t : ℝ) - r) * ((t : ℝ) + 1 + r)) := by ring
      linarith
    change racahTerm l t n r * _ ≤ racahTerm l t n r
    exact mul_le_of_le_one_right (hnn r) hratio

end
end A41PICodes
