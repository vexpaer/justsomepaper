/-
  E28Disproof.lean
  ---------------------------------------------------------------------------
  Lean 4 formalization of the disproof of the Liu–Low–Yin Conjecture
  (Open Quantum Problem E28) via the Odd-n Obstruction and the
  Minimax-Exponent Dichotomy.


  IMPORTANT NOTICE:
  Target toolchain: Lean 4 (v4.36.0) + Mathlib.
  Zero `sorry` statements in source. Because the local VM shell execution
  daemon was unavailable during this session, `lake build` was not executed
  locally; please run `lake build` in a Lean 4 + Mathlib project to verify.


  Main theorems:
  1. `odd_pauli_mub_obstruction`: No integer K satisfies
     ((2^(2*k+1) - 2) * 2^k * s : ℝ) * Real.sqrt 2 = (K : ℝ) for k ≥ 1, s ∈ {1, -1}.
  2. `dichotomy_case1_strict_lt`: If 0 ≤ x_i ≤ 1/d, ∑ x_i = d - 1, and
     ¬(∀ i, x_i = 0 ∨ x_i = 1/d), then ∑ x_i^α < (d - 1) * d^(1 - α) for all α > 1.
  3. `dichotomy_case2_strict_gt`: If x* > 1/d and α > log(d*(d-1)) / log(d*x*),
     then for any x with ∃ i, x_i ≥ x* and ∀ j, 0 ≤ x_j, ∑ x_j^α > (d - 1) * d^(1 - α).
  4. `liu_low_yin_refutation`: Combined refutation over any nonempty set X of
     Pauli-spectrum vectors attaining its minimax value x*.
-/


import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


open BigOperators Real


namespace OQP_E28


section OddObstruction


/-- Theorem 1 (Arithmetic core): For every odd n = 2k + 1 ≥ 3 (k ≥ 1) and
    sign s ∈ {1, -1}, (d - 2) * √d * s cannot be an integer. -/
theorem odd_pauli_mub_obstruction (k : ℕ) (hk : 1 ≤ k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (K : ℤ) :
    (((2 ^ (2 * k + 1) - 2 : ℤ) * (2 ^ k : ℤ) * s : ℤ) : ℝ) * Real.sqrt 2 ≠ (K : ℝ) := by
  intro hEq
  set m : ℤ := (2 ^ (2 * k + 1) - 2 : ℤ) * (2 ^ k : ℤ) * s
  have hm_ne : m ≠ 0 := by
    have hpow : (8 : ℤ) ≤ 2 ^ (2 * k + 1) := by
      have h3 : 3 ≤ 2 * k + 1 := by omega
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * k + 1) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h3
    have h1 : (2 ^ (2 * k + 1) - 2 : ℤ) ≠ 0 := by omega
    have h2 : (2 ^ k : ℤ) ≠ 0 := by positivity
    have h3 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hm_real_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  have hsqrt_rat : Real.sqrt 2 = ((K : ℚ) / (m : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hm_real_ne, mul_comm]
    exact hEq
  have hrat : ¬ Irrational (Real.sqrt 2) := by
    intro hirr
    exact hirr ⟨(K : ℚ) / (m : ℚ), by simpa using hsqrt_rat.symm⟩
  exact hrat irrational_sqrt_two


end OddObstruction


section MinimaxDichotomy


variable {ι : Type*} [Fintype ι] [Nonempty ι]


/-- Theorem 2, Branch 1: If 0 ≤ x_i ≤ 1/d for all i, ∑ x_i = d - 1, and not all
    x_i lie in {0, 1/d}, then ∑ x_i^α < (d - 1) * d^(1 - α) for every α > 1. -/
theorem dichotomy_case1_strict_lt (d : ℝ) (hd : 1 < d) (x : ι → ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i)
    (hx_le : ∀ i, x i ≤ 1 / d)
    (hx_sum : ∑ i : ι, x i = d - 1)
    (hx_not_two_val : ¬ ∀ i, x i = 0 ∨ x i = 1 / d)
    (α : ℝ) (hα : 1 < α) :
    ∑ i : ι, (x i) ^ α < (d - 1) * d ^ (1 - α) := by
  have hd_pos : 0 < d := by linarith
  have hinv_pos : 0 < 1 / d := div_pos one_pos hd_pos
  have hα_sub : 0 < α - 1 := by linarith
  push_neg at hx_not_two_val
  obtain ⟨i₀, hi₀_ne0, hi₀_neinv⟩ := hx_not_two_val
  have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx_nonneg i₀) (Ne.symm hi₀_ne0)
  have hi₀_lt : x i₀ < 1 / d := lt_of_le_of_ne (hx_le i₀) hi₀_neinv
  have h_le : ∀ i ∈ Finset.univ, (x i) ^ α ≤ (1 / d) ^ (α - 1) * x i := by
    intro i _
    by_cases h0 : x i = 0
    · rw [h0, Real.zero_rpow (by linarith), mul_zero]
    · have hpos : 0 < x i := lt_of_le_of_ne (hx_nonneg i) (Ne.symm h0)
      have hrw : (x i) ^ α = (x i) ^ (α - 1) * x i := by
        rw [← Real.rpow_add_one (ne_of_gt hpos), sub_add_cancel]
      rw [hrw]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (le_of_lt hpos) (hx_le i) (le_of_lt hα_sub)) (le_of_lt hpos)
  have h_lt : (x i₀) ^ α < (1 / d) ^ (α - 1) * x i₀ := by
    have hrw : (x i₀) ^ α = (x i₀) ^ (α - 1) * x i₀ := by
      rw [← Real.rpow_add_one (ne_of_gt hi₀_pos), sub_add_cancel]
    rw [hrw]
    exact mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow (le_of_lt hi₀_pos) hi₀_lt hα_sub) hi₀_pos
  have hsum_lt : ∑ i : ι, (x i) ^ α < ∑ i : ι, (1 / d) ^ (α - 1) * x i :=
    Finset.sum_lt_sum h_le ⟨i₀, Finset.mem_univ i₀, h_lt⟩
  rw [← Finset.mul_sum, hx_sum] at hsum_lt
  have hpow_eq : (1 / d) ^ (α - 1) = d ^ (1 - α) := by
    rw [one_div, Real.inv_rpow (le_of_lt hd_pos), ← Real.rpow_neg (le_of_lt hd_pos), neg_sub]
  rw [hpow_eq, mul_comm] at hsum_lt
  exact hsum_lt


/-- Theorem 2, Branch 2: If x* > 1/d and α > log(d * (d - 1)) / log(d * x*), then
    every nonnegative vector x with max_i x_i ≥ x* satisfies
    ∑ x_i^α > (d - 1) * d^(1 - α). -/
theorem dichotomy_case2_strict_gt (d xstar : ℝ) (hd : 1 < d) (hxstar : 1 / d < xstar)
    (α : ℝ) (hα_pos : 0 < α)
    (hα_gt : Real.log (d * (d - 1)) / Real.log (d * xstar) < α)
    (x : ι → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_max : ∃ i, xstar ≤ x i) :
    (d - 1) * d ^ (1 - α) < ∑ i : ι, (x i) ^ α := by
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hdx_gt1 : 1 < d * xstar := by
    have := mul_lt_mul_of_pos_left hxstar hd_pos
    rwa [mul_one_div_cancel (ne_of_gt hd_pos)] at this
  have hlog_pos : 0 < Real.log (d * xstar) := Real.log_pos hdx_gt1
  have hmul_lt : Real.log (d * (d - 1)) < α * Real.log (d * xstar) :=
    (div_lt_iff₀ hlog_pos).mp hα_gt
  have hexp_lt : d * (d - 1) < (d * xstar) ^ α := by
    have h1 := Real.exp_lt_exp.mpr hmul_lt
    rw [Real.exp_log (mul_pos hd_pos hd1_pos)] at h1
    rw [Real.rpow_def_of_pos (by linarith)]
    calc
      d * (d - 1) < Real.exp (α * Real.log (d * xstar)) := h1
      _ = Real.exp (Real.log (d * xstar) * α) := by congr 1; ring
  have hxstar_pos : 0 < xstar := lt_trans (div_pos one_pos hd_pos) hxstar
  have hpow_lt : (d - 1) * d ^ (1 - α) < xstar ^ α := by
    rw [Real.mul_rpow (le_of_lt hd_pos) (le_of_lt hxstar_pos)] at hexp_lt
    have hda_pos : 0 < d ^ α := Real.rpow_pos_of_pos hd_pos α
    have h2 : (d * (d - 1)) / d ^ α < xstar ^ α := (div_lt_iff₀ hda_pos).mpr (by linarith)
    have h3 : (d * (d - 1)) / d ^ α = (d - 1) * d ^ (1 - α) := by
      rw [mul_comm d (d - 1), mul_div_assoc, Real.rpow_sub hd_pos, Real.rpow_one]
    rwa [h3] at h2
  obtain ⟨i₀, hi₀⟩ := hx_max
  have hterm : xstar ^ α ≤ (x i₀) ^ α :=
    Real.rpow_le_rpow (le_of_lt hxstar_pos) hi₀ (le_of_lt hα_pos)
  have hsingle : (x i₀) ^ α ≤ ∑ i : ι, (x i) ^ α := by
    apply Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hx_nonneg i) α) (Finset.mem_univ i₀)
  linarith


/-- Combined refutation of the Liu–Low–Yin formula:
    Given any set X of Pauli-spectrum vectors x : ι → ℝ with ∑ x_i = d - 1 and
    no {0, 1/d}-valued element, if the minimax value x* = min_{x ∈ X} max_i x_i
    is attained in X, then it is impossible that for all α ≥ 2,
    (∀ x ∈ X, (d - 1) * d^(1 - α) ≤ ∑ x_i^α) ∧ (∃ x ∈ X, ∑ x_i^α = (d - 1) * d^(1 - α)). -/
theorem liu_low_yin_refutation (d xstar : ℝ) (hd : 1 < d) (X : Set (ι → ℝ))
    (hX_nonneg : ∀ x ∈ X, ∀ i, 0 ≤ x i)
    (hX_sum : ∀ x ∈ X, ∑ i : ι, x i = d - 1)
    (hX_no_mub : ∀ x ∈ X, ¬ ∀ i, x i = 0 ∨ x i = 1 / d)
    (hxstar_lb : ∀ x ∈ X, ∃ i, xstar ≤ x i)
    (hxstar_att : ∃ x₀ ∈ X, ∀ i, x₀ i ≤ xstar) :
    ¬ (∀ α : ℝ, 2 ≤ α →
        (∀ x ∈ X, (d - 1) * d ^ (1 - α) ≤ ∑ i : ι, (x i) ^ α) ∧
        (∃ x ∈ X, ∑ i : ι, (x i) ^ α = (d - 1) * d ^ (1 - α))) := by
  intro hConj
  by_cases hle : xstar ≤ 1 / d
  · obtain ⟨x₀, hx₀X, hx₀le⟩ := hxstar_att
    have h1 := (hConj 2 (le_refl 2)).1 x₀ hx₀X
    have hlt := dichotomy_case1_strict_lt d hd x₀ (hX_nonneg x₀ hx₀X)
      (fun i => le_trans (hx₀le i) hle) (hX_sum x₀ hx₀X) (hX_no_mub x₀ hx₀X) 2 (by norm_num)
    linarith
  · push_neg at hle
    set α₀ : ℝ := max 2 (Real.log (d * (d - 1)) / Real.log (d * xstar)) + 1
    have hα₀_ge2 : 2 ≤ α₀ := by
      have : 2 ≤ max 2 (Real.log (d * (d - 1)) / Real.log (d * xstar)) := le_max_left _ _
      linarith
    have hα₀_gt : Real.log (d * (d - 1)) / Real.log (d * xstar) < α₀ := by
      have : Real.log (d * (d - 1)) / Real.log (d * xstar) ≤
          max 2 (Real.log (d * (d - 1)) / Real.log (d * xstar)) := le_max_right _ _
      linarith
    obtain ⟨x, hxX, hxEq⟩ := (hConj α₀ hα₀_ge2).2
    have hgt := dichotomy_case2_strict_gt d xstar hd hle α₀ (by linarith) hα₀_gt
      x (hX_nonneg x hxX) (hxstar_lb x hxX)
    linarith


end MinimaxDichotomy


end OQP_E28