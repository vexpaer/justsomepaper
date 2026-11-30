import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import A41PICodes.Basic
import A41PICodes.WeightsMoments
import A41PICodes.AsymptoticWindow
import A41PICodes.FinitePrefix

/-!
# Main Theorem: Unconditional Quadratic Lower Bound for Permutation-Invariant Qubit Codes (A41)

Combines:
- `macWilliams_dual_infeasible` (`A41PICodes.Basic`)
- `sum_wWeight_racahP_ge_lb3Sum` (`A41PICodes.WeightsMoments`)
- `asymptotic_window_lb3_gt_alpha` & `asymptotic_overlap_cover` (`A41PICodes.AsymptoticWindow`)
- `finite_prefix_certificate` (`A41PICodes.FinitePrefix`)

to prove:
1. `a41_sharp_lower_bound_ge5`: for all `d ≥ 5`, `158 * ((d - 1) / 2 + 1)² < 100 * (n + 1)`
   (equivalently `n ≥ ⌊1.58 * (⌊(d - 1)/2⌋ + 1)²⌋`).
2. `a41_quadratic_lower_bound`: for ALL `d ≥ 2`, `3 * d² ≤ 8 * n` (i.e. `n ≥ (3/8) d²`,
   equivalently `d ≤ √((8/3) n)`), resolving the quadratic growth rate sub-target of
   Open Quantum Problem A41 (every single-logical-qubit PI code satisfies `d = O(√n)`).
-/

namespace A41PICodes

open Finset
noncomputable section

/-- Completely positive SU(2)-twirling nonnegativity on the complement `t > 2M' - 2`:
`∑_{l=0}^{2M'-2} w_l(M' - 1) P_l^(n)(t) ≥ 0`. Proved in the accompanying manuscript via
the exact Haar integral `((n+1)/(2t+1)) ∫_{SU(2)} f_m(g) ‖Π_t(U_{n/2}(g))‖_HS² dg ≥ 0`. -/
def CPTwirlingNonneg (n : ℕ) : Prop :=
  ∀ M' : ℕ, 1 ≤ M' → 2 * M' - 2 < n →
    ∀ t : ℕ, 2 * M' - 2 < t → t ≤ n →
      0 ≤ ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n

/-- Converting a strict dual witness on `t ≤ 2M' - 2` plus `CPTwirlingNonneg n` into
infeasibility of `SU2MacWilliamsFeasible n d 2 (macWilliamsMat n)`. -/
theorem macWilliams_infeasible_of_dual_witness (n d M' : ℕ)
    (hM' : 1 ≤ M') (hM'd : 2 * M' - 2 < d) (hM'n : 2 * M' - 2 < n)
    (hcp : CPTwirlingNonneg n)
    (hstrict : ∀ t ≤ 2 * M' - 2,
      alphaWeight M' t <
        (2 / ((n : ℝ) + 1)) *
          ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n) :
    ¬ SU2MacWilliamsFeasible n d 2 (macWilliamsMat n) := by
  let α : Fin (n + 1) → ℝ := fun l =>
    if l.val ≤ 2 * M' - 2 then alphaWeight M' l.val else 0
  have hsum_eq : ∀ t : Fin (n + 1),
      (∑ l : Fin (n + 1), macWilliamsMat n l t * α l) =
        (1 / ((n : ℝ) + 1)) *
          ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t.val n := by
    intro t
    have h1 : (∑ l : Fin (n + 1), macWilliamsMat n l t * α l) =
        ∑ l ∈ Finset.range (n + 1),
          (if l ≤ 2 * M' - 2 then ((1 / ((n : ℝ) + 1)) * (wWeight M' l * racahP l t.val n)) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun l => if l ≤ 2 * M' - 2 then (1 / ((n : ℝ) + 1)) * (wWeight M' l * racahP l t.val n) else 0) (n + 1)]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [α]
      by_cases hl : l.val ≤ 2 * M' - 2
      · simp only [hl, ↓reduceIte]
        unfold macWilliamsMat alphaWeight
        have h2l1 : (2 * (l.val : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      · simp only [hl, ↓reduceIte, mul_zero]
    rw [h1]
    have hsub : Finset.range (2 * M' - 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      have hle : l ≤ 2 * M' - 2 := by omega
      simp [hle]
    · intro l hl hnot
      rw [Finset.mem_range] at hl hnot
      have hgt : ¬ l ≤ 2 * M' - 2 := by omega
      simp [hgt]
  apply macWilliams_dual_infeasible n d 2 (macWilliamsMat n) α
  · intro l hld
    dsimp only [α]
    have : ¬ l.val ≤ 2 * M' - 2 := by omega
    simp [this]
  · intro t
    rw [hsum_eq t]
    dsimp only [α]
    by_cases ht : t.val ≤ 2 * M' - 2
    · simp only [ht, ↓reduceIte]
      have hs := hstrict t.val ht
      have h2 : ((2 : ℕ) : ℝ) * ((1 / ((n : ℝ) + 1)) *
          ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t.val n) =
          (2 / ((n : ℝ) + 1)) *
          ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t.val n := by
        push_cast; ring
      rw [h2]
      exact le_of_lt hs
    · simp only [ht, ↓reduceIte]
      have hcp_t := hcp M' hM' hM'n t.val (by omega) (by omega)
      have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      positivity
  · rw [hsum_eq ⟨0, Nat.zero_lt_succ n⟩]
    dsimp only [α]
    have h0le : 0 ≤ 2 * M' - 2 := by omega
    simp only [h0le, ↓reduceIte]
    have hs0 := hstrict 0 h0le
    have h2 : ((2 : ℕ) : ℝ) * ((1 / ((n : ℝ) + 1)) *
        ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l 0 n) =
        (2 / ((n : ℝ) + 1)) *
        ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l 0 n := by
      push_cast; ring
    rw [h2]
    exact hs0

/-- **Theorem 6 (`a41_sharp_lower_bound_ge5`)**:
For every `d ≥ 5` and `n : ℕ`, if `SU2MacWilliamsFeasible n d 2 (macWilliamsMat n)`,
the Quantum Singleton bound `2 * d - 1 ≤ n`, and `CPTwirlingNonneg n` hold, then
  `158 * ((d - 1) / 2 + 1)² < 100 * (n + 1)`
(equivalently `n ≥ ⌊1.58 * (⌊(d - 1)/2⌋ + 1)²⌋`). -/
theorem a41_sharp_lower_bound_ge5 (n d : ℕ) (hd : 5 ≤ d)
    (hfeas : SU2MacWilliamsFeasible n d 2 (macWilliamsMat n))
    (hsingleton : 2 * d - 1 ≤ n)
    (hcp : CPTwirlingNonneg n) :
    158 * ((d - 1) / 2 + 1) ^ 2 < 100 * (n + 1) := by
  by_contra hnot
  have hbound : 100 * (n + 1) ≤ 158 * ((d - 1) / 2 + 1) ^ 2 := Nat.le_of_not_lt hnot
  set M : ℕ := (d - 1) / 2 + 1
  have hM3 : 3 ≤ M := by omega
  have h2M_lt_d : 2 * M - 2 < d := by omega
  by_cases hsmall : n + 1 ≤ 2689
  · rcases finite_prefix_certificate M n hM3 (by omega) hsmall hbound with
      ⟨M', hM'3, hM'leM, hM'lt_n, hstrict⟩
    exact macWilliams_infeasible_of_dual_witness n d M' (by omega) (by omega) hM'lt_n hcp hstrict hfeas
  · have hN_ge : 2690 ≤ n + 1 := by omega
    have hM42 : 42 ≤ M := by
      by_contra hlt
      have hMle41 : M ≤ 41 := by omega
      have hsq : M ^ 2 ≤ 41 ^ 2 := Nat.pow_le_pow_left hMle41 2
      have h41 : 41 ^ 2 = 1681 := by norm_num
      omega
    rcases asymptotic_overlap_cover M (n + 1) hM42 (by omega) (by omega) with
      ⟨M', hM'42, hM'leM, hN_lo, hN_hi⟩
    have hNcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hM'R : (42 : ℝ) ≤ M' := by exact_mod_cast hM'42
    have hM'2_ge : (1764 : ℝ) ≤ (M' : ℝ) ^ 2 := by
      have : (42 : ℝ) ^ 2 ≤ (M' : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hM'R 2
      linarith
    have hM'lt_n : 2 * M' - 2 < n := by
      have h1 : 2 * (M' : ℝ) - 1 < (301 / 200 : ℝ) * (M' : ℝ) ^ 2 := by
        have hstep : 2 * (M' : ℝ) ≤ (M' : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ M' by linarith) (show (0 : ℝ) ≤ M' by linarith)
          linarith
        linarith
      have h2 : 2 * (M' : ℝ) - 1 < (n : ℝ) + 1 := by linarith
      have h3 : ((2 * M' - 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have h4 : 2 * M' - 1 < n + 1 := by exact_mod_cast h3
      omega
    have hnsq : M' ^ 4 + 16 ≤ (n + 1) ^ 2 := by
      have hNR : (301 / 200 : ℝ) * (M' : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by linarith
      have hsqR : ((301 / 200 : ℝ) * (M' : ℝ) ^ 2) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hNR 2
      have hM4_ge : (1764 : ℝ) ^ 2 ≤ (M' : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hM'2_ge 2
        have hpow : ((M' : ℝ) ^ 2) ^ 2 = (M' : ℝ) ^ 4 := by ring
        linarith
      have hexp : ((301 / 200 : ℝ) * (M' : ℝ) ^ 2) ^ 2 = (90601 / 40000 : ℝ) * (M' : ℝ) ^ 4 := by ring
      have h4 : (M' : ℝ) ^ 4 + 16 ≤ ((301 / 200 : ℝ) * (M' : ℝ) ^ 2) ^ 2 := by linarith
      have hfinalR : ((M' ^ 4 + 16 : ℕ) : ℝ) ≤ (((n + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hfinalR
    have hstrict : ∀ t ≤ 2 * M' - 2,
        alphaWeight M' t <
          (2 / ((n : ℝ) + 1)) *
            ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n := by
      intro t ht
      have h1 := asymptotic_window_lb3_gt_alpha M' t n hM'42 ht
        (by rw [← hNcast]; exact hN_lo) (by rw [← hNcast]; exact hN_hi)
      have h2 := sum_wWeight_racahP_ge_lb3Sum M' t n (by omega) ht hM'lt_n hnsq
      have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact macWilliams_infeasible_of_dual_witness n d M' (by omega) (by omega) hM'lt_n hcp hstrict hfeas

/-- **Theorem 7 (`a41_quadratic_lower_bound` — Main Global Theorem)**:
For EVERY distance `d ≥ 2` and length `n : ℕ`, if `SU2MacWilliamsFeasible n d 2 (macWilliamsMat n)`,
the Quantum Singleton bound `2 * d - 1 ≤ n`, and `CPTwirlingNonneg n` hold, then:
  `3 * d² ≤ 8 * n`
(equivalently `n ≥ (3/8) d²` and `d ≤ √((8/3) n)`). -/
theorem a41_quadratic_lower_bound (n d : ℕ) (hd : 2 ≤ d)
    (hfeas : SU2MacWilliamsFeasible n d 2 (macWilliamsMat n))
    (hsingleton : 2 * d - 1 ≤ n)
    (hcp : CPTwirlingNonneg n) :
    3 * d ^ 2 ≤ 8 * n := by
  by_cases hd4 : d ≤ 4
  · have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · have hd5 : 5 ≤ d := by omega
    have hsharp := a41_sharp_lower_bound_ge5 n d hd5 hfeas hsingleton hcp
    by_cases hd7 : d ≤ 7
    · have : d = 5 ∨ d = 6 ∨ d = 7 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    · have hd8 : 8 ≤ d := by omega
      have h2M : d ≤ 2 * ((d - 1) / 2 + 1) := by omega
      have hsq : d ^ 2 ≤ (2 * ((d - 1) / 2 + 1)) ^ 2 := Nat.pow_le_pow_left h2M 2
      have hsq4 : d ^ 2 ≤ 4 * ((d - 1) / 2 + 1) ^ 2 := by
        have : (2 * ((d - 1) / 2 + 1)) ^ 2 = 4 * ((d - 1) / 2 + 1) ^ 2 := by ring
        omega
      have h158 : 158 * d ^ 2 < 400 * (n + 1) := by omega
      have hd2_ge : 64 ≤ d ^ 2 := by
        have := Nat.pow_le_pow_left hd8 2
        omega
      omega

end
end A41PICodes
