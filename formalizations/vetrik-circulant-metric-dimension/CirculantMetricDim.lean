/-
Copyright (c) 2026. All rights reserved.
Complete pure Lean 4.36.0 proof (zero Mathlib, zero `sorry`, zero `native_decide`)
of Conjecture 1 of T. Vetrík, M. Imran, M. Knor, and R. Škrekovski (2023),
*Journal of King Saud University – Science* 35(7), 102834:
for every k ≥ 6 and n ≥ 2k + 1, β(C_n(1, 2, ..., k)) ≥ ⌈2k / 3⌉ + 2.
-/

import CirculantMetricDim.Basic
import CirculantMetricDim.JumpBound
import CirculantMetricDim.ParityCases
import CirculantMetricDim.Case2kPlus4

namespace CirculantMetricDim

private theorem arith_5w_ge_4k4 {k w : Nat} (hk : 6 ≤ k) (h : 4 * k + 4 ≤ 5 * w) :
    2 * k ≤ 3 * (w - 2) := by
  by_cases hk6 : k = 6
  · omega
  · omega

/-- Main Theorem (Conjecture 1 of Vetrík–Imran–Knor–Škrekovski 2023):
    For every `k ≥ 6`, every `n ≥ 2k + 1`, and every resolving set `W` of the circulant
    graph `C_n(1, 2, ..., k)`, we have `2k ≤ 3(|W| - 2)`. -/
theorem vetrik_conjecture_1 (k n : Nat) (hk : 6 ≤ k) (hn : 2 * k + 1 ≤ n)
    (W : List (Fin n)) (hW : IsResolvingSet n k W) :
    2 * k ≤ 3 * (W.length - 2) := by
  by_cases h1 : n = 2 * k + 1
  · have hb := bound_2k_plus_1 (by omega) h1 hW; omega
  · by_cases h2 : n = 2 * k + 2
    · have hb := bound_2k_plus_2 (by omega) h2 hW; omega
    · by_cases h3 : n = 2 * k + 3
      · exact arith_5w_ge_4k4 hk (bound_2k_plus_3 (by omega) h3 hW)
      · by_cases h4 : n = 2 * k + 4
        · exact bound_2k_plus_4 hk h4 hW
        · by_cases h5 : n = 2 * k + 5
          · have hb := parity_2k_plus_5 hk h5 hW; omega
          · by_cases h6 : n ≤ 4 * k + 1
            · -- 2k + 6 ≤ n ≤ 4k + 1: q = 1, so 3|W| ≥ n ≥ 2k + 6
              have hq : jumpHalfCount n k = 1 := by
                unfold jumpHalfCount
                have hge := Nat.div_pos (by omega : k ≤ n / 2 - 1) (by omega : 0 < k)
                have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : n / 2 - 1 < 2 * k)
                omega
              have hub := universal_arc_bound (by omega) (by omega) hW
              rw [hq] at hub; omega
            · by_cases h7 : n = 4 * k + 2
              · have hb := bound_4k_plus_2 (by omega) h7 hW; omega
              · by_cases h8 : n = 4 * k + 3
                · exact arith_5w_ge_4k4 hk (parity_4k_plus_3 hk h8 hW)
                · by_cases h9 : n ≤ 6 * k + 1
                  · -- 4k + 4 ≤ n ≤ 6k + 1: q = 2, so 5|W| ≥ n ≥ 4k + 4
                    have hq : jumpHalfCount n k = 2 := by
                      unfold jumpHalfCount
                      have hge : 2 ≤ (n / 2 - 1) / k := by
                        have h := Nat.div_le_div_right (c := k) (by omega : 2 * k ≤ n / 2 - 1)
                        rw [Nat.mul_div_cancel _ (by omega)] at h; exact h
                      have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : n / 2 - 1 < 3 * k)
                      omega
                    have hub := universal_arc_bound (by omega) (by omega) hW
                    rw [hq] at hub
                    exact arith_5w_ge_4k4 hk (by omega)
                  · -- n ≥ 6k + 2: q ≥ 3 and n ≥ 2qk + 2, so (2q + 1)|W| ≥ 2qk + 2
                    have hq3 : 3 ≤ jumpHalfCount n k := by
                      unfold jumpHalfCount
                      have h := Nat.div_le_div_right (c := k) (by omega : 3 * k ≤ n / 2 - 1)
                      rw [Nat.mul_div_cancel _ (by omega)] at h; exact h
                    have hub := universal_arc_bound (by omega) (by omega) hW
                    let q := jumpHalfCount n k
                    have hub' : n ≤ (2 * q + 1) * W.length := hub
                    have hqk_le : q * k ≤ n / 2 - 1 := by
                      show ((n / 2 - 1) / k) * k ≤ n / 2 - 1
                      rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
                    have hn_ge : 2 * (q * k) + 2 ≤ n := by omega
                    by_cases hdone : 2 * k ≤ 3 * (W.length - 2)
                    · exact hdone
                    · exfalso
                      have h3w : 3 * W.length ≤ 2 * k + 5 := by omega
                      have hmul1 : 3 * ((2 * q + 1) * W.length) = (2 * q + 1) * (3 * W.length) := by
                        rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 * q + 1), Nat.mul_assoc]
                      have hmul2 : (2 * q + 1) * (3 * W.length) ≤ (2 * q + 1) * (2 * k + 5) :=
                        Nat.mul_le_mul_left (2 * q + 1) h3w
                      have hmul3 : 3 * (2 * (q * k) + 2) ≤ 3 * ((2 * q + 1) * W.length) := by
                        have : 2 * (q * k) + 2 ≤ (2 * q + 1) * W.length := Nat.le_trans hn_ge hub'
                        exact Nat.mul_le_mul_left 3 this
                      have hexp1 : (2 * q + 1) * (2 * k + 5) = 4 * (q * k) + 10 * q + 2 * k + 5 := by
                        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
                        have h1 : 2 * q * (2 * k) = 4 * (q * k) := by
                          calc 2 * q * (2 * k) = 2 * (q * (2 * k)) := Nat.mul_assoc ..
                            _ = 2 * (2 * (q * k)) := by rw [Nat.mul_left_comm q 2 k]
                            _ = 4 * (q * k) := by rw [← Nat.mul_assoc]
                        have h2 : 2 * q * 5 = 10 * q := by
                          rw [Nat.mul_comm (2 * q) 5, ← Nat.mul_assoc]
                        omega
                      have h2qk : 2 * (q * k) + 1 ≤ 2 * k + 10 * q := by omega
                      have hq_sub : (q - 1) * 6 ≤ (q - 1) * k := Nat.mul_le_mul_left (q - 1) hk
                      have hqk_sub : (q - 1) * k + k = q * k := by
                        have : (q - 1) + 1 = q := by omega
                        calc (q - 1) * k + k = (q - 1) * k + 1 * k := by rw [Nat.one_mul]
                          _ = ((q - 1) + 1) * k := (Nat.add_mul ..).symm
                          _ = q * k := by rw [this]
                      have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 := by omega
                      rcases hq_cases with hq3' | hq4' | hq5'
                      · rw [hq3'] at hub' hn_ge
                        have : 6 * k + 2 ≤ 7 * W.length := by omega
                        have hk_cases : k = 6 ∨ k = 7 ∨ 8 ≤ k := by omega
                        rcases hk_cases with rfl | rfl | hk8 <;> omega
                      · rw [hq4'] at hub' hn_ge
                        have : 8 * k + 2 ≤ 9 * W.length := by omega
                        have hk_cases : k = 6 ∨ 7 ≤ k := by omega
                        rcases hk_cases with rfl | hk7 <;> omega
                      · rw [hq5'] at hub' hn_ge
                        have : 10 * k + 2 ≤ 11 * W.length := by omega
                        have hk_cases : k = 6 ∨ 7 ≤ k := by omega
                        rcases hk_cases with rfl | hk7 <;> omega

/-- Ceiling-form corollary matching the exact statement of Conjecture 1 in
    Vetrík–Imran–Knor–Škrekovski (2023): `⌈2k / 3⌉ + 2 ≤ |W|`. -/
theorem vetrik_conjecture_1_ceil (k n : Nat) (hk : 6 ≤ k) (hn : 2 * k + 1 ≤ n)
    (W : List (Fin n)) (hW : IsResolvingSet n k W) :
    (2 * k + 2) / 3 + 2 ≤ W.length := by
  have h := vetrik_conjecture_1 k n hk hn W hW
  omega

end CirculantMetricDim
