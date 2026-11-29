import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spectral Moment Inequalities and Rational Certificate Step Lemmas (OQP E29)

This module formalizes:
1. `second_moment_lower_bound`: `q ≥ λ_max^2 + (1 - λ_max)^2 / (d - 1)`.
2. `max_eigenvalue_from_q4`: for `d = 4`, `Tr(A) = 1`, `Tr(A^2) ≤ 2` implies
   `λ_i ≤ (1 + √21) / 4`.
3. `capped_third_moment_bound`: our 5-line, calculus-free sharp capped third-moment
   inequality `∑ λ_i^3 ≤ L^3 + (q - L^2)^(3/2)` for `√(q/2) ≤ L ≤ √q`.
4. `uncapped_third_moment_linear`: `∑ λ_i^3 ≤ L * ∑ λ_i^2` whenever `∀ i, λ_i ≤ L`.
5. `step_L_cert` and `step_Q_cert`: master purely algebraic step lemmas for our
   coupled rational certificates and infinite tail induction.
-/

namespace E29MagicPurity.SpectralBounds

open Finset BigOperators

/--
Elementary finite Cauchy–Schwarz inequality:
`(∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, (f i)^2`.
-/
private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (f i) ^ 2 := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]
    simp
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS
    set avg : ℝ := (∑ i ∈ S, f i) / (S.card : ℝ)
    have hnn : 0 ≤ ∑ i ∈ S, (f i - avg) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp : ∑ i ∈ S, (f i - avg) ^ 2 =
        (∑ i ∈ S, (f i) ^ 2) - 2 * avg * (∑ i ∈ S, f i) + (S.card : ℝ) * avg ^ 2 := by
      have hrew : ∀ i, (f i - avg) ^ 2 = (f i) ^ 2 - 2 * avg * f i + avg ^ 2 := fun i => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hexp] at hnn
    have hmul : (S.card : ℝ) * avg = ∑ i ∈ S, f i := mul_div_cancel₀ _ (ne_of_gt hcard_pos)
    have hfinal : 0 ≤ (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 2) - (∑ i ∈ S, f i) ^ 2 := by
      have h1 := mul_nonneg (le_of_lt hcard_pos) hnn
      nlinarith
    linarith

/--
Cauchy–Schwarz lower bound on `q = ∑ λ_i^2` given `∑ λ_i = 1` and a distinguished
eigenvalue `λ_{i₀}`: `q ≥ λ_{i₀}^2 + (1 - λ_{i₀})^2 / (d - 1)`.
-/
theorem second_moment_lower_bound
    {d : ℕ} (hd : 2 ≤ d)
    (lam : Fin d → ℝ) (i0 : Fin d) (q : ℝ)
    (hsum1 : ∑ i : Fin d, lam i = 1)
    (hsum2 : ∑ i : Fin d, (lam i) ^ 2 = q) :
    (lam i0) ^ 2 + (1 - lam i0) ^ 2 / ((d : ℝ) - 1) ≤ q := by
  let S : Finset (Fin d) := Finset.univ.erase i0
  have hScard : (S.card : ℝ) = (d : ℝ) - 1 := by
    have h1 : S.card = d - 1 := by simp [S]
    rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
  have hS1 : ∑ i ∈ S, lam i = 1 - lam i0 := by
    have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i0)
    linarith
  have hS2 : ∑ i ∈ S, (lam i) ^ 2 = q - (lam i0) ^ 2 := by
    have := Finset.add_sum_erase Finset.univ (fun i => (lam i) ^ 2) (Finset.mem_univ i0)
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq S lam
  rw [hS1, hS2, hScard] at hcs
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdiv : (1 - lam i0) ^ 2 / ((d : ℝ) - 1) ≤ q - (lam i0) ^ 2 := by
    rw [div_le_iff₀ hd1]
    linarith
  linarith

/--
**Two-qubit spectral ceiling from `Q_4 = 2` alone.**
If `d = 4`, `∑ λ_i = 1`, and `∑ λ_i^2 ≤ 2`, then every eigenvalue satisfies
`λ_i ≤ (1 + √21) / 4`.
-/
theorem max_eigenvalue_from_q4
    (lam : Fin 4 → ℝ)
    (hsum1 : ∑ i : Fin 4, lam i = 1)
    (hsum2 : ∑ i : Fin 4, (lam i) ^ 2 ≤ 2) (i0 : Fin 4) :
    lam i0 ≤ (1 + Real.sqrt 21) / 4 := by
  have hlb := second_moment_lower_bound (d := 4) (by omega) lam i0 (∑ i : Fin 4, (lam i) ^ 2) hsum1 rfl
  have hle : (lam i0) ^ 2 + (1 - lam i0) ^ 2 / ((4 : ℝ) - 1) ≤ 2 := by linarith
  have hquad : (4 * lam i0 - 1) ^ 2 ≤ 21 := by nlinarith
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt 21 := Real.sqrt_nonneg 21
  nlinarith

/--
Simple linear third-moment bound: if `∀ i, lam i ≤ L`, then
`∑ (lam i)^3 ≤ L * ∑ (lam i)^2`.
-/
theorem uncapped_third_moment_linear
    {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (L : ℝ) (hbound : ∀ i, lam i ≤ L) :
    ∑ i : ι, (lam i) ^ 3 ≤ L * ∑ i : ι, (lam i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 : lam i ≤ L := hbound i
  have h2 : 0 ≤ (lam i) ^ 2 := sq_nonneg (lam i)
  nlinarith

/--
Algebraic monotonicity helper (zero calculus):
if `q / 2 ≤ u ≤ v ≤ q` (with `q ≥ 0`), then
`u * √u + (q - u) * √(q - u) ≤ v * √v + (q - v) * √(q - v)`.
-/
theorem power_three_halves_sym_mono
    (q u v : ℝ) (hu_lo : q / 2 ≤ u) (huv : u ≤ v) (hv_hi : v ≤ q) :
    u * Real.sqrt u + (q - u) * Real.sqrt (q - u) ≤
    v * Real.sqrt v + (q - v) * Real.sqrt (q - v) := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hqu0 : 0 ≤ q - u := by linarith
  have hqv0 : 0 ≤ q - v := by linarith
  set A := Real.sqrt v
  set B := Real.sqrt u
  set C := Real.sqrt (q - u)
  set D := Real.sqrt (q - v)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = v := Real.sq_sqrt hv0
  have hB2 : B ^ 2 = u := Real.sq_sqrt hu0
  have hC2 : C ^ 2 = q - u := Real.sq_sqrt hqu0
  have hD2 : D ^ 2 = q - v := Real.sq_sqrt hqv0
  have hgoal_eq :
      u * A * 0 + (u * B + (q - u) * C) = B ^ 3 + C ^ 3 ∧
      v * A + (q - v) * D = A ^ 3 + D ^ 3 := by
    constructor <;> nlinarith [hA2, hB2, hC2, hD2]
  suffices h3 : B ^ 3 + C ^ 3 ≤ A ^ 3 + D ^ 3 by
    linarith [hgoal_eq.1, hgoal_eq.2]
  have hBC : C ≤ B := Real.sqrt_le_sqrt (by linarith)
  have hAB : B ≤ A := Real.sqrt_le_sqrt huv
  have hCD : D ≤ C := Real.sqrt_le_sqrt (by linarith)
  have hdiff_eq : A ^ 2 - B ^ 2 = C ^ 2 - D ^ 2 := by linarith
  by_cases hCD_eq : C + D = 0
  · have hC_z : C = 0 := by linarith
    have hD_z : D = 0 := by linarith
    rw [hC_z, hD_z]
    nlinarith
  · have hCD_pos : 0 < C + D := lt_of_le_of_ne (by linarith) (Ne.symm hCD_eq)
    have hAB_pos : 0 < A + B := by linarith
    have hkey : (C ^ 2 + C * D + D ^ 2) * (A + B) ≤ (A ^ 2 + A * B + B ^ 2) * (C + D) := by
      -- (A^2+AB+B^2)(C+D) - (C^2+CD+D^2)(A+B)
      -- = (A - C)*(A*C + B*C + A*D) + (B - D)*(B*D + B*C + A*D) - ... check exact identity:
      -- Direct: (A^2+AB+B^2)(C+D) - (C^2+CD+D^2)(A+B)
      -- = (A - C)*(A*C + B*C) + (A - D)*(A*D) + (B - C)*(B*C) + (B - D)*(B*D + A*D) ... wait:
      -- Expand: A^2 C + A^2 D + A B C + A B D + B^2 C + B^2 D - C^2 A - C^2 B - C D A - C D B - D^2 A - D^2 B
      -- = A*C*(A - C) + A*D*(A - D) + B*C*(B - C) + B*D*(B - D) + A*B*(C + D) - C*D*(A + B)
      -- = A*C*(A - C) + A*D*(A - D) + B*C*(B - C) + B*D*(B - D) + C*(A*B - D*B) + D*(A*B - C*A)
      -- = A*C*(A - C) + A*D*(A - D) + B*C*(B - C) + B*D*(B - D) + B*C*(A - D) + A*D*(B - C) ≥ 0!
      have hid : (A ^ 2 + A * B + B ^ 2) * (C + D) - (C ^ 2 + C * D + D ^ 2) * (A + B) =
          A * C * (A - C) + A * D * (A - D) + B * C * (B - C) + B * D * (B - D) +
          B * C * (A - D) + A * D * (B - C) := by ring
      have t1 : 0 ≤ A * C * (A - C) := mul_nonneg (mul_nonneg hA0 hC0) (by linarith)
      have t2 : 0 ≤ A * D * (A - D) := mul_nonneg (mul_nonneg hA0 hD0) (by linarith)
      have t3 : 0 ≤ B * C * (B - C) := mul_nonneg (mul_nonneg hB0 hC0) (by linarith)
      have t4 : 0 ≤ B * D * (B - D) := mul_nonneg (mul_nonneg hB0 hD0) (by linarith)
      have t5 : 0 ≤ B * C * (A - D) := mul_nonneg (mul_nonneg hB0 hC0) (by linarith)
      have t6 : 0 ≤ A * D * (B - C) := mul_nonneg (mul_nonneg hA0 hD0) (by linarith)
      linarith
    have hsq_nn : 0 ≤ A ^ 2 - B ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hkey hsq_nn
    have hL : (A ^ 2 - B ^ 2) * ((C ^ 2 + C * D + D ^ 2) * (A + B)) =
        (A + B) * (C + D) * (C ^ 3 - D ^ 3) := by
      rw [hdiff_eq]; ring
    have hR : (A ^ 2 - B ^ 2) * ((A ^ 2 + A * B + B ^ 2) * (C + D)) =
        (A + B) * (C + D) * (A ^ 3 - B ^ 3) := by ring
    rw [hL, hR] at hmul
    have hpos : 0 < (A + B) * (C + D) := mul_pos hAB_pos hCD_pos
    have hfin : C ^ 3 - D ^ 3 ≤ A ^ 3 - B ^ 3 := le_of_mul_le_mul_left hmul hpos
    linarith

/--
**Theorem 2 (Elementary Capped Third-Moment Inequality).**
For any real vector `lam : Fin d → ℝ` (`d ≥ 1`) with `∑ (lam i)^2 = q > 0`,
`∀ i, lam i ≤ L`, and `q / 2 ≤ L^2 ≤ q` (with `0 ≤ L`):
  `∑ (lam i)^3 ≤ L^3 + (q - L^2) * √(q - L^2)`.
-/
theorem capped_third_moment_bound
    {d : ℕ} (hd : 1 ≤ d)
    (lam : Fin d → ℝ) (q L : ℝ)
    (hq : 0 < q) (hL0 : 0 ≤ L)
    (hL_lo : q / 2 ≤ L ^ 2) (hL_hi : L ^ 2 ≤ q)
    (hsum2 : ∑ i : Fin d, (lam i) ^ 2 = q)
    (hbound : ∀ i, lam i ≤ L) :
    ∑ i : Fin d, (lam i) ^ 3 ≤ L ^ 3 + (q - L ^ 2) * Real.sqrt (q - L ^ 2) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ lam hne
  set x := lam i0
  have hx_le_L : x ≤ L := hbound i0
  by_cases hx_small : x ≤ Real.sqrt (q / 2)
  · have hlin := uncapped_third_moment_linear lam (Real.sqrt (q / 2))
      (fun i => le_trans (hi0_max i (Finset.mem_univ i)) hx_small)
    rw [hsum2] at hlin
    have hmono := power_three_halves_sym_mono q (q / 2) (L ^ 2) (le_refl _) hL_lo hL_hi
    rw [Real.sqrt_sq hL0] at hmono
    have hq2 : q - q / 2 = q / 2 := by ring
    rw [hq2] at hmono
    linarith
  · push Not at hx_small
    have hx_pos : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hx_small
    have hx2_lo : q / 2 ≤ x ^ 2 := by
      have hsq : Real.sqrt (q / 2) ^ 2 = q / 2 := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (q / 2)]
    have hx2_le_L2 : x ^ 2 ≤ L ^ 2 := by nlinarith
    have hx2_le_q : x ^ 2 ≤ q := le_trans hx2_le_L2 hL_hi
    let S : Finset (Fin d) := Finset.univ.erase i0
    have hS2 : ∑ i ∈ S, (lam i) ^ 2 = q - x ^ 2 := by
      have := Finset.add_sum_erase Finset.univ (fun i => (lam i) ^ 2) (Finset.mem_univ i0)
      linarith
    have hS3 : ∑ i ∈ S, (lam i) ^ 3 ≤ Real.sqrt (q - x ^ 2) * ∑ i ∈ S, (lam i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi2 : (lam i) ^ 2 ≤ q - x ^ 2 := by
        rw [← hS2]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (lam j)) hi
      have hle_rt : lam i ≤ Real.sqrt (q - x ^ 2) := by
        calc lam i ≤ |lam i| := le_abs_self _
          _ = Real.sqrt ((lam i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (q - x ^ 2) := Real.sqrt_le_sqrt hi2
      nlinarith [sq_nonneg (lam i)]
    have hsplit3 : ∑ i : Fin d, (lam i) ^ 3 = x ^ 3 + ∑ i ∈ S, (lam i) ^ 3 :=
      (Finset.add_sum_erase Finset.univ (fun i => (lam i) ^ 3) (Finset.mem_univ i0)).symm
    have hstep1 : ∑ i : Fin d, (lam i) ^ 3 ≤ x ^ 3 + (q - x ^ 2) * Real.sqrt (q - x ^ 2) := by
      rw [hsplit3, hS2] at *
      linarith
    have hmono := power_three_halves_sym_mono q (x ^ 2) (L ^ 2) hx2_lo hx2_le_L2 hL_hi
    rw [Real.sqrt_sq (le_of_lt hx_pos), Real.sqrt_sq hL0] at hmono
    linarith

/--
**Master Step Lemma for `L_d` (Eigenvalue Upper Bound).**
-/
theorem step_L_cert
    (d W_prev W lam q : ℝ)
    (hd : 8 ≤ d)
    (hWp_lo : 1 ≤ W_prev)
    (hW_lo : W_prev ≤ W) (hW_hi : W ≤ 2)
    (hlam_sq : lam ^ 2 ≤ d)
    (hcomp : d * (lam - W_prev) ≤ 2 * lam ^ 2 - W_prev * q - 1)
    (hqlb : lam ^ 2 + (1 - lam) ^ 2 / (d - 1) ≤ q)
    (hcert : (2 - W_prev) * W ^ 2 - W_prev * (1 - W) ^ 2 / (d - 1) - 1 ≤ d * (W - W_prev)) :
    lam ≤ W := by
  by_contra hgt
  push Not at hgt
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  -- Clear denominators by multiplying both hqlb and hcert by (d - 1) > 0:
  have hqlb' : lam ^ 2 * (d - 1) + (1 - lam) ^ 2 ≤ q * (d - 1) := by
    have := (mul_le_mul_iff_left₀ hd1).mpr hqlb
    have hrew : (lam ^ 2 + (1 - lam) ^ 2 / (d - 1)) * (d - 1) =
        lam ^ 2 * (d - 1) + (1 - lam) ^ 2 := by
      field_simp [ne_of_gt hd1]
    linarith
  have hcert' : (2 - W_prev) * W ^ 2 * (d - 1) - W_prev * (1 - W) ^ 2 - (d - 1) ≤
      d * (W - W_prev) * (d - 1) := by
    have := (mul_le_mul_iff_left₀ hd1).mpr hcert
    have hrew : ((2 - W_prev) * W ^ 2 - W_prev * (1 - W) ^ 2 / (d - 1) - 1) * (d - 1) =
        (2 - W_prev) * W ^ 2 * (d - 1) - W_prev * (1 - W) ^ 2 - (d - 1) := by
      field_simp [ne_of_gt hd1]
    linarith
  have hcomp' : d * (lam - W_prev) * (d - 1) ≤
      2 * lam ^ 2 * (d - 1) - W_prev * (q * (d - 1)) - (d - 1) := by
    have := (mul_le_mul_iff_left₀ hd1).mpr hcomp
    linarith
  have hsub : d * (lam - W_prev) * (d - 1) ≤
      (2 - W_prev) * lam ^ 2 * (d - 1) - W_prev * (1 - lam) ^ 2 - (d - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hqlb' (by linarith : 0 ≤ W_prev)
    linarith
  -- Subtract hcert' from hsub and factor (lam - W) > 0:
  have hdiff : (lam - W) * (d * (d - 1) - (2 - W_prev) * (lam + W) * (d - 1) +
      W_prev * (lam + W - 2)) ≤ 0 := by
    nlinarith [hsub, hcert']
  have hpos : 0 < lam - W := by linarith
  have hlam_lt : lam < d / 2 - 1 := by
    have : (d / 2 - 1) ^ 2 > d := by nlinarith
    nlinarith
  have hbrack : 0 < d * (d - 1) - (2 - W_prev) * (lam + W) * (d - 1) +
      W_prev * (lam + W - 2) := by
    have h1 : lam + W < d / 2 + 1 := by linarith
    have h2 : (2 - W_prev) * (lam + W) ≤ lam + W := by
      have : 0 ≤ lam + W := by linarith
      nlinarith
    have h3 : (2 - W_prev) * (lam + W) < d := by linarith
    have h4 : (2 - W_prev) * (lam + W) * (d - 1) < d * (d - 1) :=
      mul_lt_mul_of_pos_right h3 hd1
    have h5 : 0 ≤ W_prev * (lam + W - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have : 0 < (lam - W) * (d * (d - 1) - (2 - W_prev) * (lam + W) * (d - 1) +
      W_prev * (lam + W - 2)) := mul_pos hpos hbrack
  linarith

/--
**Master Step Lemma for `Q_d` (Second-Moment Upper Bound).**
-/
theorem step_Q_cert
    {n_dim : ℕ} (hn_dim : 1 ≤ n_dim)
    (d W_prev U_prev W_cur U lam_c s_c q : ℝ)
    (lam_vec : Fin n_dim → ℝ)
    (hd : 8 ≤ d)
    (hWp0 : 0 ≤ W_prev) (hUp0 : 2 ≤ U_prev) (hU_ge : U_prev ≤ U)
    (hWc_lt : W_cur < d / 4) (hlamc0 : 0 ≤ lam_c) (hlamc_lt : lam_c < d / 4)
    (hlamc_hi : lam_c ^ 2 ≤ U)
    (hs0 : 0 < s_c) (hs2 : U - lam_c ^ 2 ≤ s_c ^ 2)
    (hcert_lam : 2 * lam_c ^ 2 - W_prev * U - 1 ≤ d * (lam_c - W_prev))
    (hcert_Q : 2 * (lam_c ^ 3 + s_c ^ 3) ≤ d * (U - U_prev) + U_prev * U + 1)
    (hcert_mono : 18 * lam_c ^ 2 < (d + U_prev) ^ 2)
    (hcert_hi : 0 < (d + U_prev - 2 * lam_c) * (2 * lam_c ^ 2) - d * U_prev + 1)
    (hsum2 : ∑ i : Fin n_dim, (lam_vec i) ^ 2 = q)
    (hlam_le_W : ∀ i, lam_vec i ≤ W_cur)
    (hcomp_L : ∀ i, d * (lam_vec i - W_prev) ≤ 2 * (lam_vec i) ^ 2 - W_prev * q - 1)
    (hcomp_Q : d * (q - U_prev) ≤ 2 * (∑ i : Fin n_dim, (lam_vec i) ^ 3) - U_prev * q - 1) :
    q ≤ U := by
  by_contra hq_gt
  push Not at hq_gt
  have hq_pos : 0 < q := by linarith
  have hlam_le_c : ∀ i, lam_vec i ≤ lam_c := by
    intro i
    by_contra hi_gt
    push Not at hi_gt
    have h1 : d * (lam_vec i - W_prev) ≤ 2 * (lam_vec i) ^ 2 - W_prev * U - 1 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hq_gt) hWp0
      linarith [hcomp_L i]
    have h2 : d * (lam_vec i - lam_c) ≤ 2 * ((lam_vec i) ^ 2 - lam_c ^ 2) := by linarith
    have h3 : (lam_vec i - lam_c) * (d - 2 * (lam_vec i + lam_c)) ≤ 0 := by nlinarith
    have h4 : 0 < lam_vec i - lam_c := by linarith
    have h5 : 0 < d - 2 * (lam_vec i + lam_c) := by linarith [hlam_le_W i]
    have h6 : 0 < (lam_vec i - lam_c) * (d - 2 * (lam_vec i + lam_c)) := mul_pos h4 h5
    linarith
  by_cases hq_mid : q ≤ 2 * lam_c ^ 2
  · have ht_ub := capped_third_moment_bound hn_dim lam_vec q lam_c hq_pos hlamc0
      (by linarith) (by linarith) hsum2 hlam_le_c
    set u1 := Real.sqrt (U - lam_c ^ 2)
    set u2 := Real.sqrt (q - lam_c ^ 2)
    have hu1_nn : 0 ≤ u1 := Real.sqrt_nonneg _
    have hu2_nn : 0 ≤ u2 := Real.sqrt_nonneg _
    have hu1_sq : u1 ^ 2 = U - lam_c ^ 2 := Real.sq_sqrt (by linarith)
    have hu2_sq : u2 ^ 2 = q - lam_c ^ 2 := Real.sq_sqrt (by linarith)
    have hu1_le_s : u1 ≤ s_c := by
      have hsq : u1 ^ 2 ≤ s_c ^ 2 := by linarith
      nlinarith [hu1_nn, hs0]
    have hu1_le_u2 : u1 ≤ u2 := Real.sqrt_le_sqrt (by linarith)
    have hu2_le_lamc : u2 ≤ lam_c := by
      have hsq : u2 ^ 2 ≤ lam_c ^ 2 := by linarith
      nlinarith [hu2_nn, hlamc0]
    have hcube_diff : 2 * (u2 ^ 3 - u1 ^ 3) ≤ 3 * lam_c * (q - U) := by
      have hdiff_nn : 0 ≤ u2 - u1 := sub_nonneg.mpr hu1_le_u2
      have hsum_nn : 0 ≤ u2 + 2 * u1 := by linarith
      have hprod : 0 ≤ (u2 - u1) * (u2 + 2 * u1) := mul_nonneg hdiff_nn hsum_nn
      have hA : 2 * (u2 ^ 3 - u1 ^ 3) ≤ 3 * u2 * (u2 ^ 2 - u1 ^ 2) := by
        have hid : 3 * u2 * (u2 ^ 2 - u1 ^ 2) - 2 * (u2 ^ 3 - u1 ^ 3) =
            (u2 - u1) * (u2 - u1) * (u2 + 2 * u1) := by ring
        have : 0 ≤ (u2 - u1) * (u2 - u1) * (u2 + 2 * u1) :=
          mul_nonneg (mul_nonneg hdiff_nn hdiff_nn) hsum_nn
        linarith
      have hB : u2 ^ 2 - u1 ^ 2 = q - U := by linarith
      rw [hB] at hA
      have hC : 3 * u2 * (q - U) ≤ 3 * lam_c * (q - U) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have h3lam : 3 * lam_c < d + U_prev := by
      have hsq : (3 * lam_c) ^ 2 < (d + U_prev) ^ 2 := by nlinarith only [hcert_mono, hlamc0]
      have hpos : 0 < d + U_prev := by linarith only [hd, hUp0]
      nlinarith only [hlamc0, hpos, hsq]
    have hgrow : 2 * (u2 ^ 3 - u1 ^ 3) < (d + U_prev) * (q - U) := by
      have h1 : 3 * lam_c * (q - U) < (d + U_prev) * (q - U) :=
        mul_lt_mul_of_pos_right h3lam (by linarith only [hq_gt])
      linarith only [hcube_diff, h1]
    have hu1_cube : u1 ^ 3 ≤ s_c ^ 3 := by
      have h1 : u1 ^ 2 ≤ s_c ^ 2 := by linarith only [hu1_sq, hs2]
      have h2 : u1 ^ 2 * u1 ≤ s_c ^ 2 * s_c :=
        mul_le_mul h1 hu1_le_s hu1_nn (sq_nonneg s_c)
      have h3 : u1 ^ 3 = u1 ^ 2 * u1 := by ring
      have h4 : s_c ^ 3 = s_c ^ 2 * s_c := by ring
      linarith only [h2, h3, h4]
    have hu2_cube : (q - lam_c ^ 2) * Real.sqrt (q - lam_c ^ 2) = u2 ^ 3 := by
      change (q - lam_c ^ 2) * u2 = u2 ^ 3
      rw [← hu2_sq]; ring
    rw [hu2_cube] at ht_ub
    have hlin_comb : d * (q - U_prev) + U_prev * q + 1 =
        (d * (U - U_prev) + U_prev * U + 1) + (d + U_prev) * (q - U) := by ring
    linarith only [hcomp_Q, ht_ub, hcert_Q, hu1_cube, hgrow, hlin_comb]
  · push Not at hq_mid
    have ht_lin := uncapped_third_moment_linear lam_vec lam_c hlam_le_c
    rw [hsum2] at ht_lin
    have hcoeff : 0 < d + U_prev - 2 * lam_c := by linarith
    have hbig : (d + U_prev - 2 * lam_c) * (2 * lam_c ^ 2) < (d + U_prev - 2 * lam_c) * q :=
      mul_lt_mul_of_pos_left hq_mid hcoeff
    linarith

end E29MagicPurity.SpectralBounds
