import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import ExactFiveSixCore
import ExactFiveSixN5
import ExactFiveSixN6Data
import ExactFiveSixN6V0
import ExactFiveSixN6V1
import ExactFiveSixN6V2
import ExactFiveSixN6V3

/-!
# Exact Rank-5 Bell Threshold for `n = 6` (`f_6 = 5^{1/6} / 2`) & Unified Theorem 1

Unconditional Lean 4 + Mathlib proof of Theorem 1 (`n = 6` and unified `n = 5, 6`) of
`papers/isotropic-zero-error-schmidt/rank-five-exact-five-six`.
-/

namespace IsotropicZeroErrorSchmidt.ExactFiveSixN6

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.ExactFiveSixCore

private def V6_tree : BinTree (BinTree ℤ 6) 6 := .node (.node V6_00 V6_01) (.node V6_10 V6_11)

private lemma h6_err : checkRowsErr 1000 1000 2 cCols6 cDens6 id V6_tree = true := by
  simp only [V6_tree, checkRowsErr, Bool.and_eq_true]
  exact ⟨⟨h6_err_00, h6_err_01⟩, ⟨h6_err_10, h6_err_11⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma h6_V : checkRowsAbs 581174 V6_tree = true := rfl

/-- Exact 6-copy rank-5 Bell threshold `f_6 = 5^(1/6) / 2`. -/
noncomputable def f6_exact : ℝ := (5 : ℝ) ^ ((1 : ℝ) / 6) / 2

lemma f6_exact_pow : (2 * f6_exact) ^ 6 = (5 : ℝ) := by
  have h1 : 2 * f6_exact = (5 : ℝ) ^ ((1 : ℝ) / 6) := by unfold f6_exact; ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

lemma f6_exact_bracket : r6_lo < 2 * f6_exact - 1 ∧ 2 * f6_exact - 1 < r6_hi := by
  have hpow : (1 + (2 * f6_exact - 1)) ^ 6 = (5 : ℝ) := by
    have : 1 + (2 * f6_exact - 1) = 2 * f6_exact := by ring
    rw [this, f6_exact_pow]
  have hpos : 0 ≤ 2 * f6_exact := by
    unfold f6_exact; positivity
  constructor
  · by_contra hle; push Not at hle
    have h1 : (1 + (2 * f6_exact - 1)) ^ 6 ≤ (1 + r6_lo) ^ 6 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 6
    linarith [hr6_bracket.1, hpow]
  · by_contra hle; push Not at hle
    have h1 : (1 + r6_hi) ^ 6 ≤ (1 + (2 * f6_exact - 1)) ^ 6 :=
      pow_le_pow_left₀ (by simp [r6_hi]; norm_num) (by linarith) 6
    linarith [hr6_bracket.2, hpow]

/-- Unconditional `n = 6` exact rank-5 Bell-threshold and local unequal-fidelity criterion theorem
(`f_6 = 5^{1/6} / 2`, neighborhood radius `10^{-16}`). -/
theorem thm_exact_five_six_n6 :
    sSup { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => x)) } = f6_exact ∧
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => f6_exact)) ∧
    ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => f6_exact)) ∧
    (∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - f6_exact| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F)) ↔
        ∏ i : Fin 6, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun i => 2 * F i - 1))) := by
  have hbr := f6_exact_bracket
  have hf_lo_num : (1 + r6_lo) / 2 < f6_exact := by linarith [hbr.1]
  have hf_hi_num : f6_exact < (1 + r6_hi) / 2 := by linarith [hbr.2]
  have h_base_match : ∀ c : Fin 6,
      |(∑ k : Fin 6, w6_base k * (((cardSumsTree (M6 k)).getD c.val 0 : ℝ) /
        (((6 : ℕ).choose c.val : ℝ) * ((evalTree (M6 k) 0 : ℤ) : ℝ)))) -
        (2 * f6_exact - 1) ^ c.val| ≤ (1 / 10 ^ 14 : ℝ) := by
    intro c
    have hb := h6_base_match_bounds c
    have hpow_lo : r6_lo ^ c.val ≤ (2 * f6_exact - 1) ^ c.val :=
      pow_le_pow_left₀ (by simp [r6_lo]; norm_num) (le_of_lt hbr.1) c.val
    have hr_nn : (0 : ℝ) ≤ 2 * f6_exact - 1 := by
      have : (0 : ℝ) ≤ r6_lo := by simp [r6_lo]; norm_num
      linarith [hbr.1]
    have hpow_hi : (2 * f6_exact - 1) ^ c.val ≤ r6_hi ^ c.val :=
      pow_le_pow_left₀ hr_nn (le_of_lt hbr.2) c.val
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_surf : ∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - f6_exact| ≤ (10 : ℝ) ^ (-14 : ℤ)) →
      (∏ i : Fin 6, (2 * F i) = 5) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) :=
    exactProjector_surface_isSchmidtNumberLe_five (by omega)
      f6_exact ((10 : ℝ) ^ (-14 : ℤ)) (1 / 10 ^ 14 : ℝ) w6_min
      (by norm_num) (by norm_num)
      (by simp only [r6_lo] at hf_lo_num; norm_num at hf_lo_num ⊢; linarith)
      (by simp only [r6_hi] at hf_hi_num; norm_num at hf_hi_num ⊢; linarith)
      X6 A6 d6 hAdj6 M6 hM6 hD6_pos hBell6
      w6_base hw6_min h_base_match
      pivK6 pivP6 h_piv6_inj cCols6 cDens6 hcCols6 hcDens6
      V6_tree 1000 1000 2 581174 (by decide) (by decide) (by decide)
      h6_err h6_V (by simp only [w6_min]; norm_num [Nat.factorial])
  have h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2)
      (fun _ => (2 * (6538152260 / 10000000000 : ℝ) - 1))) :=
    coherenceKernel_fw_gt_five_of_parity (n := 6) (2 * (6538152260 / 10000000000 : ℝ) - 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_sn4_lb : (4 : ℝ) < (2 * (f6_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 6 := by
    have h1 : (2 * ((1 + r6_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 6 ≤
        (2 * (f6_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 6 :=
      pow_le_pow_left₀ (by simp [r6_lo]; norm_num) (by linarith) 6
    have h2 : (4 : ℝ) < (2 * ((1 + r6_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 6 := by
      simp only [r6_lo]; norm_num
    exact lt_of_lt_of_le h2 h1
  have h_raise_ub : (5 : ℝ) / (2 * (2 * (f6_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ (6 - 1)) ≤
      f6_exact + (10 : ℝ) ^ (-14 : ℤ) := by
    have h1 : (2 * ((1 + r6_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 ≤
        (2 * (f6_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 :=
      pow_le_pow_left₀ (by simp [r6_lo]; norm_num) (by linarith) 5
    have hpos1 : (0 : ℝ) < 2 * (2 * ((1 + r6_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 := by
      simp only [r6_lo]; positivity
    have h2 : (5 : ℝ) / (2 * (2 * (f6_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 5) ≤
        (5 : ℝ) / (2 * (2 * ((1 + r6_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 5) :=
      div_le_div_of_nonneg_left (by norm_num) hpos1 (by linarith)
    have h3 : (5 : ℝ) / (2 * (2 * ((1 + r6_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 5) ≤
        (1 + r6_lo) / 2 + (10 : ℝ) ^ (-14 : ℤ) := by
      simp only [r6_lo]; norm_num
    change (5 : ℝ) / (2 * (2 * (f6_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 5) ≤ f6_exact + (10 : ℝ) ^ (-14 : ℤ)
    linarith
  exact exactEndpoint_box_criterion (by omega)
    f6_exact ((10 : ℝ) ^ (-16 : ℤ)) ((10 : ℝ) ^ (-14 : ℤ))
    (2 * (6538152260 / 10000000000 : ℝ) - 1)
    f6_exact_pow (by norm_num) (by norm_num)
    (by simp only [r6_lo] at hf_lo_num; norm_num at hf_lo_num ⊢; linarith)
    (by simp only [r6_hi] at hf_hi_num; norm_num at hf_hi_num ⊢; linarith)
    h_sn4_lb h_raise_ub h_surf
    (by norm_num)
    (by simp only [r6_lo] at hf_lo_num; norm_num at hf_lo_num ⊢; linarith)
    h_fw_old

/-- Unified Theorem 1 of `papers/isotropic-zero-error-schmidt/rank-five-exact-five-six`:
simultaneous exact rank-5 Bell thresholds `F_{n,5} = 5^{1/n} / 2`, `SN(ρ(f_n)^{⊗ n}) = 5`,
exact unequal-fidelity criterion on `|F_i - f_n| ≤ 10^{-16}`, and factor width `> 5` for `n = 5, 6`. -/
theorem thm1_rank_five_exact_five_six :
    (sSup { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => x)) } =
        IsotropicZeroErrorSchmidt.ExactFiveSixN5.f5_exact ∧
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => IsotropicZeroErrorSchmidt.ExactFiveSixN5.f5_exact)) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => IsotropicZeroErrorSchmidt.ExactFiveSixN5.f5_exact)) ∧
      (∀ F : Fin 5 → ℝ, (∀ i : Fin 5, |F i - IsotropicZeroErrorSchmidt.ExactFiveSixN5.f5_exact| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
        ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
          ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F)) ↔
          ∏ i : Fin 5, (2 * F i) ≤ 5) ∧
        ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2) (fun i => 2 * F i - 1)))) ∧
    (sSup { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => x)) } = f6_exact ∧
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => f6_exact)) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => f6_exact)) ∧
      (∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - f6_exact| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
        ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
          ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F)) ↔
          ∏ i : Fin 6, (2 * F i) ≤ 5) ∧
        ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun i => 2 * F i - 1)))) :=
  ⟨IsotropicZeroErrorSchmidt.ExactFiveSixN5.thm_exact_five_six_n5, thm_exact_five_six_n6⟩

end IsotropicZeroErrorSchmidt.ExactFiveSixN6
