import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import GramFactorImproveN4
import GramFactorImproveN5
import GramFactorImproveN6Data
import GramFactorImproveN6V0
import GramFactorImproveN6V1
import GramFactorImproveN6V2
import GramFactorImproveN6V3

/-!
# Rank-5 Gram-Factor Box Improvement for `n = 6` (`f_6 = 0.65382`) and Unified Theorem 1

Unconditional Lean 4 + Mathlib proof of Theorem 1 (`n = 6` and unified `n = 4, 5, 6`) of
`rank-five-gram-factor-improvement`: every fidelity vector in
`[32691/50000 - 10^{-16}, 32691/50000 + 10^{-16}]^6` has exact Schmidt number 5
and factor-width `> 5`, with equal-fidelity upper bound `(2 F)^6 ≤ 5`
and remaining interval width `< 1.02441 × 10^{-5}`.
-/

namespace IsotropicZeroErrorSchmidt.GramFactorImproveN6

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore

private def V6_tree : BinTree (BinTree ℤ 6) 6 := .node (.node V6_00 V6_01) (.node V6_10 V6_11)

private lemma h6_err : checkRowsErr 1000 1000 2 cCols6 cDens6 id V6_tree = true := by
  simp only [V6_tree, checkRowsErr, Bool.and_eq_true]
  exact ⟨⟨h6_err_00, h6_err_01⟩, ⟨h6_err_10, h6_err_11⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma h6_V : checkRowsAbs 43713053 V6_tree = true := rfl

/-- Unconditional `n = 6` rank-5 Gram-factor box theorem (`f_6 = 0.65382`, radius `10^{-16}`):
exact Schmidt number 5, factor-width `> 5` on the entire cube, and equal-fidelity upper bound `(2 F)^6 ≤ 5`. -/
theorem thm_rank_five_improvement_n6 :
    (∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - 32691 / 50000| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun i => 2 * F i - 1))) ∧
    (∀ F : ℝ, 0 ≤ F → F ≤ 1 →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => F)) →
      (2 * F) ^ 6 ≤ 5) ∧
    (5 : ℝ) < (2 * (653830244 / 1000000000 : ℝ)) ^ 6 ∧
    (653830244 / 1000000000 : ℝ) - (32691 / 50000 : ℝ) < 102441 / 10000000000 := by
  have h_sn5 : ∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - 32691 / 50000| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) :=
    gramFactor_box_isSchmidtNumberLe_five
      (32691 / 50000 : ℝ) ((10 : ℝ) ^ (-16 : ℤ)) (1 / 10 ^ 14 : ℝ) ((10722450964725 : ℝ) / (10000000000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      X6 M6 gramMomentsTree_X6 hD6_pos w6_base hw6_min h6_base_match
      pivK6 pivP6 h_piv6_inj cCols6 cDens6 hcCols6 hcDens6
      V6_tree 1000 1000 2 43713053 (by decide) (by decide) (by decide)
      h6_err h6_V (by norm_num [Nat.factorial])
  have h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun _ => (2 * (6538152260 / 10000000000 : ℝ) - 1))) :=
    coherenceKernel_fw_gt_five_of_parity (n := 6) (2 * (6538152260 / 10000000000 : ℝ) - 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbox := gramFactor_box_exact_five_and_fw_gt_five (n := 6)
    (32691 / 50000 : ℝ) ((10 : ℝ) ^ (-16 : ℤ)) (2 * (6538152260 / 10000000000 : ℝ) - 1)
    h_sn5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h_fw_old
  exact ⟨hbox.1, hbox.2, by norm_num, by norm_num⟩

/-- Unified Theorem 1 of `rank-five-gram-factor-improvement`:
simultaneous unconditional rank-5 Gram-factor box improvements for `n = 4, 5, 6`. -/
theorem thm1_rank_five_gram_factor_improvement :
    ((∀ F : Fin 4 → ℝ, (∀ i : Fin 4, |F i - 7473 / 10000| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 4 => 2) (fun i => 2 * F i - 1))) ∧
     (∀ F : ℝ, 0 ≤ F → F ≤ 1 →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) →
      (2 * F) ^ 4 ≤ 5) ∧
     (5 : ℝ) < (2 * (747674390611 / 1000000000000 : ℝ)) ^ 4 ∧
     (747674390611 / 1000000000000 : ℝ) - (7473 / 10000 : ℝ) < 374391 / 1000000000) ∧
    ((∀ F : Fin 5 → ℝ, (∀ i : Fin 5, |F i - 3449 / 5000| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2) (fun i => 2 * F i - 1))) ∧
     (∀ F : ℝ, 0 ≤ F → F ≤ 1 →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => F)) →
      (2 * F) ^ 5 ≤ 5) ∧
     (5 : ℝ) < (2 * (689864831716 / 1000000000000 : ℝ)) ^ 5 ∧
     (689864831716 / 1000000000000 : ℝ) - (3449 / 5000 : ℝ) < 64832 / 1000000000) ∧
    ((∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - 32691 / 50000| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun i => 2 * F i - 1))) ∧
     (∀ F : ℝ, 0 ≤ F → F ≤ 1 →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) (fun _ => F)) →
      (2 * F) ^ 6 ≤ 5) ∧
     (5 : ℝ) < (2 * (653830244 / 1000000000 : ℝ)) ^ 6 ∧
     (653830244 / 1000000000 : ℝ) - (32691 / 50000 : ℝ) < 102441 / 10000000000) :=
  ⟨IsotropicZeroErrorSchmidt.GramFactorImproveN4.thm_rank_five_improvement_n4,
   IsotropicZeroErrorSchmidt.GramFactorImproveN5.thm_rank_five_improvement_n5,
   thm_rank_five_improvement_n6⟩

end IsotropicZeroErrorSchmidt.GramFactorImproveN6
