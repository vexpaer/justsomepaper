import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import HetSurfCore
import HetSurfR0b
import HetSurfR1b
import HetSurfR2b

/-!
# Rank-5 Four-Copy Heterogeneous Surfaces (Theorem 1)

Unconditional Lean 4.36.0 + Mathlib certification of Theorem 1 in
`papers/isotropic-zero-error-schmidt/rank-five-four-copy-heterogeneous-surfaces/paper.tex`:
for each of the three rows `(f, δ)` in
- `(0.74735, 0.0028)`,
- `(0.74736, 0.0015)`,
- `(0.7473632, 0.0005)`,
and all independent `F_0, F_1, F_2 ∈ [f - δ, f + δ]` with
`F_4^* = (2 f)^4 / (2 (2 F_0)(2 F_1)(2 F_2))`:
1. `1/4 ≤ F_4^* ≤ 1`.
2. For all `1/4 ≤ F_3 ≤ F_4^*`, `prodIsoState (fun _ : Fin 4 => 2) F` has `IsSchmidtNumberLe 5`,
   and whenever `∏ i, (2 F i) > 4`, `¬ IsSchmidtNumberLe 4` (exact Schmidt number 5).
3. Every point on the product surface `F_3 = F_4^*` has exact Schmidt number 5.
4. Corollary: `7473632 / 10000000 ≤ F_{4,5}`.
-/

namespace IsotropicZeroErrorSchmidt.FourCopyHetSurfaces

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.HetSurfCore
  IsotropicZeroErrorSchmidt.HetSurfR0b
  IsotropicZeroErrorSchmidt.HetSurfR1b
  IsotropicZeroErrorSchmidt.HetSurfR2b

/-- Row 0 (`f = 0.74735`, `δ = 0.0028`) of Theorem 1. -/
theorem thm_het_surface_row0 :
    ∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, (74735 / 100000 - 28 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (74735 / 100000 + 28 / 10000 : ℝ)) →
      let F4_star : ℝ := (2 * (74735 / 100000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F)) := by
  have hf : (74735 / 100000 : ℝ) = (14947 : ℝ) / 20000 := by norm_num
  have hd : (28 / 10000 : ℝ) = (56 : ℝ) / 20000 := by norm_num
  rw [hf, hd]
  exact hetSurface_region_theorem ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    all_sorted_R0

/-- Row 1 (`f = 0.74736`, `δ = 0.0015`) of Theorem 1. -/
theorem thm_het_surface_row1 :
    ∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, (74736 / 100000 - 15 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (74736 / 100000 + 15 / 10000 : ℝ)) →
      let F4_star : ℝ := (2 * (74736 / 100000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F)) := by
  have hf : (74736 / 100000 : ℝ) = (37368 : ℝ) / 50000 := by norm_num
  have hd : (15 / 10000 : ℝ) = (75 : ℝ) / 50000 := by norm_num
  rw [hf, hd]
  exact hetSurface_region_theorem ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    all_sorted_R1

/-- Row 2 (`f = 0.7473632`, `δ = 0.0005`) of Theorem 1. -/
theorem thm_het_surface_row2 :
    ∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, (7473632 / 10000000 - 5 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (7473632 / 10000000 + 5 / 10000 : ℝ)) →
      let F4_star : ℝ := (2 * (7473632 / 10000000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F)) := by
  have hf : (7473632 / 10000000 : ℝ) = (934204 : ℝ) / 1250000 := by norm_num
  have hd : (5 / 10000 : ℝ) = (625 : ℝ) / 1250000 := by norm_num
  rw [hf, hd]
  exact hetSurface_region_theorem ((934204 : ℝ) / 1250000) ((625 : ℝ) / 1250000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    all_sorted_R2

/-- Unconditional Theorem 1 & Corollary of
`papers/isotropic-zero-error-schmidt/rank-five-four-copy-heterogeneous-surfaces/paper.tex`:
all three heterogeneous product surfaces have exact Schmidt number 5 (with depolarization
down to `1 / 4` on the fourth copy), and `7473632 / 10000000 ≤ F_{4,5}`. -/
theorem thm1_rank_five_four_copy_heterogeneous_surfaces :
    (∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, (74735 / 100000 - 28 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (74735 / 100000 + 28 / 10000 : ℝ)) →
      let F4_star : ℝ := (2 * (74735 / 100000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
    (∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, (74736 / 100000 - 15 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (74736 / 100000 + 15 / 10000 : ℝ)) →
      let F4_star : ℝ := (2 * (74736 / 100000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
    (∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, (7473632 / 10000000 - 5 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (7473632 / 10000000 + 5 / 10000 : ℝ)) →
      let F4_star : ℝ := (2 * (7473632 / 10000000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
    (7473632 / 10000000 : ℝ) ≤
      sSup { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } := by
  have hmem : (7473632 / 10000000 : ℝ) ∈
      { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    have h := (thm_het_surface_row2 (fun _ => 7473632 / 10000000) (fun _ => by norm_num)).2.2 (by norm_num)
    exact h.1
  have hbdd : BddAbove { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } :=
    ⟨1, fun _ hF => hF.2.1⟩
  exact ⟨thm_het_surface_row0, thm_het_surface_row1, thm_het_surface_row2, le_csSup hbdd hmem⟩

end IsotropicZeroErrorSchmidt.FourCopyHetSurfaces
