import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import ExactFiveSixCore
import ExactFiveSixN5
import ExactFiveSixN6
import FullHetBoxCore
import FullHetBoxN5
import FullHetBoxN6Data
import FullHetBoxN6Cert0
import FullHetBoxN6Cert1
import FullHetBoxN6Cert2

/-!
# Full Heterogeneous Rank-5 Box Certification for `n = 6` & Unified Theorem 1

Unconditional Lean 4 + Mathlib proof of Theorem 1 (`n = 6` and unified `n = 5, 6`) of
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`.
-/

namespace IsotropicZeroErrorSchmidt.FullHetBoxN6

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.ExactFiveSixCore
  IsotropicZeroErrorSchmidt.ExactFiveSixN6
  IsotropicZeroErrorSchmidt.FullHetBoxCore

private lemma all_sorted_n6 : ∀ js : Fin 5 → Fin 3, Monotone js →
    HasProjMix (bTarget (((3255 : ℤ) : ℝ) / ((5000 : ℤ) : ℝ)) (((3284 : ℤ) : ℝ) / ((5000 : ℤ) : ℝ)) js) := by
  intro js hmono
  have h01 : js 0 ≤ js 1 := hmono (by decide)
  have h12 : js 1 ≤ js 2 := hmono (by decide)
  have h23 : js 2 ≤ js 3 := hmono (by decide)
  have h34 : js 3 ≤ js 4 := hmono (by decide)
  have hjs : js = mkJs5 (js 0) (js 1) (js 2) (js 3) (js 4) := by
    ext i; fin_cases i <;> rfl
  rw [hjs]
  generalize js 0 = a0 at h01 ⊢
  generalize js 1 = a1 at h01 h12 ⊢
  generalize js 2 = a2 at h12 h23 ⊢
  generalize js 3 = a3 at h23 h34 ⊢
  generalize js 4 = a4 at h34 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4
  · exact cert6_0
  · exact cert6_1
  · exact cert6_2
  · exact absurd h34 (by decide)
  · exact cert6_3
  · exact cert6_4
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_5
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_6
  · exact cert6_7
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_8
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_9
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_10
  · exact cert6_11
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_12
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_13
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_14
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_15
  · exact cert6_16
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_17
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_18
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_19
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h34 (by decide)
  · exact absurd h34 (by decide)
  · exact cert6_20

/-- Unconditional Theorem 1 (`n = 6`) of
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`:
exact rank-5 Bell-surface threshold across the full 5D box `I_6^5` (`I_6 = [651/1000, 821/1250]`),
full 6D box `I_6^6`, and `l_∞` cube of radius `7/2500` around `f_6 = 5^{1/6} / 2`. -/
theorem thm_full_het_box_n6 :
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 5, (651 / 1000 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (821 / 1250 : ℝ)) →
      (1 / 4 : ℝ) < 5 / (2 * ∏ i : Fin 5, (2 * F i.succ)) ∧
      5 / (2 * ∏ i : Fin 5, (2 * F i.succ)) < 1) ∧
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 5, (651 / 1000 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (821 / 1250 : ℝ)) →
      (1 / 4 : ℝ) ≤ F 0 → F 0 ≤ 1 →
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin 5, (2 * F i.succ))) ∧
      ((4 : ℝ) < ∏ i : Fin 6, (2 * F i) →
        ∏ i : Fin 6, (2 * F i) ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F))) ∧
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 6, (651 / 1000 : ℝ) ≤ F i ∧ F i ≤ (821 / 1250 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F)) ↔
        ∏ i : Fin 6, (2 * F i) ≤ 5)) ∧
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 6, |F i - f6_exact| ≤ (7 / 2500 : ℝ)) →
      ∀ i : Fin 6, (651 / 1000 : ℝ) ≤ F i ∧ F i ≤ (821 / 1250 : ℝ)) := by
  have hlo : (651 / 1000 : ℝ) = ((3255 : ℤ) : ℝ) / ((5000 : ℤ) : ℝ) := by norm_num
  have hhi : (821 / 1250 : ℝ) = ((3284 : ℤ) : ℝ) / ((5000 : ℤ) : ℝ) := by norm_num
  rw [hlo, hhi]
  exact fullHetBox_theorem (((3255 : ℤ) : ℝ) / ((5000 : ℤ) : ℝ)) (((3284 : ℤ) : ℝ) / ((5000 : ℤ) : ℝ))
    (7 / 2500 : ℝ) f6_exact
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    f6_exact_pow (by unfold f6_exact; positivity)
    all_sorted_n6

/-- Unified Theorem 1 of `papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`:
simultaneous full-box rank-5 Bell-threshold surfaces, full `I_n^n` boxes, and `l_∞` cubes
(radii `29/5000` and `7/2500`) for `n = 5` and `n = 6`. -/
theorem thm1_rank_five_full_heterogeneous_boxes :
    ((∀ F : Fin 5 → ℝ,
      (∀ i : Fin 4, (171 / 250 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (87 / 125 : ℝ)) →
      (1 / 4 : ℝ) < 5 / (2 * ∏ i : Fin 4, (2 * F i.succ)) ∧
      5 / (2 * ∏ i : Fin 4, (2 * F i.succ)) < 1) ∧
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 4, (171 / 250 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (87 / 125 : ℝ)) →
      (1 / 4 : ℝ) ≤ F 0 → F 0 ≤ 1 →
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin 4, (2 * F i.succ))) ∧
      ((4 : ℝ) < ∏ i : Fin 5, (2 * F i) →
        ∏ i : Fin 5, (2 * F i) ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F))) ∧
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 5, (171 / 250 : ℝ) ≤ F i ∧ F i ≤ (87 / 125 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F)) ↔
        ∏ i : Fin 5, (2 * F i) ≤ 5)) ∧
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 5, |F i - IsotropicZeroErrorSchmidt.ExactFiveSixN5.f5_exact| ≤ (29 / 5000 : ℝ)) →
      ∀ i : Fin 5, (171 / 250 : ℝ) ≤ F i ∧ F i ≤ (87 / 125 : ℝ))) ∧
    ((∀ F : Fin 6 → ℝ,
      (∀ i : Fin 5, (651 / 1000 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (821 / 1250 : ℝ)) →
      (1 / 4 : ℝ) < 5 / (2 * ∏ i : Fin 5, (2 * F i.succ)) ∧
      5 / (2 * ∏ i : Fin 5, (2 * F i.succ)) < 1) ∧
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 5, (651 / 1000 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (821 / 1250 : ℝ)) →
      (1 / 4 : ℝ) ≤ F 0 → F 0 ≤ 1 →
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin 5, (2 * F i.succ))) ∧
      ((4 : ℝ) < ∏ i : Fin 6, (2 * F i) →
        ∏ i : Fin 6, (2 * F i) ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F))) ∧
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 6, (651 / 1000 : ℝ) ≤ F i ∧ F i ≤ (821 / 1250 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F)) ↔
        ∏ i : Fin 6, (2 * F i) ≤ 5)) ∧
    (∀ F : Fin 6 → ℝ,
      (∀ i : Fin 6, |F i - f6_exact| ≤ (7 / 2500 : ℝ)) →
      ∀ i : Fin 6, (651 / 1000 : ℝ) ≤ F i ∧ F i ≤ (821 / 1250 : ℝ))) :=
  And.intro IsotropicZeroErrorSchmidt.FullHetBoxN5.thm_full_het_box_n5 thm_full_het_box_n6

end IsotropicZeroErrorSchmidt.FullHetBoxN6
