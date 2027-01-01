import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import ExactFiveSixN5
import ExactFiveSixN6
import FourCopySharper
import FourCopyHetSurfaces
import FullHetBoxN5
import FullHetBoxN6

/-!
# Continuous Heterogeneous Rank-Five Isotropic Thresholds (`rank-five-continuous-heterogeneous`)

Unconditional Lean 4 + Mathlib formalization of **Theorem 1** and **Theorem 2** of
`papers/isotropic-zero-error-schmidt/rank-five-continuous-heterogeneous/paper.tex`:

- **Theorem 1** (`thm1_continuous_het_curves`):
  For `n = 5, 6`, `q ∈ I_n` (`I_5 = [171/250, 87/125]`, `I_6 = [651/1000, 821/1250]`), and
  `F ∈ [1/4, 1]`,
  `SN(ρ(F) ⊗ ρ(q)^{⊗(n-1)}) ≤ 5 ↔ F ≤ 5 / (2^n * q^{n-1})`,
  and `SN = 5` whenever `4 < 2^n * F * q^{n-1} ≤ 5`.

- **Theorem 2** (`thm2_continuous_het_cubes_and_four_copy`):
  - For `n = 5, 6` and `ε_5 = 357/10^7`, `ε_6 = 49/5000000`, on `|F_i - f_n| ≤ ε_n`:
    `SN(⨂_i ρ(F_i)) = 5 ↔ ∏_i (2 F_i) ≤ 5`, and `fw(coherenceKernel) > 5`.
  - For `n = 4` and `f = 747363/10^6`, on `|F_i - f| ≤ 11/10^9`:
    `SN(⨂_i ρ(F_i)) = 5`, and `fw(coherenceKernel) > 5`.
  - The equal 4-copy cutoff satisfies `74736312 / 10^8 ≤ F_{4,5} ≤ 5^{1/4} / 2` with
    `5^{1/4} / 2 - 74736312 / 10^8 < 311271 / 10^9`.
-/

namespace IsotropicZeroErrorSchmidt.ContinuousHetThresholds

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.ExactFiveSixN5
  IsotropicZeroErrorSchmidt.ExactFiveSixN6
  IsotropicZeroErrorSchmidt.FourCopySharper
  IsotropicZeroErrorSchmidt.FourCopyHetSurfaces
  IsotropicZeroErrorSchmidt.FullHetBoxN5
  IsotropicZeroErrorSchmidt.FullHetBoxN6

/-- **Theorem 1** of `papers/isotropic-zero-error-schmidt/rank-five-continuous-heterogeneous`:
exact unrestricted rank-5 threshold curves `F ≤ 5 / (2^n * q^{n-1})` for `ρ(F) ⊗ ρ(q)^{⊗(n-1)}`
throughout `q ∈ I_5 = [171/250, 87/125]` (`n = 5`) and `q ∈ I_6 = [651/1000, 821/1250]` (`n = 6`),
and exact Schmidt number 5 whenever `4 < 2^n * F * q^{n-1} ≤ 5`. -/
theorem thm1_continuous_het_curves :
    (∀ q F : ℝ, (171 / 250 : ℝ) ≤ q → q ≤ (87 / 125 : ℝ) → (1 / 4 : ℝ) ≤ F → F ≤ 1 →
      let Fvec : Fin 5 → ℝ := Fin.cons F (fun _ => q)
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) Fvec) ↔
        F ≤ 5 / ((2 : ℝ) ^ 5 * q ^ 4)) ∧
      ((4 : ℝ) < (2 : ℝ) ^ 5 * F * q ^ 4 → (2 : ℝ) ^ 5 * F * q ^ 4 ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) Fvec) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) Fvec))) ∧
    (∀ q F : ℝ, (651 / 1000 : ℝ) ≤ q → q ≤ (821 / 1250 : ℝ) → (1 / 4 : ℝ) ≤ F → F ≤ 1 →
      let Fvec : Fin 6 → ℝ := Fin.cons F (fun _ => q)
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) Fvec) ↔
        F ≤ 5 / ((2 : ℝ) ^ 6 * q ^ 5)) ∧
      ((4 : ℝ) < (2 : ℝ) ^ 6 * F * q ^ 5 → (2 : ℝ) ^ 6 * F * q ^ 5 ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) Fvec) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) Fvec))) := by
  constructor
  · intro q F hq0 hq1 hF0 hF1
    dsimp only
    let Fvec : Fin 5 → ℝ := Fin.cons F (fun _ => q)
    have hbox : ∀ i : Fin 4, (171 / 250 : ℝ) ≤ Fvec i.succ ∧ Fvec i.succ ≤ (87 / 125 : ℝ) := by
      intro i; simpa [Fvec] using And.intro hq0 hq1
    have h5 := thm_full_het_box_n5.2.1 Fvec hbox (by simpa [Fvec] using hF0) (by simpa [Fvec] using hF1)
    have hprod4 : ∏ i : Fin 4, (2 * Fvec i.succ) = (2 * q) ^ 4 := by
      simp [Fvec, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod5 : ∏ i : Fin 5, (2 * Fvec i) = (2 : ℝ) ^ 5 * F * q ^ 4 := by
      rw [Fin.prod_univ_succ, hprod4]; simp only [Fvec, Fin.cons_zero]; ring
    have hden5 : 2 * ∏ i : Fin 4, (2 * Fvec i.succ) = (2 : ℝ) ^ 5 * q ^ 4 := by
      rw [hprod4]; ring
    rw [hden5, hprod5] at h5
    simpa [Fvec] using h5
  · intro q F hq0 hq1 hF0 hF1
    dsimp only
    let Fvec : Fin 6 → ℝ := Fin.cons F (fun _ => q)
    have hbox : ∀ i : Fin 5, (651 / 1000 : ℝ) ≤ Fvec i.succ ∧ Fvec i.succ ≤ (821 / 1250 : ℝ) := by
      intro i; simpa [Fvec] using And.intro hq0 hq1
    have h6 := thm_full_het_box_n6.2.1 Fvec hbox (by simpa [Fvec] using hF0) (by simpa [Fvec] using hF1)
    have hprod5 : ∏ i : Fin 5, (2 * Fvec i.succ) = (2 * q) ^ 5 := by
      simp [Fvec, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod6 : ∏ i : Fin 6, (2 * Fvec i) = (2 : ℝ) ^ 6 * F * q ^ 5 := by
      rw [Fin.prod_univ_succ, hprod5]; simp only [Fvec, Fin.cons_zero]; ring
    have hden6 : 2 * ∏ i : Fin 5, (2 * Fvec i.succ) = (2 : ℝ) ^ 6 * q ^ 5 := by
      rw [hprod5]; ring
    rw [hden6, hprod6] at h6
    simpa [Fvec] using h6

/-- **Theorem 2** of `papers/isotropic-zero-error-schmidt/rank-five-continuous-heterogeneous`:
- `n = 5`: on `|F_i - f_5| ≤ 357/10^7`, `SN = 5 ↔ ∏ (2 F_i) ≤ 5` and `fw(coherenceKernel) > 5`.
- `n = 6`: on `|F_i - f_6| ≤ 49/5000000`, `SN = 5 ↔ ∏ (2 F_i) ≤ 5` and `fw(coherenceKernel) > 5`.
- `n = 4`: on `|F_i - 747363/10^6| ≤ 11/10^9`, `SN = 5` and `fw(coherenceKernel) > 5`,
  together with `74736312 / 10^8 ≤ F_{4,5} ≤ 5^{1/4} / 2` and
  `5^{1/4} / 2 - 74736312 / 10^8 < 311271 / 10^9`. -/
theorem thm2_continuous_het_cubes_and_four_copy :
    (∀ F : Fin 5 → ℝ, (∀ i : Fin 5, |F i - f5_exact| ≤ (357 / 10000000 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F)) ↔
        ∏ i : Fin 5, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2) (fun i => 2 * F i - 1))) ∧
    (∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - f6_exact| ≤ (49 / 5000000 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F)) ↔
        ∏ i : Fin 6, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun i => 2 * F i - 1))) ∧
    (∀ F : Fin 4 → ℝ, (∀ i : Fin 4, |F i - (747363 / 1000000 : ℝ)| ≤ (11 / 1000000000 : ℝ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 4 => 2) (fun i => 2 * F i - 1))) ∧
    (74736312 / 100000000 : ℝ) ≤
      sSup { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } ∧
    sSup { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } ≤
      (5 : ℝ) ^ ((1 : ℝ) / 4) / 2 ∧
    (5 : ℝ) ^ ((1 : ℝ) / 4) / 2 - (74736312 / 100000000 : ℝ) < (311271 / 1000000000 : ℝ) := by
  have h5_cube : ∀ F : Fin 5 → ℝ, (∀ i : Fin 5, |F i - f5_exact| ≤ (357 / 10000000 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F)) ↔
        ∏ i : Fin 5, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2) (fun i => 2 * F i - 1)) := by
    intro F hF
    have hInBox : ∀ i : Fin 5, (171 / 250 : ℝ) ≤ F i ∧ F i ≤ (87 / 125 : ℝ) :=
      thm_full_het_box_n5.2.2.2 F (fun i => le_trans (hF i) (by norm_num))
    refine ⟨thm_full_het_box_n5.2.2.1 F hInBox, ?_⟩
    have h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2)
        (fun _ => (2 * (6896791071 / 10000000000 : ℝ) - 1))) :=
      coherenceKernel_fw_gt_five_of_parity (n := 5) (2 * (6896791071 / 10000000000 : ℝ) - 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hf5_lb : (6896791071 / 10000000000 + 357 / 10000000 : ℝ) < f5_exact := by
      by_contra hle; push Not at hle
      have hpow := pow_le_pow_left₀ (by unfold f5_exact; positivity) (show 2 * f5_exact ≤ 2 * (6896791071 / 10000000000 + 357 / 10000000 : ℝ) by linarith) 5
      rw [f5_exact_pow] at hpow
      norm_num at hpow
    intro hfw
    apply h_fw_old
    exact coherenceKernel_dephasing_mono_fw
      (fun _ => (2 * (6896791071 / 10000000000 : ℝ) - 1))
      (fun i => 2 * F i - 1)
      (fun _ => by norm_num)
      (fun i => by have hi := (abs_le.mp (hF i)).1; linarith)
      hfw
  have h6_cube : ∀ F : Fin 6 → ℝ, (∀ i : Fin 6, |F i - f6_exact| ≤ (49 / 5000000 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 6 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 6 => 2) F)) ↔
        ∏ i : Fin 6, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2) (fun i => 2 * F i - 1)) := by
    intro F hF
    have hInBox : ∀ i : Fin 6, (651 / 1000 : ℝ) ≤ F i ∧ F i ≤ (821 / 1250 : ℝ) :=
      thm_full_het_box_n6.2.2.2 F (fun i => le_trans (hF i) (by norm_num))
    refine ⟨thm_full_het_box_n6.2.2.1 F hInBox, ?_⟩
    have h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 6 => 2)
        (fun _ => (2 * (6538152260 / 10000000000 : ℝ) - 1))) :=
      coherenceKernel_fw_gt_five_of_parity (n := 6) (2 * (6538152260 / 10000000000 : ℝ) - 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hf6_lb : (6538152260 / 10000000000 + 49 / 5000000 : ℝ) < f6_exact := by
      by_contra hle; push Not at hle
      have hpow := pow_le_pow_left₀ (by unfold f6_exact; positivity) (show 2 * f6_exact ≤ 2 * (6538152260 / 10000000000 + 49 / 5000000 : ℝ) by linarith) 6
      rw [f6_exact_pow] at hpow
      norm_num at hpow
    intro hfw
    apply h_fw_old
    exact coherenceKernel_dephasing_mono_fw
      (fun _ => (2 * (6538152260 / 10000000000 : ℝ) - 1))
      (fun i => 2 * F i - 1)
      (fun _ => by norm_num)
      (fun i => by have hi := (abs_le.mp (hF i)).1; linarith)
      hfw
  have h4_cube : ∀ F : Fin 4 → ℝ, (∀ i : Fin 4, |F i - (747363 / 1000000 : ℝ)| ≤ (11 / 1000000000 : ℝ)) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 4 => 2) (fun i => 2 * F i - 1)) := by
    intro F hF
    have hFi : ∀ i : Fin 4, (747363 / 1000000 - 11 / 1000000000 : ℝ) ≤ F i ∧
        F i ≤ (747363 / 1000000 + 11 / 1000000000 : ℝ) := fun i => by
      have hi := abs_le.mp (hF i); exact ⟨by linarith, by linarith⟩
    have hbox3 : ∀ i : Fin 3, (7473632 / 10000000 - 5 / 10000 : ℝ) ≤ F i.castSucc ∧
        F i.castSucc ≤ (7473632 / 10000000 + 5 / 10000 : ℝ) := fun i => by
      have hi := hFi i.castSucc; exact ⟨by linarith, by linarith⟩
    have hrow := thm_het_surface_row2 F hbox3
    have hF3_le : F 3 ≤ (2 * (7473632 / 10000000 : ℝ)) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2)) := by
      have h0 := hFi 0; have h1 := hFi 1; have h2 := hFi 2; have h3 := hFi 3
      have hden_pos : (0 : ℝ) < 2 * (2 * F 0) * (2 * F 1) * (2 * F 2) := by
        have hp0 : (0 : ℝ) < 2 * F 0 := by linarith
        have hp1 : (0 : ℝ) < 2 * F 1 := by linarith
        have hp2 : (0 : ℝ) < 2 * F 2 := by linarith
        positivity
      rw [le_div_iff₀ hden_pos]
      have hprod_ub : F 3 * (2 * (2 * F 0) * (2 * F 1) * (2 * F 2)) ≤
          (2 * (747363 / 1000000 + 11 / 1000000000 : ℝ)) ^ 4 := by
        have hb0 : 2 * F 0 ≤ 2 * (747363 / 1000000 + 11 / 1000000000 : ℝ) := by linarith
        have hb1 : 2 * F 1 ≤ 2 * (747363 / 1000000 + 11 / 1000000000 : ℝ) := by linarith
        have hb2 : 2 * F 2 ≤ 2 * (747363 / 1000000 + 11 / 1000000000 : ℝ) := by linarith
        have hb3 : 2 * F 3 ≤ 2 * (747363 / 1000000 + 11 / 1000000000 : ℝ) := by linarith
        have hmul01 : (2 * F 0) * (2 * F 1) ≤ (2 * (747363 / 1000000 + 11 / 1000000000 : ℝ)) ^ 2 := by
          nlinarith
        have hmul23 : (2 * F 2) * (2 * F 3) ≤ (2 * (747363 / 1000000 + 11 / 1000000000 : ℝ)) ^ 2 := by
          nlinarith
        have hnn01 : (0 : ℝ) ≤ (2 * F 0) * (2 * F 1) := by nlinarith
        have hnn23 : (0 : ℝ) ≤ (2 * F 2) * (2 * F 3) := by nlinarith
        nlinarith
      have hnum_lt : (2 * (747363 / 1000000 + 11 / 1000000000 : ℝ)) ^ 4 ≤ (2 * (7473632 / 10000000 : ℝ)) ^ 4 := by
        norm_num
      linarith
    have hgt4 : (4 : ℝ) < ∏ i : Fin 4, (2 * F i) := by
      rw [Fin.prod_univ_four]
      have hl0 : 2 * (747363 / 1000000 - 11 / 1000000000 : ℝ) ≤ 2 * F 0 := by linarith [(hFi 0).1]
      have hl1 : 2 * (747363 / 1000000 - 11 / 1000000000 : ℝ) ≤ 2 * F 1 := by linarith [(hFi 1).1]
      have hl2 : 2 * (747363 / 1000000 - 11 / 1000000000 : ℝ) ≤ 2 * F 2 := by linarith [(hFi 2).1]
      have hl3 : 2 * (747363 / 1000000 - 11 / 1000000000 : ℝ) ≤ 2 * F 3 := by linarith [(hFi 3).1]
      have hmul01 : (2 * (747363 / 1000000 - 11 / 1000000000 : ℝ)) ^ 2 ≤ (2 * F 0) * (2 * F 1) := by
        nlinarith
      have hmul23 : (2 * (747363 / 1000000 - 11 / 1000000000 : ℝ)) ^ 2 ≤ (2 * F 2) * (2 * F 3) := by
        nlinarith
      have hprod_lb : (2 * (747363 / 1000000 - 11 / 1000000000 : ℝ)) ^ 4 ≤
          ((2 * F 0) * (2 * F 1)) * ((2 * F 2) * (2 * F 3)) := by
        nlinarith
      have h4lt : (4 : ℝ) < (2 * (747363 / 1000000 - 11 / 1000000000 : ℝ)) ^ 4 := by norm_num
      linarith [hprod_lb, show ((2 * F 0) * (2 * F 1)) * ((2 * F 2) * (2 * F 3)) =
        (2 * F 0) * (2 * F 1) * (2 * F 2) * (2 * F 3) by ring]
    have hsn := hrow.2.1 (by linarith [(hFi 3).1]) hF3_le
    refine ⟨hsn.1, hsn.2 hgt4, ?_⟩
    have h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 4 => 2)
        (fun _ => (2 * (7466605390 / 10000000000 : ℝ) - 1))) :=
      coherenceKernel_fw_gt_five_of_parity (n := 4) (2 * (7466605390 / 10000000000 : ℝ) - 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro hfw
    apply h_fw_old
    exact coherenceKernel_dephasing_mono_fw
      (fun _ => (2 * (7466605390 / 10000000000 : ℝ) - 1))
      (fun i => 2 * F i - 1)
      (fun _ => by norm_num)
      (fun i => by linarith [(hFi i).1])
      hfw
  have h4_lo : (74736312 / 100000000 : ℝ) ≤
      sSup { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } :=
    le_trans (by norm_num) thm1_rank_five_four_copy_heterogeneous_surfaces.2.2.2
  have h4_hi : sSup { F : ℝ | 0 ≤ F ∧ F ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (fun _ => F)) } ≤
      (5 : ℝ) ^ ((1 : ℝ) / 4) / 2 :=
    thm1_rank_five_four_copy_sharper.2.2.1
  have h4_gap : (5 : ℝ) ^ ((1 : ℝ) / 4) / 2 - (74736312 / 100000000 : ℝ) < (311271 / 1000000000 : ℝ) := by
    by_contra hge
    rw [not_lt] at hge
    have hle : (2 * (74736312 / 100000000 + 311271 / 1000000000 : ℝ)) ≤
        2 * ((5 : ℝ) ^ ((1 : ℝ) / 4) / 2) := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num) hle 4
    rw [f45_upper_pow] at hpow
    norm_num at hpow
  exact ⟨h5_cube, h6_cube, h4_cube, h4_lo, h4_hi, h4_gap⟩

end IsotropicZeroErrorSchmidt.ContinuousHetThresholds
