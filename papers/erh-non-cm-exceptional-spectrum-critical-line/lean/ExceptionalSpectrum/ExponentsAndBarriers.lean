/-
  ExceptionalSpectrum/ExponentsAndBarriers.lean
  Exact rational spectral exponent algebra for Stage 1 (Pascadi 2026,
  ν < 25/114), Stage 2 (Deshouillers–Iwaniec 1982 Thm 7, ν < 25/107),
  gap closures to GRC (1/4), Case 1 / Case 2 dominance, D- and θ_m-monotonicity,
  Selberg zero-density boost (+21/107), and Gelbart–Jacquet fourth-moment
  Euler-product abscissa (15/16 < 1).
  Pure Lean 4.33.1, zero external dependencies.
-/

import ExceptionalSpectrum.RatArith

namespace ExceptionalSpectrum

open Q

/-- Kim–Sarnak exponent `θ_KS = 7 / 64`. -/
def thetaKS : Q := mkQ 7 64

/-- Generalized Ramanujan Conjecture mollifier-length limit `ν_GRC = 1 / 4`. -/
def nuGRC : Q := mkQ 1 4

/-- Andersen–Thorner barrier `ν_AT(θ) = 1/4 - θ/2`. -/
def nuAT (θ : Q) : Q := mkQ 1 4 - θ / 2

/-- Stage 1 (Pascadi 2026 fixed-level) barrier `ν_S1(θ) = (1 - 2θ) / (4(1 - θ))`. -/
def nuStage1 (θ : Q) : Q := (1 - 2 * θ) / (4 * (1 - θ))

/-- Stage 2 (Deshouillers–Iwaniec 1982 Thm 7 level-averaged) barrier `ν_S2(θ) = (1 - 2θ) / (4 - 6θ)`. -/
def nuStage2 (θ : Q) : Q := (1 - 2 * θ) / (4 - 6 * θ)

/-- Case 2 (`H_0^{1/2}`-term / `H_0 > Q^2`) barrier `ν_Case2(θ) = (1 - 2θ) / 3`. -/
def nuCase2 (θ : Q) : Q := (1 - 2 * θ) / 3

/-- Refined Case 2 barrier `ν_Case2'(θ) = (1 - 2θ) / (3 - 2θ)`. -/
def nuCase2Refined (θ : Q) : Q := (1 - 2 * θ) / (3 - 2 * θ)

/-- Exact Kim–Sarnak specializations (`θ = 7/64`). -/
theorem nuAT_KS_eq : nuAT thetaKS ≈ mkQ 25 128 := by decide
theorem nuStage1_KS_eq : nuStage1 thetaKS ≈ mkQ 25 114 := by decide
theorem nuStage2_KS_eq : nuStage2 thetaKS ≈ mkQ 25 107 := by decide
theorem nuCase2_KS_eq : nuCase2 thetaKS ≈ mkQ 25 96 := by decide
theorem nuCase2Refined_KS_eq : nuCase2Refined thetaKS ≈ mkQ 25 89 := by decide

/-- Strict hierarchy at Kim–Sarnak `θ = 7/64`:
    `0 < 25/128 < 25/114 < 25/107 < 1/4 < 25/96 < 25/89`. -/
theorem barrier_hierarchy_KS :
    (0 : Q) < nuAT thetaKS ∧
    nuAT thetaKS < nuStage1 thetaKS ∧
    nuStage1 thetaKS < nuStage2 thetaKS ∧
    nuStage2 thetaKS < nuGRC ∧
    nuGRC < nuCase2 thetaKS ∧
    nuCase2 thetaKS < nuCase2Refined thetaKS := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact gap between Andersen–Thorner and GRC at `θ = 7/64`: `1/4 - 25/128 = 7/128`. -/
theorem gap_AT_GRC_KS : nuGRC - nuAT thetaKS ≈ mkQ 7 128 := by decide

/-- Exact Stage 1 gap closure: `(25/114 - 25/128) / (7/128) = 25/57` (`> 43.85%`). -/
theorem stage1_gap_closure_KS :
    (nuStage1 thetaKS - nuAT thetaKS) / (nuGRC - nuAT thetaKS) ≈ mkQ 25 57 := by decide

theorem stage1_gap_closure_KS_gt :
    mkQ 4385 10000 < (nuStage1 thetaKS - nuAT thetaKS) / (nuGRC - nuAT thetaKS) := by decide

/-- Exact Stage 2 gap closure: `(25/107 - 25/128) / (7/128) = 75/107` (`> 70.09%`). -/
theorem stage2_gap_closure_KS :
    (nuStage2 thetaKS - nuAT thetaKS) / (nuGRC - nuAT thetaKS) ≈ mkQ 75 107 := by decide

theorem stage2_gap_closure_KS_gt :
    mkQ 7009 10000 < (nuStage2 thetaKS - nuAT thetaKS) / (nuGRC - nuAT thetaKS) := by decide

/-- Remaining gap from Stage 2 to GRC: `(1/4 - 25/107) / (7/128) = 32/107`. -/
theorem stage2_remaining_gap_KS :
    (nuGRC - nuStage2 thetaKS) / (nuGRC - nuAT thetaKS) ≈ mkQ 32 107 := by decide

/-- Exact Selberg zero-density relative exponent boost (Theorem D):
    `(25/107) / (25/128) - 1 = 21/107` (`> 19.626%`). -/
theorem selberg_zd_relative_boost_KS :
    nuStage2 thetaKS / nuAT thetaKS - 1 ≈ mkQ 21 107 := by decide

theorem selberg_zd_relative_boost_KS_gt :
    mkQ 19626 100000 < nuStage2 thetaKS / nuAT thetaKS - 1 := by decide

/-- Helper positivity lemmas for parametric denominators when `θ < 1/2`. -/
theorem four_sub_six_theta_pos {θ : Q} (hθ : θ < mkQ 1 2) : (0 : Q) < 4 - 6 * θ := by
  change θ.num * 2 < 1 * θ.den at hθ
  change (0 : Int) * (1 * (1 * θ.den)) < (4 * (1 * θ.den) - 6 * θ.num * 1) * 1
  have hd := θ.den_pos
  omega

theorem four_mul_one_sub_theta_pos {θ : Q} (hθ : θ < mkQ 1 2) : (0 : Q) < 4 * (1 - θ) := by
  change θ.num * 2 < 1 * θ.den at hθ
  change (0 : Int) * (1 * (1 * θ.den)) < (4 * (1 * θ.den - θ.num * 1)) * 1
  have hd := θ.den_pos
  omega

theorem one_sub_two_theta_pos {θ : Q} (hθ : θ < mkQ 1 2) : (0 : Q) < 1 - 2 * θ := by
  change θ.num * 2 < 1 * θ.den at hθ
  change (0 : Int) * (1 * (1 * θ.den)) < (1 * (1 * θ.den) - 2 * θ.num * 1) * 1
  have hd := θ.den_pos
  omega

/-- Parametric strict hierarchy for ALL `0 < θ < 1/4`:
    `ν_AT(θ) < ν_S1(θ) < ν_S2(θ) < 1/4`. -/
theorem parametric_barrier_hierarchy {θ : Q} (h0 : (0 : Q) < θ) (h1 : θ < mkQ 1 4) :
    nuAT θ < nuStage1 θ ∧ nuStage1 θ < nuStage2 θ ∧ nuStage2 θ < nuGRC := by
  have hhalf : θ < mkQ 1 2 := lt_trans h1 (by decide)
  have hden1 : (0 : Q) < 4 * (1 - θ) := four_mul_one_sub_theta_pos hhalf
  have hden2 : (0 : Q) < 4 - 6 * θ := four_sub_six_theta_pos hhalf
  have hθn : 0 < θ.num := num_pos_of_pos h0
  have hθd : 0 < θ.den := θ.den_pos
  have hθlt : 4 * θ.num < θ.den := by change θ.num * 4 < 1 * θ.den at h1; omega
  refine ⟨?_, ?_, ?_⟩
  · -- `nuAT θ < nuStage1 θ`
    unfold nuAT nuStage1
    rw [lt_div_iff hden1]
    change ((1 * (θ.den * 2) - θ.num * 1 * 4) * (4 * (1 * θ.den - θ.num * 1))) * (1 * (1 * θ.den)) <
           (1 * (1 * θ.den) - 2 * θ.num * 1) * ((4 * (θ.den * 2)) * (1 * (1 * θ.den)))
    have hdiff : 0 < 8 * θ.num * (θ.den - 2 * θ.num) * θ.den :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hθn) (by omega)) hθd
    have hid :
        (1 * (1 * θ.den) - 2 * θ.num * 1) * ((4 * (θ.den * 2)) * (1 * (1 * θ.den))) -
        ((1 * (θ.den * 2) - θ.num * 1 * 4) * (4 * (1 * θ.den - θ.num * 1))) * (1 * (1 * θ.den)) =
        8 * θ.num * (θ.den - 2 * θ.num) * θ.den := by grind
    omega
  · -- `nuStage1 θ < nuStage2 θ`
    unfold nuStage1 nuStage2
    rw [lt_div_iff hden2]
    have hcomm : (1 - 2 * θ) / (4 * (1 - θ)) * (4 - 6 * θ) < 1 - 2 * θ := by
      have hmul : (1 - 2 * θ) / (4 * (1 - θ)) * (4 - 6 * θ) ≈
                  ((1 - 2 * θ) * (4 - 6 * θ)) / (4 * (1 - θ)) := by
        apply eqv_symm
        rw [div_eqv_iff hden1]
        have h1' : (1 - 2 * θ) / (4 * (1 - θ)) * (4 - 6 * θ) * (4 * (1 - θ)) ≈
                   ((1 - 2 * θ) / (4 * (1 - θ)) * (4 * (1 - θ))) * (4 - 6 * θ) :=
          eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_eqv_mul (eqv_refl _) (mul_comm _ _)) (eqv_symm (mul_assoc _ _ _)))
        have hcancel : (1 - 2 * θ) / (4 * (1 - θ)) * (4 * (1 - θ)) ≈ 1 - 2 * θ := by
          have := (div_eqv_iff hden1 (a := 1 - 2 * θ) (b := (1 - 2 * θ) / (4 * (1 - θ)))).mp (eqv_refl _)
          exact eqv_symm this
        exact eqv_trans (eqv_symm (mul_eqv_mul hcancel (eqv_refl _))) (eqv_symm h1')
      apply lt_of_le_of_lt (le_of_eqv hmul)
      rw [div_lt_iff hden1]
      change (1 * (1 * θ.den) - 2 * θ.num * 1) * (4 * (1 * θ.den) - 6 * θ.num * 1) *
             (1 * (1 * θ.den) * (1 * (1 * θ.den))) <
             (1 * (1 * θ.den) - 2 * θ.num * 1) * (4 * (1 * θ.den - θ.num * 1)) *
             (1 * (1 * θ.den) * (1 * (1 * θ.den)))
      have hdiff : 0 < 2 * θ.num * (θ.den - 2 * θ.num) * (θ.den * θ.den) :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hθn) (by omega)) (Int.mul_pos hθd hθd)
      have hid :
          (1 * (1 * θ.den) - 2 * θ.num * 1) * (4 * (1 * θ.den - θ.num * 1)) *
          (1 * (1 * θ.den) * (1 * (1 * θ.den))) -
          (1 * (1 * θ.den) - 2 * θ.num * 1) * (4 * (1 * θ.den) - 6 * θ.num * 1) *
          (1 * (1 * θ.den) * (1 * (1 * θ.den))) =
          2 * θ.num * (θ.den - 2 * θ.num) * (θ.den * θ.den) := by grind
      omega
    exact hcomm
  · -- `nuStage2 θ < nuGRC`
    unfold nuStage2 nuGRC
    rw [div_lt_iff hden2]
    change (1 * (1 * θ.den) - 2 * θ.num * 1) * (4 * (1 * (1 * θ.den))) <
           (1 * (4 * (1 * θ.den) - 6 * θ.num * 1)) * (1 * (1 * θ.den))
    have hdiff : 0 < 2 * θ.num * θ.den := Int.mul_pos (Int.mul_pos (by omega) hθn) hθd
    have hid :
        (1 * (4 * (1 * θ.den) - 6 * θ.num * 1)) * (1 * (1 * θ.den)) -
        (1 * (1 * θ.den) - 2 * θ.num * 1) * (4 * (1 * (1 * θ.den))) =
        2 * θ.num * θ.den := by grind
    omega

/-! ### Stage 1 and Stage 2 Master Spectral Exponents (Theorems A & B) -/

/-- Stage 1 summed off-diagonal exponent: `E_S1(θ, ν) = 1/2 + θ + 2(1 - θ)ν`. -/
def expStage1 (θ ν : Q) : Q := mkQ 1 2 + θ + 2 * (1 - θ) * ν

/-- Exact Stage 1 threshold equivalence: for all `0 ≤ θ < 1/2`,
    `E_S1(θ, ν) < 1 ↔ ν < ν_S1(θ) = (1 - 2θ) / (4(1 - θ))`. -/
theorem stage1_exponent_threshold {θ ν : Q} (hθ : θ < mkQ 1 2) :
    expStage1 θ ν < 1 ↔ ν < nuStage1 θ := by
  have hden : (0 : Q) < 4 * (1 - θ) := four_mul_one_sub_theta_pos hθ
  unfold expStage1 nuStage1
  rw [lt_div_iff hden]
  change ((1 * θ.den + θ.num * 2) * (1 * (1 * θ.den) * ν.den) +
          2 * (1 * θ.den - θ.num * 1) * ν.num * (2 * θ.den)) * 1 <
         1 * (2 * θ.den * (1 * (1 * θ.den) * ν.den)) ↔
         ν.num * (4 * (1 * θ.den - θ.num * 1)) * (1 * (1 * θ.den)) <
         (1 * (1 * θ.den) - 2 * θ.num * 1) * (ν.den * (1 * (1 * θ.den)))
  have hid :
      1 * (2 * θ.den * (1 * (1 * θ.den) * ν.den)) -
      ((1 * θ.den + θ.num * 2) * (1 * (1 * θ.den) * ν.den) +
       2 * (1 * θ.den - θ.num * 1) * ν.num * (2 * θ.den)) * 1 =
      (1 * (1 * θ.den) - 2 * θ.num * 1) * (ν.den * (1 * (1 * θ.den))) -
      ν.num * (4 * (1 * θ.den - θ.num * 1)) * (1 * (1 * θ.den)) := by grind
  omega

/-- Stage 2 Case 1 exact `H_0`-exponent cancellation (eq. (5.7)):
    `(1/2 - θ_m) + θ_m = 1/2`. -/
theorem stage2_H0_cancellation (θ_m : Q) :
    (mkQ 1 2 - θ_m) + θ_m ≈ mkQ 1 2 := by
  change ((1 * θ_m.den - θ_m.num * 2) * θ_m.den + θ_m.num * (2 * θ_m.den)) * 2 =
         1 * (2 * θ_m.den * θ_m.den)
  grind

/-- Stage 2 Case 1 `D`-exponent `-(3/2 - 2θ_m)` is strictly negative (`≤ -41/32 < 0`)
    for every `θ_m ≤ 7/64`, so `ℬ_1` is maximized at `D = 1`. -/
def expCase1D (θ_m : Q) : Q := -(mkQ 3 2 - 2 * θ_m)

theorem stage2_case1_D_exp_neg {θ_m : Q} (hθ : θ_m ≤ thetaKS) :
    expCase1D θ_m ≤ mkQ (-41) 32 ∧ expCase1D θ_m < 0 := by
  change θ_m.num * 64 ≤ 7 * θ_m.den at hθ
  have hd := θ_m.den_pos
  refine ⟨?_, ?_⟩
  · change (-(3 * (1 * θ_m.den) - 2 * θ_m.num * 2)) * 32 ≤ (-41) * (2 * (1 * θ_m.den))
    omega
  · change (-(3 * (1 * θ_m.den) - 2 * θ_m.num * 2)) * 1 < 0 * (2 * (1 * θ_m.den))
    omega

/-- Stage 2 Case 1 master exponent at `D = 1, U = V = T^ν`:
    `E_B1(θ_m, ν) = 1/2 + θ_m + (2 - 3θ_m)ν`. -/
def expStage2Case1 (θ_m ν : Q) : Q := mkQ 1 2 + θ_m + (2 - 3 * θ_m) * ν

/-- Exact `θ_m`-monotonicity of `E_B1(θ_m, ν)`:
    for every `ν < 1/3` (hence all `ν ≤ 1/4`), if `θ_1 ≤ θ_2` then
    `E_B1(θ_1, ν) ≤ E_B1(θ_2, ν)` (slope `1 - 3ν > 0`), so maximized at `θ_m = θ`. -/
theorem stage2_case1_theta_monotone {θ1 θ2 ν : Q} (hθ : θ1 ≤ θ2) (hν : ν < mkQ 1 3) :
    expStage2Case1 θ1 ν ≤ expStage2Case1 θ2 ν := by
  have hslope : (0 : Q) < 1 - 3 * ν := by
    change ν.num * 3 < 1 * ν.den at hν
    change (0 : Int) * (1 * (1 * ν.den)) < (1 * (1 * ν.den) - 3 * ν.num * 1) * 1
    have hd := ν.den_pos
    omega
  have hdiff : (0 : Q) ≤ (θ2 - θ1) * (1 - 3 * ν) := by
    have h1 : (0 : Q) ≤ θ2 - θ1 := by
      change θ1.num * θ2.den ≤ θ2.num * θ1.den at hθ
      change (0 : Int) * (θ2.den * θ1.den) ≤ (θ2.num * θ1.den - θ1.num * θ2.den) * 1
      omega
    exact le_trans (le_of_eqv (eqv_symm (zero_mul (1 - 3 * ν))))
      (mul_le_mul_of_nonneg_right h1 (le_of_lt hslope))
  have hid : expStage2Case1 θ2 ν - expStage2Case1 θ1 ν ≈ (θ2 - θ1) * (1 - 3 * ν) := by
    unfold expStage2Case1
    change (((1 * θ2.den + θ2.num * 2) * (1 * (1 * θ2.den) * ν.den) +
             (2 * (1 * θ2.den) - 3 * θ2.num * 1) * ν.num * (2 * θ2.den)) *
            (2 * θ1.den * (1 * (1 * θ1.den) * ν.den)) -
            ((1 * θ1.den + θ1.num * 2) * (1 * (1 * θ1.den) * ν.den) +
             (2 * (1 * θ1.den) - 3 * θ1.num * 1) * ν.num * (2 * θ1.den)) *
            (2 * θ2.den * (1 * (1 * θ2.den) * ν.den))) *
           (θ2.den * θ1.den * (1 * (1 * ν.den))) =
           ((θ2.num * θ1.den - θ1.num * θ2.den) * (1 * (1 * ν.den) - 3 * ν.num * 1)) *
           ((2 * θ2.den * (1 * (1 * θ2.den) * ν.den)) *
            (2 * θ1.den * (1 * (1 * θ1.den) * ν.den)))
    grind
  have hsub : (0 : Q) ≤ expStage2Case1 θ2 ν - expStage2Case1 θ1 ν :=
    le_trans hdiff (le_of_eqv (eqv_symm hid))
  change (0 : Int) * _ ≤
    ((expStage2Case1 θ2 ν).num * (expStage2Case1 θ1 ν).den -
     (expStage2Case1 θ1 ν).num * (expStage2Case1 θ2 ν).den) * 1 at hsub
  show (expStage2Case1 θ1 ν).num * (expStage2Case1 θ2 ν).den ≤
       (expStage2Case1 θ2 ν).num * (expStage2Case1 θ1 ν).den
  omega

/-- Exact Stage 2 threshold equivalence (Theorem B): for all `0 ≤ θ < 1/2`,
    `E_B1(θ, ν) < 1 ↔ ν < ν_S2(θ) = (1 - 2θ) / (4 - 6θ)`. -/
theorem stage2_exponent_threshold {θ ν : Q} (hθ : θ < mkQ 1 2) :
    expStage2Case1 θ ν < 1 ↔ ν < nuStage2 θ := by
  have hden : (0 : Q) < 4 - 6 * θ := four_sub_six_theta_pos hθ
  unfold expStage2Case1 nuStage2
  rw [lt_div_iff hden]
  change ((1 * θ.den + θ.num * 2) * (1 * (1 * θ.den) * ν.den) +
          (2 * (1 * θ.den) - 3 * θ.num * 1) * ν.num * (2 * θ.den)) * 1 <
         1 * (2 * θ.den * (1 * (1 * θ.den) * ν.den)) ↔
         ν.num * (4 * (1 * θ.den) - 6 * θ.num * 1) * (1 * (1 * θ.den)) <
         (1 * (1 * θ.den) - 2 * θ.num * 1) * (ν.den * (1 * (1 * θ.den)))
  have hid :
      1 * (2 * θ.den * (1 * (1 * θ.den) * ν.den)) -
      ((1 * θ.den + θ.num * 2) * (1 * (1 * θ.den) * ν.den) +
       (2 * (1 * θ.den) - 3 * θ.num * 1) * ν.num * (2 * θ.den)) * 1 =
      (1 * (1 * θ.den) - 2 * θ.num * 1) * (ν.den * (1 * (1 * θ.den))) -
      ν.num * (4 * (1 * θ.den) - 6 * θ.num * 1) * (1 * (1 * θ.den)) := by grind
  omega

/-- Stage 2 Case 2 master exponent (`H_0^{1/2}`-term and `H_0 > Q^2`, eq. (5.8)):
    `E_B2(θ, ν) = 1/2 + θ + (3/2)ν`. -/
def expStage2Case2 (θ ν : Q) : Q := mkQ 1 2 + θ + mkQ 3 2 * ν

/-- Exact Case 2 threshold equivalence:
    `E_B2(θ, ν) < 1 ↔ ν < (1 - 2θ) / 3`. -/
theorem stage2_case2_threshold (θ ν : Q) :
    expStage2Case2 θ ν < 1 ↔ ν < nuCase2 θ := by
  have h3 : (0 : Q) < (3 : Q) := by decide
  unfold expStage2Case2 nuCase2
  rw [lt_div_iff h3]
  change ((1 * θ.den + θ.num * 2) * (2 * ν.den) + 3 * ν.num * (2 * θ.den)) * 1 <
         1 * (2 * θ.den * (2 * ν.den)) ↔
         ν.num * 3 * (1 * (1 * θ.den)) < (1 * (1 * θ.den) - 2 * θ.num * 1) * (ν.den * 1)
  have hid :
      1 * (2 * θ.den * (2 * ν.den)) -
      ((1 * θ.den + θ.num * 2) * (2 * ν.den) + 3 * ν.num * (2 * θ.den)) * 1 =
      2 * ((1 * (1 * θ.den) - 2 * θ.num * 1) * (ν.den * 1) -
           ν.num * 3 * (1 * (1 * θ.den))) := by grind
  omega

/-- At Kim–Sarnak `θ = 7/64`, every `ν < 25/107` automatically clears Case 2 (`< 25/96`)
    and even the tempered GRC limit (`1/4`). -/
theorem stage2_nu_clears_case2 {ν : Q} (hν : ν < nuStage2 thetaKS) :
    expStage2Case2 thetaKS ν < 1 := by
  rw [stage2_case2_threshold]
  exact lt_trans hν (lt_trans (by decide : nuStage2 thetaKS < nuGRC) (by decide : nuGRC < nuCase2 thetaKS))

/-- Case 1 vs Case 2 `UV`-exponent dominance for all `θ_m < 1/4`:
    `1 - (3/2)θ_m > 3/4 - (1/2)θ_m`. -/
theorem case1_uv_dominates_case2 {θ_m : Q} (hθ : θ_m < mkQ 1 4) :
    mkQ 3 4 - mkQ 1 2 * θ_m < 1 - mkQ 3 2 * θ_m := by
  change θ_m.num * 4 < 1 * θ_m.den at hθ
  have hd := θ_m.den_pos
  change (3 * (2 * θ_m.den) - 1 * θ_m.num * 4) * (1 * (2 * θ_m.den)) <
         (1 * (2 * θ_m.den) - 3 * θ_m.num * 1) * (4 * (2 * θ_m.den))
  have hdiff : 0 < 4 * θ_m.den * (θ_m.den - 4 * θ_m.num) :=
    Int.mul_pos (Int.mul_pos (by omega) hd) (by omega)
  have hid :
      (1 * (2 * θ_m.den) - 3 * θ_m.num * 1) * (4 * (2 * θ_m.den)) -
      (3 * (2 * θ_m.den) - 1 * θ_m.num * 4) * (1 * (2 * θ_m.den)) =
      4 * θ_m.den * (θ_m.den - 4 * θ_m.num) := by grind
  omega

/-! ### Gelbart–Jacquet Fourth-Moment Euler-Product Abscissa (Lemma 2.3) -/

/-- Critical abscissa `σ_GJ(θ) = 1/2 + 4θ` for absolute convergence of
    `H(s) = D_4(s) / Z(s)` (remainder `O(p^{8θ - 2σ})`). -/
def sigmaGJ (θ : Q) : Q := mkQ 1 2 + 4 * θ

/-- Equivalence `2σ - 8θ > 1 ↔ σ > 1/2 + 4θ`. -/
theorem gelbart_jacquet_abscissa_iff (θ σ : Q) :
    (1 : Q) < 2 * σ - 8 * θ ↔ sigmaGJ θ < σ := by
  unfold sigmaGJ
  change 1 * (1 * σ.den * (1 * θ.den)) <
         (2 * σ.num * (1 * θ.den) - 8 * θ.num * (1 * σ.den)) * 1 ↔
         (1 * (1 * θ.den) + 4 * θ.num * 2) * σ.den < σ.num * (2 * (1 * θ.den))
  have hid :
      (2 * σ.num * (1 * θ.den) - 8 * θ.num * (1 * σ.den)) * 1 -
      1 * (1 * σ.den * (1 * θ.den)) =
      σ.num * (2 * (1 * θ.den)) - (1 * (1 * θ.den) + 4 * θ.num * 2) * σ.den := by grind
  omega

/-- At Kim–Sarnak `θ = 7/64`, `σ_GJ = 15/16 < 1`, and `σ = 31/32` lies strictly
    inside the half-plane of absolute convergence (`2σ - 8θ = 17/16 > 1`). -/
theorem gelbart_jacquet_KS :
    sigmaGJ thetaKS ≈ mkQ 15 16 ∧
    sigmaGJ thetaKS < 1 ∧
    (1 : Q) < 2 * mkQ 31 32 - 8 * thetaKS := by
  refine ⟨by decide, by decide, by decide⟩

end ExceptionalSpectrum
