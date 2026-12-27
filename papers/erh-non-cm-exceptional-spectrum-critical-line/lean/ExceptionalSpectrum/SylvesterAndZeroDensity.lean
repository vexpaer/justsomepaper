/-
  ExceptionalSpectrum/SylvesterAndZeroDensity.lean
  Exact algebraic & certified-interval proofs for:
  - Theorem C(b): Sylvester–Levinson distinct critical-line threshold
    `κ_thresh(R) = 1 - 2/R`, exact identity `1/R - (1 - κ)/2 = (κ - κ_thresh(R))/2`,
    monotonicity in `(R, κ)`, unconditional crossing at both Stage 1 (`κ_f^* > 0.1018%`)
    and Stage 2 (`κ_f^* > 0.35938%`), Paper 4 shortfall (`κ_{P4} < κ_thresh`),
    and `> 70.076%` (`70.08%` rounded) gap closure in `κ_f`;
  - Theorem D: Constructive Gabriel convexity parameter choice `(ν, A)` proving
    that for EVERY `0 < c < 25/107` and `θ = 7/64`, there exist `ν ∈ (c, 25/107)`
    and `A > θ` with `ν * (1 + 2A - 2θ) / (1 + 2A) > c`.
  Pure Lean 4.33.1, zero external dependencies.
-/

import ExceptionalSpectrum.ExponentsAndBarriers

namespace ExceptionalSpectrum

open Q

/-! ### 1. Exact Sylvester–Levinson Threshold Algebra (Theorem C(b)) -/

/-- Sylvester–Levinson threshold `κ_thresh(R) = 1 - 2 / R`. -/
def kappaThresh (R : Q) : Q := 1 - 2 / R

/-- Distinct critical-line zero lower bound `κ^*(R, κ) = 1 / R - (1 - κ) / 2`. -/
def kappaStarLB (R κ : Q) : Q := 1 / R - (1 - κ) / 2

/-- Exact algebraic identity (Section 7.1 & `verification.py` Module 4):
    `1 / R - (1 - κ) / 2 = (κ - (1 - 2 / R)) / 2` for every `R > 0` and `κ : Q`. -/
theorem sylvester_levinson_identity {R : Q} (hR : (0 : Q) < R) (κ : Q) :
    kappaStarLB R κ ≈ (κ - kappaThresh R) / 2 := by
  unfold kappaStarLB kappaThresh
  have h2 : (0 : Q) < (2 : Q) := by decide
  have hRn : R.num > 0 := num_pos_of_pos hR
  have hdivR1 : (1 : Q) / R = ⟨1 * R.den, 1 * R.num, Int.mul_pos (by omega) hRn⟩ := by
    show Q.div 1 R = _; unfold Q.div; rw [dif_pos hRn]; rfl
  have hdivR2 : (2 : Q) / R = ⟨2 * R.den, 1 * R.num, Int.mul_pos (by omega) hRn⟩ := by
    show Q.div 2 R = _; unfold Q.div; rw [dif_pos hRn]; rfl
  rw [hdivR1, hdivR2]
  apply eqv_symm
  rw [div_eqv_iff h2]
  have hdiv2 : (1 - κ) / 2 = ⟨(1 - κ).num * 1, (1 - κ).den * 2, Int.mul_pos (1 - κ).den_pos (by omega)⟩ := by
    show Q.div (1 - κ) 2 = _; unfold Q.div; rw [dif_pos (by decide : (2 : Q).num > 0)]; rfl
  rw [hdiv2]
  change (κ.num * (1 * (1 * R.num)) - (1 * (1 * R.num) - 2 * R.den * 1) * κ.den) *
         ((1 * R.num * (1 * κ.den * 2)) * 1) =
         ((1 * R.den * (1 * κ.den * 2) - (1 * κ.den - κ.num * 1) * 1 * (1 * R.num)) * 2) *
         (κ.den * (1 * (1 * R.num)))
  grind

/-- Positivity threshold equivalence:
    `κ^*(R, κ) > 0 ↔ κ > κ_thresh(R)` for every `R > 0`. -/
theorem sylvester_levinson_pos_iff {R : Q} (hR : (0 : Q) < R) (κ : Q) :
    (0 : Q) < kappaStarLB R κ ↔ kappaThresh R < κ := by
  have hid := sylvester_levinson_identity hR κ
  have h2 : (0 : Q) < (2 : Q) := by decide
  constructor
  · intro hpos
    have h1 : (0 : Q) < (κ - kappaThresh R) / 2 := lt_of_lt_of_le hpos (le_of_eqv hid)
    rw [lt_div_iff h2] at h1
    have h0 : (0 : Q) < κ - kappaThresh R := lt_of_le_of_lt (le_of_eqv (eqv_symm (zero_mul 2))) h1
    change (0 : Int) * _ < (κ.num * (kappaThresh R).den - (kappaThresh R).num * κ.den) * 1 at h0
    show (kappaThresh R).num * κ.den < κ.num * (kappaThresh R).den
    omega
  · intro hgt
    have hsub : (0 : Q) < κ - kappaThresh R := by
      change (kappaThresh R).num * κ.den < κ.num * (kappaThresh R).den at hgt
      change (0 : Int) * _ < (κ.num * (kappaThresh R).den - (kappaThresh R).num * κ.den) * 1
      omega
    have h1 : (0 : Q) < (κ - kappaThresh R) / 2 := by
      rw [lt_div_iff h2]
      exact lt_of_le_of_lt (le_of_eqv (zero_mul 2)) hsub
    exact lt_of_lt_of_le h1 (le_of_eqv (eqv_symm hid))

/-- Monotonicity of `κ^*(R, κ)`: if `0 < R ≤ R_hi` and `κ_lo ≤ κ`, then
    `κ^*(R_hi, κ_lo) ≤ κ^*(R, κ)`. -/
theorem kappaStarLB_monotone {R R_hi κ_lo κ : Q}
    (hR0 : (0 : Q) < R) (hRle : R ≤ R_hi) (hκ : κ_lo ≤ κ) :
    kappaStarLB R_hi κ_lo ≤ kappaStarLB R κ := by
  have hRhi0 : (0 : Q) < R_hi := lt_of_lt_of_le hR0 hRle
  have hRn : R.num > 0 := num_pos_of_pos hR0
  have hRhin : R_hi.num > 0 := num_pos_of_pos hRhi0
  have h1_le : (1 : Q) / R_hi ≤ (1 : Q) / R := by
    have hdiv1 : (1 : Q) / R_hi = ⟨1 * R_hi.den, 1 * R_hi.num, Int.mul_pos (by omega) hRhin⟩ := by
      show Q.div 1 R_hi = _; unfold Q.div; rw [dif_pos hRhin]; rfl
    have hdiv2 : (1 : Q) / R = ⟨1 * R.den, 1 * R.num, Int.mul_pos (by omega) hRn⟩ := by
      show Q.div 1 R = _; unfold Q.div; rw [dif_pos hRn]; rfl
    rw [hdiv1, hdiv2]
    change 1 * R_hi.den * (1 * R.num) ≤ 1 * R.den * (1 * R_hi.num)
    change R.num * R_hi.den ≤ R_hi.num * R.den at hRle
    grind
  have h2_le : -((1 - κ_lo) / 2) ≤ -((1 - κ) / 2) := by
    have hdiv2a : (1 - κ_lo) / 2 =
        ⟨(1 - κ_lo).num * 1, (1 - κ_lo).den * 2, Int.mul_pos (1 - κ_lo).den_pos (by omega)⟩ := by
      show Q.div (1 - κ_lo) 2 = _; unfold Q.div; rw [dif_pos (by decide : (2 : Q).num > 0)]; rfl
    have hdiv2b : (1 - κ) / 2 =
        ⟨(1 - κ).num * 1, (1 - κ).den * 2, Int.mul_pos (1 - κ).den_pos (by omega)⟩ := by
      show Q.div (1 - κ) 2 = _; unfold Q.div; rw [dif_pos (by decide : (2 : Q).num > 0)]; rfl
    rw [hdiv2a, hdiv2b]
    change (-((1 * κ_lo.den - κ_lo.num * 1) * 1)) * (1 * κ.den * 2) ≤
           (-((1 * κ.den - κ.num * 1) * 1)) * (1 * κ_lo.den * 2)
    change κ_lo.num * κ.den ≤ κ.num * κ_lo.den at hκ
    have hid :
        (-((1 * κ.den - κ.num * 1) * 1)) * (1 * κ_lo.den * 2) -
        (-((1 * κ_lo.den - κ_lo.num * 1) * 1)) * (1 * κ.den * 2) =
        2 * (κ.num * κ_lo.den - κ_lo.num * κ.den) := by grind
    omega
  unfold kappaStarLB
  have hsub_eq (a b : Q) : a - b ≈ a + (-b) := by
    change (a.num * b.den - b.num * a.den) * (a.den * b.den) =
           (a.num * b.den + (-b.num) * a.den) * (a.den * b.den)
    grind
  exact le_trans (le_of_eqv (hsub_eq _ _))
    (le_trans (add_le_add h1_le h2_le) (le_of_eqv (eqv_symm (hsub_eq _ _))))

/-! ### 2. Certified Interval Bounds for `R_{1/2}^*`, Stage 1, Stage 2 & Paper 4 -/

/-- Certified 150-digit rational bracket for `R_{1/2}^* = (1/√2) cot(1/(2√2)) + 1/4 = 2.165963850365...`
    from `verification.py` Module 4 (`2.1659638503 ≤ R_{1/2}^* ≤ 2.1659638504`). -/
def RhalfLo : Q := mkQ 21659638503 10000000000
def RhalfHi : Q := mkQ 21659638504 10000000000

/-- Certified Levinson lower bounds (Proposition 6.1 & Paper 4). -/
def kappaPaper4 : Q := mkQ 70052645 1000000000
def kappaStage1 : Q := mkQ 7866047 100000000
def kappaStage2M22 : Q := mkQ 8381111 100000000
def kappaStage2M26 : Q := mkQ 8381117 100000000
def kappaGRC : Q := mkQ 89686235 1000000000

/-- Threshold bracket: for ANY `R ∈ [RhalfLo, RhalfHi]`,
    `0.076623555 < κ_thresh(R) < 0.076623556`. -/
theorem kappaThresh_bracket {R : Q} (hlo : RhalfLo ≤ R) (hhi : R ≤ RhalfHi) :
    mkQ 76623555 1000000000 < kappaThresh R ∧ kappaThresh R < mkQ 76623556 1000000000 := by
  have hR0 : (0 : Q) < R := lt_of_lt_of_le (by decide : (0 : Q) < RhalfLo) hlo
  have hRn : R.num > 0 := num_pos_of_pos hR0
  have hlo' : 21659638503 * R.den ≤ R.num * 10000000000 := hlo
  have hhi' : R.num * 10000000000 ≤ 21659638504 * R.den := hhi
  have hdiv2 : (2 : Q) / R = ⟨2 * R.den, 1 * R.num, Int.mul_pos (by omega) hRn⟩ := by
    show Q.div 2 R = _; unfold Q.div; rw [dif_pos hRn]; rfl
  unfold kappaThresh
  rw [hdiv2]
  refine ⟨?_, ?_⟩
  · change 76623555 * (1 * (1 * R.num)) < (1 * (1 * R.num) - 2 * R.den * 1) * 1000000000
    omega
  · change (1 * (1 * R.num) - 2 * R.den * 1) * 1000000000 < 76623556 * (1 * (1 * R.num))
    omega

/-- Paper 4 (`κ_f = 0.070052645`) falls strictly BELOW the Sylvester–Levinson threshold,
    explaining why breaking `ν = 25/128` was strictly necessary for explicit distinct zeros. -/
theorem paper4_below_sylvester_threshold {R : Q} (hlo : RhalfLo ≤ R) (hhi : R ≤ RhalfHi) :
    kappaPaper4 < kappaThresh R :=
  lt_trans (by decide : kappaPaper4 < mkQ 76623555 1000000000) (kappaThresh_bracket hlo hhi).1

/-- Stage 1 (`κ_f ≥ 0.07866047`) unconditionally crosses `κ_thresh(R_{1/2}^*)` and yields
    `κ_f^* > 0.001018` (`> 0.1018%`). -/
theorem stage1_crosses_sylvester_threshold {R κ : Q}
    (hlo : RhalfLo ≤ R) (hhi : R ≤ RhalfHi) (hκ : kappaStage1 ≤ κ) :
    kappaThresh R < κ ∧ mkQ 1018 1000000 < kappaStarLB R κ := by
  have hR0 : (0 : Q) < R := lt_of_lt_of_le (by decide : (0 : Q) < RhalfLo) hlo
  refine ⟨lt_of_lt_of_le (lt_trans (kappaThresh_bracket hlo hhi).2 (by decide : mkQ 76623556 1000000000 < kappaStage1)) hκ, ?_⟩
  have hmon := kappaStarLB_monotone hR0 hhi hκ
  exact lt_of_lt_of_le (by decide : mkQ 1018 1000000 < kappaStarLB RhalfHi kappaStage1) hmon

/-- Stage 2 (`κ_f ≥ 0.08381117`, Theorem C(b)) unconditionally crosses `κ_thresh(R_{1/2}^*)`
    and yields `κ_f^* > 0.0035938` (`> 0.35938%`). -/
theorem stage2_crosses_sylvester_threshold {R κ : Q}
    (hlo : RhalfLo ≤ R) (hhi : R ≤ RhalfHi) (hκ : kappaStage2M26 ≤ κ) :
    kappaThresh R < κ ∧ mkQ 35938 10000000 < kappaStarLB R κ := by
  have hR0 : (0 : Q) < R := lt_of_lt_of_le (by decide : (0 : Q) < RhalfLo) hlo
  refine ⟨lt_of_lt_of_le (lt_trans (kappaThresh_bracket hlo hhi).2 (by decide : mkQ 76623556 1000000000 < kappaStage2M26)) hκ, ?_⟩
  have hmon := kappaStarLB_monotone hR0 hhi hκ
  exact lt_of_lt_of_le (by decide : mkQ 35938 10000000 < kappaStarLB RhalfHi kappaStage2M26) hmon

/-- Stage 2 (`M = 26`) closes `> 70.076%` (`70.08%` rounded) of the `κ_f` gap from
    Paper 4 (`0.070052645`) to GRC (`0.089686235`). -/
theorem stage2_kappa_gap_closure_gt :
    mkQ 70076 100000 < (kappaStage2M26 - kappaPaper4) / (kappaGRC - kappaPaper4) := by decide

/-! ### 3. Theorem D: Constructive Gabriel Convexity Parameter Choice -/

/-- Gabriel convexity effective zero-density exponent (Section 7.2):
    `c_eff(ν, A, θ) = ν * (1 + 2A - 2θ) / (1 + 2A)`. -/
def gabrielExponent (ν A θ : Q) : Q := ν * (1 + 2 * A - 2 * θ) / (1 + 2 * A)

/-- Constructive Parameter Existence Theorem (Theorem D, Section 7.2):
    For EVERY `0 < c < 25/107`, there EXIST explicit rationals `ν` and `A` such that:
    1. `c < ν < 25/107` (so Theorem B applies unconditionally);
    2. `θ_KS < A` (so Montgomery–Vaughan right-edge Lemma 3.5 applies);
    3. `c < ν * (1 + 2A - 2θ_KS) / (1 + 2A)` (yielding `N_π(σ, T) ≪ T^{1 - c(σ - 1/2)} log T`). -/
theorem theorem_D_gabriel_parameter_exists {c : Q}
    (hc0 : (0 : Q) < c) (hc1 : c < nuStage2 thetaKS) :
    ∃ ν A : Q, c < ν ∧ ν < nuStage2 thetaKS ∧ thetaKS < A ∧ c < gabrielExponent ν A thetaKS := by
  let ν := (c + nuStage2 thetaKS) / 2
  have h2 : (0 : Q) < (2 : Q) := by decide
  have hc_lt_ν : c < ν := by
    show c < (c + nuStage2 thetaKS) / 2
    rw [lt_div_iff h2]
    change c.num * (nuStage2 thetaKS).den < (nuStage2 thetaKS).num * c.den at hc1
    change (c.num * 2) * (c.den * (nuStage2 thetaKS).den) <
           (c.num * (nuStage2 thetaKS).den + (nuStage2 thetaKS).num * c.den) * (c.den * 1)
    have hcd := c.den_pos
    have hdiff : 0 < c.den * ((nuStage2 thetaKS).num * c.den - c.num * (nuStage2 thetaKS).den) :=
      Int.mul_pos hcd (by omega)
    have hid :
        (c.num * (nuStage2 thetaKS).den + (nuStage2 thetaKS).num * c.den) * (c.den * 1) -
        (c.num * 2) * (c.den * (nuStage2 thetaKS).den) =
        c.den * ((nuStage2 thetaKS).num * c.den - c.num * (nuStage2 thetaKS).den) := by grind
    omega
  have hν_lt : ν < nuStage2 thetaKS := by
    show (c + nuStage2 thetaKS) / 2 < nuStage2 thetaKS
    rw [div_lt_iff h2]
    change c.num * (nuStage2 thetaKS).den < (nuStage2 thetaKS).num * c.den at hc1
    change (c.num * (nuStage2 thetaKS).den + (nuStage2 thetaKS).num * c.den) * ((nuStage2 thetaKS).den * 1) <
           ((nuStage2 thetaKS).num * 2) * (c.den * (nuStage2 thetaKS).den)
    have hnd := (nuStage2 thetaKS).den_pos
    have hdiff : 0 < (nuStage2 thetaKS).den * ((nuStage2 thetaKS).num * c.den - c.num * (nuStage2 thetaKS).den) :=
      Int.mul_pos hnd (by omega)
    have hid :
        ((nuStage2 thetaKS).num * 2) * (c.den * (nuStage2 thetaKS).den) -
        (c.num * (nuStage2 thetaKS).den + (nuStage2 thetaKS).num * c.den) * ((nuStage2 thetaKS).den * 1) =
        (nuStage2 thetaKS).den * ((nuStage2 thetaKS).num * c.den - c.num * (nuStage2 thetaKS).den) := by grind
    omega
  have hν0 : (0 : Q) < ν := lt_trans hc0 hc_lt_ν
  have hdiff_pos : (0 : Q) < ν - c := by
    change c.num * ν.den < ν.num * c.den at hc_lt_ν
    change (0 : Int) * (ν.den * c.den) < (ν.num * c.den - c.num * ν.den) * 1
    omega
  let A : Q := 1 + ν / (ν - c)
  have hA_gt_1 : (1 : Q) < A := by
    have hq_pos : (0 : Q) < ν / (ν - c) := by
      rw [lt_div_iff hdiff_pos]
      exact lt_of_le_of_lt (le_of_eqv (zero_mul (ν - c))) hν0
    have hqn : 0 < (ν / (ν - c)).num := num_pos_of_pos hq_pos
    change 1 * (1 * (ν / (ν - c)).den) < (1 * (ν / (ν - c)).den + (ν / (ν - c)).num * 1) * 1
    omega
  have hθ_lt_A : thetaKS < A := lt_trans (by decide : thetaKS < 1) hA_gt_1
  have h12A_pos : (0 : Q) < 1 + 2 * A := by
    have hA0 : (0 : Q) < A := lt_trans (by decide : (0 : Q) < 1) hA_gt_1
    have hAn : 0 < A.num := num_pos_of_pos hA0
    have hAd := A.den_pos
    change (0 : Int) * (1 * (1 * A.den)) < (1 * (1 * A.den) + 2 * A.num * 1) * 1
    omega
  refine ⟨ν, A, hc_lt_ν, hν_lt, hθ_lt_A, ?_⟩
  unfold gabrielExponent
  rw [lt_div_iff h12A_pos]
  have hA_gt_ratio : ν / (ν - c) < A := by
    show ν / (ν - c) < 1 + ν / (ν - c)
    let r := ν / (ν - c)
    have hrd := r.den_pos
    change r.num * (1 * r.den) < (1 * r.den + r.num * 1) * r.den
    have hpos : 0 < r.den * r.den := Int.mul_pos hrd hrd
    have hid : (1 * r.den + r.num * 1) * r.den - r.num * (1 * r.den) = r.den * r.den := by grind
    omega
  have hν_lt_prod : ν < (ν - c) * A := by
    have h1 := (div_lt_iff hdiff_pos).mp hA_gt_ratio
    exact lt_of_lt_of_le h1 (le_of_eqv (mul_comm A (ν - c)))
  have h2θν_lt_ν : 2 * thetaKS * ν < ν := by
    have hνn : 0 < ν.num := num_pos_of_pos hν0
    have hνd : 0 < ν.den := ν.den_pos
    change 2 * 7 * ν.num * ν.den < ν.num * (1 * 64 * ν.den)
    have hpos : 0 < 50 * ν.num * ν.den := Int.mul_pos (Int.mul_pos (by omega) hνn) hνd
    have hid : ν.num * (1 * 64 * ν.den) - 2 * 7 * ν.num * ν.den = 50 * ν.num * ν.den := by grind
    omega
  have h2θν_lt_2prod : 2 * thetaKS * ν < (ν - c) * (1 + 2 * A) := by
    have h1 : ν < (ν - c) * (1 + 2 * A) := by
      have hA_le_12A : A ≤ 1 + 2 * A := by
        have hA0 : (0 : Q) < A := lt_trans (by decide : (0 : Q) < 1) hA_gt_1
        have hAn := num_pos_of_pos hA0
        have hAd := A.den_pos
        change A.num * (1 * (1 * A.den)) ≤ (1 * (1 * A.den) + 2 * A.num * 1) * A.den
        have hpos : 0 < A.den * (A.den + A.num) := Int.mul_pos hAd (by omega)
        have hid : (1 * (1 * A.den) + 2 * A.num * 1) * A.den - A.num * (1 * (1 * A.den)) =
                   A.den * (A.den + A.num) := by grind
        omega
      exact lt_of_lt_of_le hν_lt_prod (mul_le_mul_of_nonneg_left hA_le_12A (le_of_lt hdiff_pos))
    exact lt_trans h2θν_lt_ν h1
  change 2 * 7 * ν.num * (ν.den * c.den * (1 * (1 * A.den))) <
         (ν.num * c.den - c.num * ν.den) * (1 * (1 * A.den) + 2 * A.num * 1) * (1 * 64 * ν.den) at h2θν_lt_2prod
  change c.num * (1 * (1 * A.den) + 2 * A.num * 1) * (ν.den * (1 * (1 * A.den) * (1 * 64))) <
         ν.num * ((1 * (1 * A.den) + 2 * A.num * 1) * (1 * 64) - 2 * 7 * (1 * (1 * A.den))) *
         (c.den * (1 * (1 * A.den)))
  have hνd : 0 < ν.den := ν.den_pos
  have hAd : 0 < A.den := A.den_pos
  have hpos_lhs :
      0 < ((ν.num * c.den - c.num * ν.den) * (1 * (1 * A.den) + 2 * A.num * 1) * (1 * 64 * ν.den) -
           2 * 7 * ν.num * (ν.den * c.den * (1 * (1 * A.den)))) := by omega
  let Δ :=
    ν.num * ((1 * (1 * A.den) + 2 * A.num * 1) * (1 * 64) - 2 * 7 * (1 * (1 * A.den))) *
    (c.den * (1 * (1 * A.den))) -
    c.num * (1 * (1 * A.den) + 2 * A.num * 1) * (ν.den * (1 * (1 * A.den) * (1 * 64)))
  have hscaled : 0 < Δ * ν.den := by
    have hmul :
        Δ * ν.den =
        ((ν.num * c.den - c.num * ν.den) * (1 * (1 * A.den) + 2 * A.num * 1) * (1 * 64 * ν.den) -
         2 * 7 * ν.num * (ν.den * c.den * (1 * (1 * A.den)))) * A.den := by
      dsimp only [Δ]; grind
    rw [hmul]
    exact Int.mul_pos hpos_lhs hAd
  have hΔ : 0 < Δ := by
    by_cases hpos : 0 < Δ
    · exact hpos
    · have hle : Δ ≤ 0 := by omega
      have h2 : Δ * ν.den ≤ 0 * ν.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
      omega
  dsimp only [Δ] at hΔ
  omega

end ExceptionalSpectrum
