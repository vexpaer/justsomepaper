import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import ShiftedSpinFlipThm1
import CornerCompressionThm1

/-!
Rank-Five Parity-Resolved Corner Error and Intrinsic Residual Bloch Bounds (Part 1/2):
Section 1 (Sector-resolved single/double-flip corner error bounds `E_4`, `E_o`, cross-term
bound `(11/8) h^(3/2)`, and `h ≤ 1/4` triangle bounds) and Section 2 (Intrinsic pure residual
one-body bound `A_1(R) ≤ B_1` and direct three-body lower bound
`A_3(P) ≥ max(0, m_2 - 2h)^2 + max(0, m_3 - 2h)^2`).

Corresponds to Sections 1–2 of
`papers/isotropic-zero-error-schmidt/rank-five-parity-resolved-corner/`
(`main ffed0b3fa507137dba1d30f9bb8153916ebccd0a`).
Note: `PC-91399` / `#13865` rank-five endpoint remains open (not claimed here).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip
open IsotropicZeroErrorSchmidt.CornerCompression

noncomputable section

namespace IsotropicZeroErrorSchmidt.ParityCorner

/-! ## Section 1: Pure Real-Algebraic Bounds (Cross Term & `h ≤ 1/4` Triangle Bounds) -/

set_option maxHeartbeats 800000 in
/-- **Section 1a (Cross-term bound)**:
For `0 ≤ δ ≤ h`, `p_m = h - δ`, and `0 ≤ w ≤ min(p_m, δ)`,
`2 √((δ - w) δ p_m) + 2 δ √w ≤ (11 / 8) h √h`. -/
theorem cross_term_bound (h δ w : ℝ)
    (hh : 0 ≤ h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h)
    (hw0 : 0 ≤ w) (hwp : w ≤ h - δ) (hwδ : w ≤ δ) :
    2 * Real.sqrt ((δ - w) * δ * (h - δ)) + 2 * δ * Real.sqrt w ≤
      (11 / 8 : ℝ) * h * Real.sqrt h := by
  by_cases hh0 : h = 0
  · subst hh0
    have hδeq : δ = 0 := by linarith
    have hweq : w = 0 := by linarith
    subst hδeq; subst hweq
    simp
  have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hhpos
  set t : ℝ := δ / h
  set u : ℝ := w / h
  have ht0 : 0 ≤ t := div_nonneg hδ0 hh
  have ht1 : t ≤ 1 := (div_le_one hhpos).mpr hδh
  have hu0 : 0 ≤ u := div_nonneg hw0 hh
  have hup : u ≤ 1 - t := by
    have : w / h ≤ (h - δ) / h := div_le_div_of_nonneg_right hwp hh
    rw [sub_div, div_self hh0] at this
    exact this
  have hut : u ≤ t := div_le_div_of_nonneg_right hwδ hh
  have hδ_eq : δ = t * h := by unfold t; field_simp
  have hw_eq : w = u * h := by unfold u; field_simp
  have hscale :
      2 * Real.sqrt ((δ - w) * δ * (h - δ)) + 2 * δ * Real.sqrt w =
      (2 * Real.sqrt ((t - u) * t * (1 - t)) + 2 * t * Real.sqrt u) * (h * Real.sqrt h) := by
    have h1 : (δ - w) * δ * (h - δ) = ((t - u) * t * (1 - t)) * (h * h * h) := by
      rw [hδ_eq, hw_eq]; ring
    have h2 : Real.sqrt (h * h * h) = h * Real.sqrt h := by
      rw [show h * h * h = (h * h) * h by ring, Real.sqrt_mul (mul_self_nonneg h),
        Real.sqrt_mul_self hh]
    have h3 : Real.sqrt ((δ - w) * δ * (h - δ)) =
        Real.sqrt ((t - u) * t * (1 - t)) * (h * Real.sqrt h) := by
      rw [h1, Real.sqrt_mul (mul_nonneg (mul_nonneg (by linarith) ht0) (by linarith)), h2]
    have h4 : Real.sqrt w = Real.sqrt u * Real.sqrt h := by
      rw [hw_eq, Real.sqrt_mul hu0]
    rw [h3, h4, hδ_eq]; ring
  rw [hscale]
  have hnorm_le : 2 * Real.sqrt ((t - u) * t * (1 - t)) + 2 * t * Real.sqrt u ≤ 11 / 8 := by
    by_cases ht58 : t ≤ 5 / 8
    · -- Cauchy-Schwarz: `(√(t-u) √(t(1-t)) + √u · t)^2 ≤ ((t-u)+u)(t(1-t)+t^2) = t^2`
      set A := Real.sqrt ((t - u) * t * (1 - t))
      set B := t * Real.sqrt u
      have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
      have hB_nn : 0 ≤ B := mul_nonneg ht0 (Real.sqrt_nonneg _)
      have hAsq : A ^ 2 = (t - u) * t * (1 - t) :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith) ht0) (by linarith))
      have hBsq : B ^ 2 = t ^ 2 * u := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt hu0]
      have hCS : (A + B) ^ 2 ≤ t ^ 2 := by
        -- Direct identity: `t^2 - (A + B)^2`: use `2 A B ≤ (t-u)t + u t(1-t)`? Better:
        -- `(√(t-u) · t - √u · √(t(1-t)))^2 ≥ 0` gives `2 A B ≤ t^2 (t - u) + u t (1 - t)`!
        have hS1 := Real.sq_sqrt (by linarith : 0 ≤ t - u)
        have hS2 := Real.sq_sqrt (by nlinarith : 0 ≤ t * (1 - t))
        have hS3 := Real.sq_sqrt hu0
        have hprod : A * B =
            (Real.sqrt (t - u) * t) * (Real.sqrt u * Real.sqrt (t * (1 - t))) := by
          dsimp only [A, B]
          rw [show (t - u) * t * (1 - t) = (t - u) * (t * (1 - t)) by ring,
            Real.sqrt_mul (by linarith : 0 ≤ t - u)]
          ring
        have ham : 2 * (A * B) ≤
            (Real.sqrt (t - u) * t) ^ 2 + (Real.sqrt u * Real.sqrt (t * (1 - t))) ^ 2 := by
          rw [hprod]
          nlinarith [sq_nonneg (Real.sqrt (t - u) * t - Real.sqrt u * Real.sqrt (t * (1 - t)))]
        have hr1 : (Real.sqrt (t - u) * t) ^ 2 = (t - u) * t ^ 2 := by rw [mul_pow, hS1]
        have hr2 : (Real.sqrt u * Real.sqrt (t * (1 - t))) ^ 2 = u * (t * (1 - t)) := by
          rw [mul_pow, hS3, hS2]
        nlinarith [hAsq, hBsq, ham, hr1, hr2]
      have hAB_le : A + B ≤ t := by nlinarith [sq_nonneg (A + B - t), hA_nn, hB_nn, ht0]
      linarith
    · push Not at ht58
      -- For `t > 5/8`, `f(u) ≤ f(1 - t)` algebraically since `(1 - t)^2 ≤ (2t - 1)t`
      have h1mt_nn : 0 ≤ 1 - t := by linarith
      have h2t1_nn : 0 ≤ 2 * t - 1 := by linarith
      have hquad_pos : (1 - t) ^ 2 ≤ (2 * t - 1) * t := by nlinarith
      have h1mt_le_rt : 1 - t ≤ Real.sqrt ((2 * t - 1) * t) := by
        rw [← Real.sqrt_sq h1mt_nn]
        exact Real.sqrt_le_sqrt hquad_pos
      have hstep_u :
          Real.sqrt ((t - u) * t * (1 - t)) + t * Real.sqrt u ≤
          Real.sqrt ((2 * t - 1) * t * (1 - t)) + t * Real.sqrt (1 - t) := by
        by_cases ht1eq : t = 1
        · have hu_eq : u = 0 := by linarith
          rw [ht1eq, hu_eq]; simp
        have h1mt_pos : 0 < 1 - t := lt_of_le_of_ne h1mt_nn (by intro h; apply ht1eq; linarith)
        have hrt1mt_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt_pos
        have hrA : Real.sqrt ((t - u) * t * (1 - t)) =
            Real.sqrt ((t - u) * t) * Real.sqrt (1 - t) := by
          rw [Real.sqrt_mul (by nlinarith)]
        have hrB : Real.sqrt ((2 * t - 1) * t * (1 - t)) =
            Real.sqrt ((2 * t - 1) * t) * Real.sqrt (1 - t) := by
          rw [Real.sqrt_mul (by nlinarith)]
        rw [hrA, hrB]
        set X := Real.sqrt ((t - u) * t)
        set Y := Real.sqrt ((2 * t - 1) * t)
        set R1 := Real.sqrt (1 - t)
        set Ru := Real.sqrt u
        have hX_ge_Y : Y ≤ X := Real.sqrt_le_sqrt (by nlinarith)
        have hY_ge : 1 - t ≤ Y := h1mt_le_rt
        have hRu_le : Ru ≤ R1 := Real.sqrt_le_sqrt hup
        have hXsq : X ^ 2 = (t - u) * t := Real.sq_sqrt (by nlinarith)
        have hYsq : Y ^ 2 = (2 * t - 1) * t := Real.sq_sqrt (by nlinarith)
        have hR1sq : R1 ^ 2 = 1 - t := Real.sq_sqrt h1mt_nn
        have hRusq : Ru ^ 2 = u := Real.sq_sqrt hu0
        have hXY_pos : 0 < X + Y := by linarith
        have hRR_pos : 0 < R1 + Ru := by linarith [Real.sqrt_nonneg u]
        have hnum1 : (X - Y) * (X + Y) = t * (1 - t - u) := by linear_combination hXsq - hYsq
        have hnum2 : (R1 - Ru) * (R1 + Ru) = 1 - t - u := by linear_combination hR1sq - hRusq
        have hcomp : R1 * (R1 + Ru) ≤ X + Y := by
          have h1 : R1 * R1 = 1 - t := by rw [← sq, hR1sq]
          have h2 : R1 * Ru ≤ R1 * R1 := mul_le_mul_of_nonneg_left hRu_le (le_of_lt hrt1mt_pos)
          linarith
        have hmul : (X - Y) * R1 * (X + Y) * (R1 + Ru) ≤ t * (R1 - Ru) * (X + Y) * (R1 + Ru) := by
          have hL : (X - Y) * R1 * (X + Y) * (R1 + Ru) =
              t * (1 - t - u) * (R1 * (R1 + Ru)) := by
            calc (X - Y) * R1 * (X + Y) * (R1 + Ru)
                = ((X - Y) * (X + Y)) * (R1 * (R1 + Ru)) := by ring
              _ = t * (1 - t - u) * (R1 * (R1 + Ru)) := by rw [hnum1]
          have hR : t * (R1 - Ru) * (X + Y) * (R1 + Ru) =
              t * (1 - t - u) * (X + Y) := by
            calc t * (R1 - Ru) * (X + Y) * (R1 + Ru)
                = t * ((R1 - Ru) * (R1 + Ru)) * (X + Y) := by ring
              _ = t * (1 - t - u) * (X + Y) := by rw [hnum2]
          rw [hL, hR]
          exact mul_le_mul_of_nonneg_left hcomp (by nlinarith)
        have hpos : 0 < (X + Y) * (R1 + Ru) := mul_pos hXY_pos hRR_pos
        have hdiff : (X - Y) * R1 ≤ t * (R1 - Ru) := by
          by_contra hlt; push Not at hlt
          have := mul_lt_mul_of_pos_right hlt hpos
          linarith
        linarith
      -- Now bound `2 * (√((2t-1)t(1-t)) + t√(1-t)) ≤ 11/8` via squaring + AM-GM + cubic SOS
      set V := 2 * Real.sqrt ((2 * t - 1) * t * (1 - t)) + 2 * t * Real.sqrt (1 - t)
      have hV_nn : 0 ≤ V := by positivity
      have hV_sq : V ^ 2 ≤ 8 * t * (1 - t) * (3 * t - 1) := by
        have hr1 : Real.sqrt ((2 * t - 1) * t * (1 - t)) =
            Real.sqrt ((2 * t - 1) * t) * Real.sqrt (1 - t) :=
          Real.sqrt_mul (by nlinarith : 0 ≤ (2 * t - 1) * t) (1 - t)
        have hVeq : V = 2 * Real.sqrt (1 - t) * (Real.sqrt ((2 * t - 1) * t) + t) := by
          dsimp only [V]; rw [hr1]; ring
        rw [hVeq, mul_pow, mul_pow, Real.sq_sqrt h1mt_nn]
        have ham : (Real.sqrt ((2 * t - 1) * t) + t) ^ 2 ≤ 2 * ((2 * t - 1) * t + t ^ 2) := by
          have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ (2 * t - 1) * t)
          nlinarith [sq_nonneg (Real.sqrt ((2 * t - 1) * t) - t)]
        have h1 : 2 ^ 2 * (1 - t) * (Real.sqrt ((2 * t - 1) * t) + t) ^ 2 ≤
            2 ^ 2 * (1 - t) * (2 * ((2 * t - 1) * t + t ^ 2)) :=
          mul_le_mul_of_nonneg_left ham (by linarith)
        linarith
      have hcubic : 8 * t * (1 - t) * (3 * t - 1) ≤ (11 / 8 : ℝ) ^ 2 := by
        -- Exact SOS identity: `121/64 - 8t(1-t)(3t-1) = (24t + 88/25)(t - 37/50)^2 + (42/625)t - 36927/1000000`
        have hid : (11 / 8 : ℝ) ^ 2 - 8 * t * (1 - t) * (3 * t - 1) =
            (24 * t + 88 / 25) * (t - 37 / 50) ^ 2 + (42 / 625) * t - 36927 / 1000000 := by ring
        have hterm1 : 0 ≤ (24 * t + 88 / 25) * (t - 37 / 50) ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      have hV_le : V ≤ 11 / 8 := by nlinarith [hV_sq, hcubic, hV_nn]
      linarith [hstep_u, hV_le]
  have hfinal := mul_le_mul_of_nonneg_right hnorm_le (mul_nonneg hh (Real.sqrt_nonneg h))
  linarith

/-- **Section 1b (`h ≤ 1/4` triangle-inequality bounds for `E_4` and `E_o`)**:
For `0 ≤ δ ≤ h ≤ 1/4`, `p_m = h - δ`, and `0 ≤ lam ≤ δ^2`:
1. `√(h - lam) + √(2 * lam) ≤ √(h - h^2) + √2 * h`,
2. `√(h - lam) + √(lam + δ * p_m) ≤ √(h - (3/4) * h^2) + h`. -/
theorem triangle_E4_Eo_bounds (h δ lam : ℝ)
    (hh0 : 0 ≤ h) (hh14 : h ≤ 1 / 4)
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ h)
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ δ ^ 2) :
    Real.sqrt (h - lam) + Real.sqrt (2 * lam) ≤ Real.sqrt (h - h ^ 2) + Real.sqrt 2 * h ∧
    Real.sqrt (h - lam) + Real.sqrt (lam + δ * (h - δ)) ≤
      Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h := by
  have hlam_h2 : lam ≤ h ^ 2 := le_trans hlam_le (by nlinarith)
  have h1 : Real.sqrt (h - lam) + Real.sqrt (2 * lam) ≤ Real.sqrt (h - h ^ 2) + Real.sqrt 2 * h := by
    by_cases hh_zero : h = 0
    · subst hh_zero
      have hlam_eq : lam = 0 := by nlinarith
      subst hlam_eq; simp
    have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
    set x := Real.sqrt lam
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hxsq : x ^ 2 = lam := Real.sq_sqrt hlam0
    have hxh : x ≤ h := by
      rw [← Real.sqrt_sq hh0]; exact Real.sqrt_le_sqrt hlam_h2
    have h2lam : Real.sqrt (2 * lam) = Real.sqrt 2 * x := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2lam]
    set A := Real.sqrt (h - lam)
    set B := Real.sqrt (h - h ^ 2)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by nlinarith)
    have hA_ge_B : B ≤ A := Real.sqrt_le_sqrt (by linarith)
    have hAsq : A ^ 2 = h - lam := Real.sq_sqrt (by nlinarith)
    have hBsq : B ^ 2 = h - h ^ 2 := Real.sq_sqrt (by nlinarith)
    have hAB_pos : 0 < A + B := by linarith
    have hdiff : (A - B) * (A + B) = (h - x) * (h + x) := by nlinarith [hAsq, hBsq, hxsq]
    have h2B : h + x ≤ Real.sqrt 2 * (A + B) := by
      have hsq2 : (h + x) ^ 2 ≤ (Real.sqrt 2 * (A + B)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h1' : h + x ≤ 2 * h := by linarith
        have h2' : 2 * B ≤ A + B := by linarith
        have h3' : (2 * h) ^ 2 ≤ 2 * (2 * B) ^ 2 := by nlinarith [hBsq]
        nlinarith [sq_nonneg (A + B - 2 * B), sq_nonneg (2 * h - (h + x))]
      have hnn : 0 ≤ Real.sqrt 2 * (A + B) := mul_nonneg (Real.sqrt_nonneg 2) (le_of_lt hAB_pos)
      nlinarith [hsq2, hnn, hx0, hh0]
    have hmul : (A - B) * (A + B) ≤ Real.sqrt 2 * (h - x) * (A + B) := by
      rw [hdiff]
      have := mul_le_mul_of_nonneg_left h2B (by linarith : 0 ≤ h - x)
      linarith
    have hAB_le : A - B ≤ Real.sqrt 2 * (h - x) := by
      by_contra hlt; push Not at hlt
      have := mul_lt_mul_of_pos_right hlt hAB_pos
      linarith
    linarith
  have h2 : Real.sqrt (h - lam) + Real.sqrt (lam + δ * (h - δ)) ≤
      Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h := by
    set b := lam + δ * (h - δ)
    have hb0 : 0 ≤ b := by nlinarith
    have hb_le : b ≤ h ^ 2 := by
      dsimp only [b]
      have h1' : lam ≤ δ ^ 2 := hlam_le
      nlinarith
    have hsum_le : (h - lam) + b ≤ h + (1 / 4 : ℝ) * h ^ 2 := by
      dsimp only [b]
      nlinarith [sq_nonneg (δ - h / 2)]
    have ha_le : h - lam ≤ h + (1 / 4 : ℝ) * h ^ 2 - b := by linarith
    have hLHS_le : Real.sqrt (h - lam) + Real.sqrt b ≤
        Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) + Real.sqrt b := by
      linarith [Real.sqrt_le_sqrt ha_le]
    have hprod_le : (h + (1 / 4 : ℝ) * h ^ 2 - b) * b ≤ (h - (3 / 4 : ℝ) * h ^ 2) * h ^ 2 := by
      have hid : (h - (3 / 4 : ℝ) * h ^ 2) * h ^ 2 - (h + (1 / 4 : ℝ) * h ^ 2 - b) * b =
          (h ^ 2 - b) * (h - (3 / 4 : ℝ) * h ^ 2 - b) := by ring
      have hfac2 : 0 ≤ h - (3 / 4 : ℝ) * h ^ 2 - b := by nlinarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ h ^ 2 - b) hfac2]
    have hsq_le : (Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) + Real.sqrt b) ^ 2 ≤
        (Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h) ^ 2 := by
      have h1' : Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) ^ 2 = h + (1 / 4 : ℝ) * h ^ 2 - b :=
        Real.sq_sqrt (by nlinarith)
      have h2' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0
      have h3' : Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) ^ 2 = h - (3 / 4 : ℝ) * h ^ 2 :=
        Real.sq_sqrt (by nlinarith)
      have hrt_le : Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) * Real.sqrt b ≤
          Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) * h := by
        calc Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) * Real.sqrt b
            = Real.sqrt ((h + (1 / 4 : ℝ) * h ^ 2 - b) * b) :=
              (Real.sqrt_mul (by nlinarith) _).symm
          _ ≤ Real.sqrt ((h - (3 / 4 : ℝ) * h ^ 2) * h ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
          _ = Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) * Real.sqrt (h ^ 2) :=
              Real.sqrt_mul (by nlinarith) _
          _ = Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) * h := by
              rw [Real.sqrt_sq hh0]
      nlinarith
    have hRHS_nn : 0 ≤ Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h := by positivity
    have hMid_le : Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) + Real.sqrt b ≤
        Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h := by
      nlinarith [sq_nonneg (Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 - b) + Real.sqrt b -
        (Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h)), Real.sqrt_nonneg b,
        Real.sqrt_nonneg (h + (1 / 4 : ℝ) * h ^ 2 - b)]
    exact le_trans hLHS_le hMid_le
  exact ⟨h1, h2⟩

/-! ## Section 2: Elementary PSD Matrix, Bloch Norm, and Spin-Flip Helpers -/

/-- Complex `hsNormSq` equals `Re Tr(Aᴴ A)`. -/
lemma hsNormSq_eq_trace_re (A : M4) :
    hsNormSq A = ((Aᴴ * A).trace).re := by
  have hC : ((hsNormSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
    unfold hsNormSq
    rw [Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hre := congrArg Complex.re hC
  simpa using hre

/-- Hilbert–Schmidt inner product Cauchy–Schwarz: `‖Tr(Aᴴ B)‖ ≤ √(hsNormSq A) * √(hsNormSq B)`. -/
lemma trace_conjTranspose_mul_norm_le (A B : M4) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ hsNormSq A * hsNormSq B := by
  have htr : (Aᴴ * B).trace = ∑ p : Q4 × Q4, star (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [htr]
  have h1 : ‖∑ p : Q4 × Q4, star (A p.1 p.2) * B p.1 p.2‖ ≤
      ∑ p : Q4 × Q4, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    calc ‖∑ p : Q4 × Q4, star (A p.1 p.2) * B p.1 p.2‖
        ≤ ∑ p : Q4 × Q4, ‖star (A p.1 p.2) * B p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : Q4 × Q4, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
  have h2 : (∑ p : Q4 × Q4, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤
      (∑ p : Q4 × Q4, ‖A p.1 p.2‖ ^ 2) * (∑ p : Q4 × Q4, ‖B p.1 p.2‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Q4 × Q4)) (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have hA : ∑ p : Q4 × Q4, ‖A p.1 p.2‖ ^ 2 = hsNormSq A := by
    rw [Fintype.sum_prod_type]; rfl
  have hB : ∑ p : Q4 × Q4, ‖B p.1 p.2‖ ^ 2 = hsNormSq B := by
    rw [Fintype.sum_prod_type]; rfl
  rw [hA, hB] at h2
  have hsq : ‖∑ p : Q4 × Q4, star (A p.1 p.2) * B p.1 p.2‖ ^ 2 ≤
      (∑ p : Q4 × Q4, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
    rw [sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) h1
  exact le_trans hsq h2

/-- For any two PSD matrices `U = Gᴴ G` and `V = Hᴴ H`:
`0 ≤ (Tr(U V)).re ≤ (Tr U).re * (Tr V).re`. -/
lemma trace_mul_psd_bounds (G H : M4) :
    0 ≤ (((Gᴴ * G) * (Hᴴ * H)).trace).re ∧
    (((Gᴴ * G) * (Hᴴ * H)).trace).re ≤ ((Gᴴ * G).trace).re * ((Hᴴ * H).trace).re := by
  have heq : ((Gᴴ * G) * (Hᴴ * H)).trace = ((H * Gᴴ)ᴴ * (H * Gᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc ((Gᴴ * G) * (Hᴴ * H)).trace
        = (Gᴴ * (G * Hᴴ * H)).trace := by simp [Matrix.mul_assoc]
      _ = ((G * Hᴴ * H) * Gᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (G * Hᴴ * (H * Gᴴ)).trace := by simp [Matrix.mul_assoc]
  rw [heq, ← hsNormSq_eq_trace_re (H * Gᴴ)]
  have hnn : 0 ≤ hsNormSq (H * Gᴴ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hub : hsNormSq (H * Gᴴ) ≤ hsNormSq G * hsNormSq H := by
    unfold hsNormSq
    have hpt : ∀ x y : Q4, ‖(H * Gᴴ) x y‖ ^ 2 ≤
        (∑ k : Q4, ‖H x k‖ ^ 2) * (∑ k : Q4, ‖G y k‖ ^ 2) := by
      intro x y
      rw [Matrix.mul_apply]
      have h1 : ‖∑ k : Q4, H x k * Gᴴ k y‖ ≤ ∑ k : Q4, ‖H x k‖ * ‖G y k‖ := by
        calc ‖∑ k : Q4, H x k * Gᴴ k y‖
            ≤ ∑ k : Q4, ‖H x k * Gᴴ k y‖ := norm_sum_le _ _
          _ = ∑ k : Q4, ‖H x k‖ * ‖G y k‖ := by
              refine Finset.sum_congr rfl fun k _ => by
                rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q4) (fun k => ‖H x k‖) (fun k => ‖G y k‖)
      have hsq : ‖∑ k : Q4, H x k * Gᴴ k y‖ ^ 2 ≤ (∑ k : Q4, ‖H x k‖ * ‖G y k‖) ^ 2 := by
        nlinarith [norm_nonneg (∑ k : Q4, H x k * Gᴴ k y), h1]
      exact le_trans hsq h2
    calc ∑ x : Q4, ∑ y : Q4, ‖(H * Gᴴ) x y‖ ^ 2
        ≤ ∑ x : Q4, ∑ y : Q4, (∑ k : Q4, ‖H x k‖ ^ 2) * (∑ k : Q4, ‖G y k‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x : Q4, ∑ k : Q4, ‖H x k‖ ^ 2) * (∑ y : Q4, ∑ k : Q4, ‖G y k‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ y : Q4, ∑ k : Q4, ‖G y k‖ ^ 2) * (∑ x : Q4, ∑ k : Q4, ‖H x k‖ ^ 2) := mul_comm _ _
  rw [← hsNormSq_eq_trace_re G, ← hsNormSq_eq_trace_re H]
  exact ⟨hnn, hub⟩

set_option maxHeartbeats 600000 in
/-- Single-site Pauli algebra on site `k`: for any `u1, u2, u3 : ℝ`,
`H = u1 X_k + u2 Y_k + u3 Z_k` satisfies `Hᴴ = H` and `H * H = (u1^2 + u2^2 + u3^2) • 1`. -/
lemma pauliSite_linear_sq (k : Fin 4) (u1 u2 u3 : ℝ) :
    let H : M4 := (u1 : ℂ) • pauliSiteN 4 k 1 + (u2 : ℂ) • pauliSiteN 4 k 2 +
      (u3 : ℂ) • pauliSiteN 4 k 3
    Hᴴ = H ∧ H * H = ((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 : ℝ) : ℂ) • (1 : M4) := by
  dsimp only
  set H : M4 := (u1 : ℂ) • pauliSiteN 4 k 1 + (u2 : ℂ) • pauliSiteN 4 k 2 +
    (u3 : ℂ) • pauliSiteN 4 k 3
  have hH : Hᴴ = H := by
    dsimp only [H]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, pauliSiteN, pauliN_herm]
  have h1sq : ∀ a b : Fin 4,
      pauliSiteN 4 k a * pauliSiteN 4 k b =
      fun x y => ∏ j : Fin 4,
        (if j = k then (pauli1 a * pauli1 b) (x j) (y j) else if x j = y j then 1 else 0) := by
    intro a b
    ext x y
    rw [Matrix.mul_apply]
    unfold pauliSiteN pauliN
    simp only [Matrix.mul_apply]
    have hmul : ∑ z : Q4,
        (∏ j : Fin 4, pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a j) (x j) (z j)) *
        (∏ j : Fin 4, pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k b j) (z j) (y j)) =
        ∏ j : Fin 4, ∑ c : Bool,
          pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a j) (x j) c *
          pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k b j) c (y j) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    rw [hmul]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte, Function.update_of_ne hjk, Fintype.sum_bool]
      cases x j <;> cases y j <;> simp [pauli1]
  have hsq1 : pauliSiteN 4 k 1 * pauliSiteN 4 k 1 = 1 := by
    rw [h1sq]; ext x y; simp only [Matrix.one_apply]
    have h1 : ∀ i j : Bool, (pauli1 1 * pauli1 1) i j = if i = j then 1 else 0 := by
      intro i j; simp only [Matrix.mul_apply, Fintype.sum_bool]; cases i <;> cases j <;> simp [pauli1]
    simp_rw [h1, ite_self]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ j : Fin 4, x j ≠ y j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsq2 : pauliSiteN 4 k 2 * pauliSiteN 4 k 2 = 1 := by
    rw [h1sq]; ext x y; simp only [Matrix.one_apply]
    have h1 : ∀ i j : Bool, (pauli1 2 * pauli1 2) i j = if i = j then 1 else 0 := by
      intro i j; simp only [Matrix.mul_apply, Fintype.sum_bool]; cases i <;> cases j <;> simp [pauli1]
    simp_rw [h1, ite_self]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ j : Fin 4, x j ≠ y j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsq3 : pauliSiteN 4 k 3 * pauliSiteN 4 k 3 = 1 := by
    rw [h1sq]; ext x y; simp only [Matrix.one_apply]
    have h1 : ∀ i j : Bool, (pauli1 3 * pauli1 3) i j = if i = j then 1 else 0 := by
      intro i j; simp only [Matrix.mul_apply, Fintype.sum_bool]; cases i <;> cases j <;> simp [pauli1]
    simp_rw [h1, ite_self]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ j : Fin 4, x j ≠ y j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hanti : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) →
      pauliSiteN 4 k a * pauliSiteN 4 k b + pauliSiteN 4 k b * pauliSiteN 4 k a = 0 := by
    intro a b hab
    rw [h1sq a b, h1sq b a]
    ext x y
    change (∏ j : Fin 4,
        if j = k then (pauli1 a * pauli1 b) (x j) (y j) else if x j = y j then (1 : ℂ) else 0) +
      (∏ j : Fin 4,
        if j = k then (pauli1 b * pauli1 a) (x j) (y j) else if x j = y j then (1 : ℂ) else 0) = 0
    have h1 : (pauli1 a * pauli1 b) (x k) (y k) + (pauli1 b * pauli1 a) (x k) (y k) = 0 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool] <;>
        cases x k <;> cases y k <;> simp [pauli1]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have hrest : ∏ j ∈ Finset.univ.erase k,
        (if j = k then (pauli1 a * pauli1 b) (x j) (y j) else if x j = y j then (1 : ℂ) else 0) =
      ∏ j ∈ Finset.univ.erase k,
        (if j = k then (pauli1 b * pauli1 a) (x j) (y j) else if x j = y j then (1 : ℂ) else 0) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [← hrest, ← add_mul, h1, zero_mul]
  have hHH : H * H = ((u1 ^ 2 + u2 ^ 2 + u3 ^ 2 : ℝ) : ℂ) • (1 : M4) := by
    dsimp only [H]
    set X := pauliSiteN 4 k 1
    set Y := pauliSiteN 4 k 2
    set Z := pauliSiteN 4 k 3
    have h12 : X * Y + Y * X = 0 := hanti 1 2 (Or.inl ⟨rfl, rfl⟩)
    have h13 : X * Z + Z * X = 0 := hanti 1 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h23 : Y * Z + Z * Y = 0 := hanti 2 3 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hexp :
        ((u1 : ℂ) • X + (u2 : ℂ) • Y + (u3 : ℂ) • Z) *
        ((u1 : ℂ) • X + (u2 : ℂ) • Y + (u3 : ℂ) • Z) =
        ((u1 : ℂ) * (u1 : ℂ)) • (X * X) + ((u2 : ℂ) * (u2 : ℂ)) • (Y * Y) +
        ((u3 : ℂ) * (u3 : ℂ)) • (Z * Z) +
        ((u1 : ℂ) * (u2 : ℂ)) • (X * Y + Y * X) +
        ((u1 : ℂ) * (u3 : ℂ)) • (X * Z + Z * X) +
        ((u2 : ℂ) * (u3 : ℂ)) • (Y * Z + Z * Y) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hsq1, hsq2, hsq3, h12, h13, h23, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero, add_zero]
    rw [← add_smul, ← add_smul]
    congr 1
    push_cast; ring
  exact ⟨hH, hHH⟩

private lemma le_sq_of_sq_le_mul_sq {r s : ℝ} (hr : 0 ≤ r) (h : r ^ 2 ≤ r * s ^ 2) :
    r ≤ s ^ 2 := by
  by_cases hr0 : r = 0
  · rw [hr0]; exact sq_nonneg _
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [sq] at h
    exact le_of_mul_le_mul_left h hrpos

set_option maxHeartbeats 600000 in
/-- **Section 2a (PSD single-site Bloch norm bound)**:
For any PSD matrix `M = Nᴴ N` and any site `k : Fin 4`,
`((Tr(M X_k)).re)^2 + ((Tr(M Y_k)).re)^2 + ((Tr(M Z_k)).re)^2 ≤ ((Tr M).re)^2`. -/
theorem psd_bloch_norm_le_trace (N : M4) (k : Fin 4) :
    (((Nᴴ * N * pauliSiteN 4 k 1).trace).re) ^ 2 +
    (((Nᴴ * N * pauliSiteN 4 k 2).trace).re) ^ 2 +
    (((Nᴴ * N * pauliSiteN 4 k 3).trace).re) ^ 2 ≤
    (((Nᴴ * N).trace).re) ^ 2 := by
  set u1 : ℝ := ((Nᴴ * N * pauliSiteN 4 k 1).trace).re
  set u2 : ℝ := ((Nᴴ * N * pauliSiteN 4 k 2).trace).re
  set u3 : ℝ := ((Nᴴ * N * pauliSiteN 4 k 3).trace).re
  set r2 : ℝ := u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  set H : M4 := (u1 : ℂ) • pauliSiteN 4 k 1 + (u2 : ℂ) • pauliSiteN 4 k 2 +
    (u3 : ℂ) • pauliSiteN 4 k 3
  have hH := pauliSite_linear_sq k u1 u2 u3
  have htr : ((Nᴴ * N * H).trace).re = r2 := by
    dsimp only [H, r2, u1, u2, u3]
    simp only [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    ring
  have hcs := trace_conjTranspose_mul_norm_le N (N * H)
  have hNH_norm : hsNormSq (N * H) = r2 * hsNormSq N := by
    rw [hsNormSq_eq_trace_re (N * H), Matrix.conjTranspose_mul, hH.1]
    have h1 : (H * Nᴴ * (N * H)).trace = (Nᴴ * N * (H * H)).trace := by
      calc (H * Nᴴ * (N * H)).trace
          = (H * (Nᴴ * N * H)).trace := by simp [Matrix.mul_assoc]
        _ = ((Nᴴ * N * H) * H).trace := Matrix.trace_mul_comm _ _
        _ = (Nᴴ * N * (H * H)).trace := by simp [Matrix.mul_assoc]
    rw [h1, hH.2, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, ← hsNormSq_eq_trace_re N]
  have hre_le : r2 ^ 2 ≤ ‖(Nᴴ * (N * H)).trace‖ ^ 2 := by
    rw [← Matrix.mul_assoc, ← htr]
    rw [Complex.sq_norm, Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have hbound : r2 ^ 2 ≤ r2 * (hsNormSq N) ^ 2 := by
    calc r2 ^ 2 ≤ ‖(Nᴴ * (N * H)).trace‖ ^ 2 := hre_le
      _ ≤ hsNormSq N * hsNormSq (N * H) := hcs
      _ = r2 * (hsNormSq N) ^ 2 := by rw [hNH_norm]; ring
  rw [← hsNormSq_eq_trace_re N]
  exact le_sq_of_sq_le_mul_sq (add_nonneg (add_nonneg (sq_nonneg u1) (sq_nonneg u2)) (sq_nonneg u3)) hbound

/-! ## Section 3: Block Decomposition, Pauli Support Orthogonality & Half-Energy -/

/-- First-two-qubit block predicates on `Q4 = Fin 4 → Bool`. -/
def isCore (x : Q4) : Bool := !x 0 && !x 1
def isBlk01 (x : Q4) : Bool := !x 0 && x 1
def isBlk10 (x : Q4) : Bool := x 0 && !x 1
def isBlk11 (x : Q4) : Bool := x 0 && x 1

/-- Masked submatrix keeping entries `(x, y)` where `p x y = true`. -/
def maskMat (p : Q4 → Q4 → Bool) (M : M4) : M4 :=
  fun x y => if p x y then M x y else 0

/-- Pauli energy of `M` on a subset `S ⊆ W4`: `∑_{w ∈ S} ‖Tr(pauli4 w * M)‖²`. -/
def pauliEnergy (S : Finset W4) (M : M4) : ℝ :=
  ∑ w ∈ S, ‖(pauli4 w * M).trace‖ ^ 2

lemma pauliEnergy_univ (M : M4) : pauliEnergy Finset.univ M = 16 * hsNormSq M := by
  have hpars := (pauli4_orthonormal_and_parseval M).2.2.1
  unfold pauliEnergy
  have hpart : ∑ w : W4, ‖(pauli4 w * M).trace‖ ^ 2 = ∑ j ∈ Finset.range 5, A_sec j M := by
    unfold A_sec
    rw [← Finset.sum_fiberwise_of_maps_to (g := pauliWeight) (t := Finset.range 5)]
    intro w _
    rw [Finset.mem_range]
    have hle : pauliWeight w ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
    omega
  rw [hpart, hpars]

lemma pauliEnergy_nonneg (S : Finset W4) (M : M4) : 0 ≤ pauliEnergy S M :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pauliEnergy_le_univ (S : Finset W4) (M : M4) :
    pauliEnergy S M ≤ 16 * hsNormSq M := by
  rw [← pauliEnergy_univ M]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- Polarization with Cauchy–Schwarz on any subset `S ⊆ W4`:
`pauliEnergy S (A + B) ≤ pauliEnergy S A + pauliEnergy S B + 2 √(pauliEnergy S A * pauliEnergy S B)`. -/
lemma pauliEnergy_add_le (S : Finset W4) (A B : M4) :
    pauliEnergy S (A + B) ≤
      pauliEnergy S A + pauliEnergy S B + 2 * Real.sqrt (pauliEnergy S A * pauliEnergy S B) := by
  unfold pauliEnergy
  have hpt : ∀ w ∈ S, ‖(pauli4 w * (A + B)).trace‖ ^ 2 ≤
      ‖(pauli4 w * A).trace‖ ^ 2 + ‖(pauli4 w * B).trace‖ ^ 2 +
      2 * (‖(pauli4 w * A).trace‖ * ‖(pauli4 w * B).trace‖) := by
    intro w _
    rw [mul_add, Matrix.trace_add]
    have htri := norm_add_le (pauli4 w * A).trace (pauli4 w * B).trace
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    nlinarith [hsq]
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun w => ‖(pauli4 w * A).trace‖) (fun w => ‖(pauli4 w * B).trace‖)
  have hcs_rt : ∑ w ∈ S, ‖(pauli4 w * A).trace‖ * ‖(pauli4 w * B).trace‖ ≤
      Real.sqrt ((∑ w ∈ S, ‖(pauli4 w * A).trace‖ ^ 2) * (∑ w ∈ S, ‖(pauli4 w * B).trace‖ ^ 2)) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hcs
  linarith

/-- If `M` is supported on entries with `x k = y k = b` and `x k' ≠ y k'`, then
`Tr(pauli4 w * M) = 0` unless `w k ∈ {0, 3}` and `w k' ∈ {1, 2}`. -/
lemma trace_pauli4_zero_of_entry_cond (M : M4) (w : W4)
    (hsupp : ∀ x y : Q4, M x y ≠ 0 → pauli4 w y x = 0) :
    (pauli4 w * M).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
  by_cases hM : M x y = 0
  · rw [hM, mul_zero]
  · rw [hsupp x y hM, zero_mul]

lemma pauli1_eq_zero_of_eq_xy (a : Fin 4) (b : Bool) (ha : a = 1 ∨ a = 2) :
    pauli1 a b b = 0 := by
  rcases ha with rfl | rfl <;> cases b <;> simp [pauli1]

lemma pauli1_eq_zero_of_ne_iz (a : Fin 4) (b c : Bool) (hbc : b ≠ c) (ha : a = 0 ∨ a = 3) :
    pauli1 a b c = 0 := by
  rcases ha with rfl | rfl <;> cases b <;> cases c <;> simp_all [pauli1]

lemma pauli4_zero_of_site (w : W4) (y x : Q4) (k : Fin 4)
    (hk : pauli1 (w k) (y k) (x k) = 0) : pauli4 w y x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) hk

/-- Four disjoint Pauli-support classes on the first two qubits `(w 0, w 1)`:
- `W_flip1`: `w 0 ∈ {0, 3}` and `w 1 ∈ {1, 2}` (supports `0↔1` and `2↔3`)
- `W_flip0`: `w 0 ∈ {1, 2}` and `w 1 ∈ {0, 3}` (supports `0↔2` and `1↔3`)
- `W_flip01`: `w 0 ∈ {1, 2}` and `w 1 ∈ {1, 2}` (supports `0↔3` and `1↔2`) -/
def isFlip1W (w : W4) : Bool := (w 0 == 0 || w 0 == 3) && (w 1 == 1 || w 1 == 2)
def isFlip0W (w : W4) : Bool := (w 0 == 1 || w 0 == 2) && (w 1 == 0 || w 1 == 3)
def isFlip01W (w : W4) : Bool := (w 0 == 1 || w 0 == 2) && (w 1 == 1 || w 1 == 2)

lemma support_flip1 (M : M4) (hM : ∀ x y : Q4, M x y ≠ 0 → x 0 = y 0 ∧ x 1 ≠ y 1)
    (w : W4) (hw : isFlip1W w = false) : (pauli4 w * M).trace = 0 := by
  refine trace_pauli4_zero_of_entry_cond M w fun x y hxy => ?_
  rcases hM x y hxy with ⟨h0, h1⟩
  have hor : (w 0 = 1 ∨ w 0 = 2) ∨ (w 1 = 0 ∨ w 1 = 3) := by
    revert hw; unfold isFlip1W; generalize w 0 = a; generalize w 1 = b
    fin_cases a <;> fin_cases b <;> decide
  rcases hor with h0w | h1w
  · exact pauli4_zero_of_site w y x 0 (by rw [← h0]; exact pauli1_eq_zero_of_eq_xy _ _ h0w)
  · exact pauli4_zero_of_site w y x 1 (pauli1_eq_zero_of_ne_iz _ _ _ (Ne.symm h1) h1w)

lemma support_flip0 (M : M4) (hM : ∀ x y : Q4, M x y ≠ 0 → x 0 ≠ y 0 ∧ x 1 = y 1)
    (w : W4) (hw : isFlip0W w = false) : (pauli4 w * M).trace = 0 := by
  refine trace_pauli4_zero_of_entry_cond M w fun x y hxy => ?_
  rcases hM x y hxy with ⟨h0, h1⟩
  have hor : (w 0 = 0 ∨ w 0 = 3) ∨ (w 1 = 1 ∨ w 1 = 2) := by
    revert hw; unfold isFlip0W; generalize w 0 = a; generalize w 1 = b
    fin_cases a <;> fin_cases b <;> decide
  rcases hor with h0w | h1w
  · exact pauli4_zero_of_site w y x 0 (pauli1_eq_zero_of_ne_iz _ _ _ (Ne.symm h0) h0w)
  · exact pauli4_zero_of_site w y x 1 (by rw [← h1]; exact pauli1_eq_zero_of_eq_xy _ _ h1w)

lemma support_flip01 (M : M4) (hM : ∀ x y : Q4, M x y ≠ 0 → x 0 ≠ y 0 ∧ x 1 ≠ y 1)
    (w : W4) (hw : isFlip01W w = false) : (pauli4 w * M).trace = 0 := by
  refine trace_pauli4_zero_of_entry_cond M w fun x y hxy => ?_
  rcases hM x y hxy with ⟨h0, h1⟩
  have hor : (w 0 = 0 ∨ w 0 = 3) ∨ (w 1 = 0 ∨ w 1 = 3) := by
    revert hw; unfold isFlip01W; generalize w 0 = a; generalize w 1 = b
    fin_cases a <;> fin_cases b <;> decide
  rcases hor with h0w | h1w
  · exact pauli4_zero_of_site w y x 0 (pauli1_eq_zero_of_ne_iz _ _ _ (Ne.symm h0) h0w)
  · exact pauli4_zero_of_site w y x 1 (pauli1_eq_zero_of_ne_iz _ _ _ (Ne.symm h1) h1w)

lemma support_diag (M : M4) (hM : ∀ x y : Q4, M x y ≠ 0 → x 0 = y 0 ∧ x 1 = y 1)
    (w : W4) (hw : isFlip1W w = true ∨ isFlip0W w = true ∨ isFlip01W w = true) :
    (pauli4 w * M).trace = 0 := by
  refine trace_pauli4_zero_of_entry_cond M w fun x y hxy => ?_
  rcases hM x y hxy with ⟨h0, h1⟩
  have hor : (w 0 = 1 ∨ w 0 = 2) ∨ (w 1 = 1 ∨ w 1 = 2) := by
    revert hw; unfold isFlip1W isFlip0W isFlip01W; generalize w 0 = a; generalize w 1 = b
    fin_cases a <;> fin_cases b <;> decide
  rcases hor with h0w | h1w
  · exact pauli4_zero_of_site w y x 0 (by rw [← h0]; exact pauli1_eq_zero_of_eq_xy _ _ h0w)
  · exact pauli4_zero_of_site w y x 1 (by rw [← h1]; exact pauli1_eq_zero_of_eq_xy _ _ h1w)

/-- **Half-energy lemma for single-flip matrices**:
If `M` is supported on entries with `x k = y k = b` (for fixed `k ∈ {0, 1}` and fixed `b : Bool`),
then for `S = S_4` (weight 4) or `S = S_odd` (weight 1 or 3),
`pauliEnergy S M ≤ 8 * hsNormSq M`. -/
lemma half_energy_single_flip (M : M4) (k : Fin 4) (b : Bool)
    (hM : ∀ x y : Q4, M x y ≠ 0 → x k = b ∧ y k = b)
    (S : Finset W4)
    (hS : ∀ w : W4, w ∈ S → (w k = 0 ∨ w k = 3) →
      Function.update w k (if w k = 0 then 3 else 0) ∉ S) :
    pauliEnergy S M ≤ 8 * hsNormSq M := by
  let flipZ : W4 → W4 := fun w => Function.update w k (if w k = 0 then 3 else 0)
  have hnorm_eq : ∀ w : W4, w k = 0 ∨ w k = 3 →
      ‖(pauli4 (flipZ w) * M).trace‖ ^ 2 = ‖(pauli4 w * M).trace‖ ^ 2 := by
    intro w hwk
    have hsign : (pauli4 (flipZ w) * M).trace =
        (if b then (-1 : ℂ) else 1) * (pauli4 w * M).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases hMxy : M x y = 0
      · simp [hMxy]
      · rcases hM x y hMxy with ⟨hxk, hyk⟩
        have hp : pauli4 (flipZ w) y x = (if b then (-1 : ℂ) else 1) * pauli4 w y x := by
          unfold pauli4
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          have hrest : ∏ j ∈ Finset.univ.erase k, pauli1 (flipZ w j) (y j) (x j) =
              ∏ j ∈ Finset.univ.erase k, pauli1 (w j) (y j) (x j) :=
            Finset.prod_congr rfl fun j hj => by
              simp [flipZ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, ← mul_assoc]
          congr 1
          simp only [flipZ, Function.update_self, hxk, hyk]
          rcases hwk with hw0 | hw3
          · rw [hw0]; cases b <;> simp [pauli1]
          · rw [hw3]; cases b <;> simp [pauli1]
        rw [hp]; ring
    rw [hsign, norm_mul]
    cases b <;> simp
  have hzero_xy : ∀ w : W4, ¬ (w k = 0 ∨ w k = 3) → (pauli4 w * M).trace = 0 := by
    intro w hwk
    refine trace_pauli4_zero_of_entry_cond M w fun x y hxy => ?_
    rcases hM x y hxy with ⟨hxk, hyk⟩
    have hor : w k = 1 ∨ w k = 2 := by
      generalize w k = a at hwk ⊢; fin_cases a <;> simp_all
    exact pauli4_zero_of_site w y x k (by rw [hxk, hyk]; exact pauli1_eq_zero_of_eq_xy _ _ hor)
  let S0 := S.filter (fun w => w k = 0 ∨ w k = 3)
  have hE_eq : pauliEnergy S M = pauliEnergy S0 M := by
    unfold pauliEnergy
    rw [← Finset.sum_filter_add_sum_filter_not S (fun w => w k = 0 ∨ w k = 3)]
    have hz : ∑ w ∈ S.filter (fun w => ¬ (w k = 0 ∨ w k = 3)), ‖(pauli4 w * M).trace‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun w hw => by rw [hzero_xy w (Finset.mem_filter.mp hw).2, norm_zero, zero_pow two_ne_zero]
    rw [hz, add_zero]
  have hdisj : Disjoint S0 (S0.image flipZ) := by
    rw [Finset.disjoint_left]
    intro w hw0 hwim
    rcases Finset.mem_image.mp hwim with ⟨u, hu0, rfl⟩
    have huS : u ∈ S := (Finset.mem_filter.mp hu0).1
    have huk : u k = 0 ∨ u k = 3 := (Finset.mem_filter.mp hu0).2
    exact hS u huS huk (Finset.mem_filter.mp hw0).1
  have hinj : Set.InjOn flipZ (S0 : Set W4) := by
    intro u hu v hv huv
    have huk : u k = 0 ∨ u k = 3 := (Finset.mem_filter.mp hu).2
    have hvk : v k = 0 ∨ v k = 3 := (Finset.mem_filter.mp hv).2
    funext j
    by_cases hjk : j = k
    · subst hjk
      have h := congrFun huv j
      simp only [flipZ, Function.update_self] at h
      rcases huk with h0 | h3 <;> rcases hvk with h0' | h3' <;> simp_all
    · have h := congrFun huv j
      simpa [flipZ, Function.update_of_ne hjk] using h
  have him_eq : pauliEnergy (S0.image flipZ) M = pauliEnergy S0 M := by
    unfold pauliEnergy
    rw [Finset.sum_image (fun u hu v hv h => hinj hu hv h)]
    exact Finset.sum_congr rfl fun w hw => hnorm_eq w (Finset.mem_filter.mp hw).2
  have hunion : pauliEnergy (S0 ∪ S0.image flipZ) M ≤ 16 * hsNormSq M :=
    pauliEnergy_le_univ _ M
  unfold pauliEnergy at hunion
  rw [Finset.sum_union hdisj] at hunion
  change pauliEnergy S0 M + pauliEnergy (S0.image flipZ) M ≤ 16 * hsNormSq M at hunion
  rw [him_eq, ← hE_eq] at hunion
  linarith

/-- Weight-4 set `S4` and odd-weight set `Sodd` satisfy the `flipZ` exclusion property. -/
lemma S4_flipZ_not_mem (k : Fin 4) (w : W4)
    (hw : w ∈ Finset.univ.filter (fun u : W4 => pauliWeight u = 4))
    (hwk : w k = 0 ∨ w k = 3) :
    Function.update w k (if w k = 0 then 3 else 0) ∉
      Finset.univ.filter (fun u : W4 => pauliWeight u = 4) := by
  have hwt : pauliWeight w = 4 := (Finset.mem_filter.mp hw).2
  have hne0 : w k ≠ 0 := by
    by_contra h0
    have hcard : pauliWeight w ≤ 3 := by
      unfold pauliWeight
      have hsub : Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) ⊆ Finset.univ.erase k := by
        intro j hj; rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        rintro rfl; exact (Finset.mem_filter.mp hj).2 h0
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega
  have hw3 : w k = 3 := hwk.resolve_left hne0
  intro hmem
  have hwt' : pauliWeight (Function.update w k (if w k = 0 then 3 else 0)) = 4 :=
    (Finset.mem_filter.mp hmem).2
  have h0' : Function.update w k (if w k = 0 then 3 else 0) k = 0 := by simp [hw3]
  have hcard' : pauliWeight (Function.update w k (if w k = 0 then 3 else 0)) ≤ 3 := by
    unfold pauliWeight
    have hsub : Finset.univ.filter (fun j : Fin 4 =>
        Function.update w k (if w k = 0 then 3 else 0) j ≠ 0) ⊆ Finset.univ.erase k := by
      intro j hj; rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ j⟩
      rintro rfl; exact (Finset.mem_filter.mp hj).2 h0'
    exact le_trans (Finset.card_le_card hsub) (by simp)
  omega

lemma Sodd_flipZ_not_mem (k : Fin 4) (w : W4)
    (hw : w ∈ Finset.univ.filter (fun u : W4 => Odd (pauliWeight u)))
    (hwk : w k = 0 ∨ w k = 3) :
    Function.update w k (if w k = 0 then 3 else 0) ∉
      Finset.univ.filter (fun u : W4 => Odd (pauliWeight u)) := by
  have hodd : Odd (pauliWeight w) := (Finset.mem_filter.mp hw).2
  intro hmem
  have hodd' : Odd (pauliWeight (Function.update w k (if w k = 0 then 3 else 0))) :=
    (Finset.mem_filter.mp hmem).2
  let w' := Function.update w k (if w k = 0 then 3 else 0)
  have hdiff : pauliWeight w' = pauliWeight w + 1 ∨ pauliWeight w = pauliWeight w' + 1 := by
    rcases hwk with hw0 | hw3
    · left
      have hfilt : Finset.univ.filter (fun j : Fin 4 => w' j ≠ 0) =
          insert k (Finset.univ.filter (fun j : Fin 4 => w j ≠ 0)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hjk : j = k
        · subst hjk; simp [w', hw0]
        · simp [w', hjk]
      have hnotmem : k ∉ Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) := by simp [hw0]
      unfold pauliWeight; rw [hfilt, Finset.card_insert_of_notMem hnotmem]
    · right
      have hfilt : Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) =
          insert k (Finset.univ.filter (fun j : Fin 4 => w' j ≠ 0)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hjk : j = k
        · subst hjk; simp [w', hw3]
        · simp [w', hjk]
      have hnotmem : k ∉ Finset.univ.filter (fun j : Fin 4 => w' j ≠ 0) := by simp [w', hw3]
      unfold pauliWeight; rw [hfilt, Finset.card_insert_of_notMem hnotmem]
  rcases hodd with ⟨a, ha⟩
  rcases hodd' with ⟨b, hb⟩
  dsimp only [w'] at hdiff
  omega

/-! ## Section 4: Direct Three-Body Lower Bound (Section 2 of Paper) -/

/-- For `k ∈ {2, 3}` and `a ∈ {1, 2, 3}`, `Z_0 Z_1 σ_k + σ_k = 2 (P_0 + P_{--}) σ_k`. -/
lemma Z0Z1_add_site_eq (k : Fin 4) (hk : k = 2 ∨ k = 3) (a : Fin 4) :
    let w3 : W4 := Function.update (Function.update (Function.update (fun _ => 0) 0 3) 1 3) k a
    pauli4 w3 + pauliSiteN 4 k a = (2 : ℂ) • ((cornerP0 + cornerPmm) * pauliSiteN 4 k a) := by
  dsimp only
  set w3 : W4 := Function.update (Function.update (Function.update (fun _ => 0) 0 3) 1 3) k a
  have h0k : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
  have h1k : (1 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    cornerP0, cornerPmm]
  have hdiag : ∑ z : Q4,
      (Matrix.diagonal (fun u : Q4 => if u 0 = false ∧ u 1 = false then (1 : ℂ) else 0) x z +
       Matrix.diagonal (fun u : Q4 => if u 0 = true ∧ u 1 = true then (1 : ℂ) else 0) x z) *
      pauliSiteN 4 k a z y =
      ((if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) +
       (if x 0 = true ∧ x 1 = true then (1 : ℂ) else 0)) * pauliSiteN 4 k a x y := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hdiag]
  have hfac : pauli4 w3 x y =
      ((if x 0 then (-1 : ℂ) else 1) * (if x 1 then (-1 : ℂ) else 1)) * pauliSiteN 4 k a x y := by
    by_cases h01 : x 0 = y 0 ∧ x 1 = y 1
    · rcases h01 with ⟨h0, h1⟩
      unfold pauli4 pauliSiteN pauliN
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have hw0 : w3 0 = 3 := by simp [w3, h0k]
      have hw1 : w3 1 = 3 := by simp [w3, h1k]
      have hw2 : w3 2 = Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 2 := by
        rcases hk with rfl | rfl <;> simp [w3]
      have hw3 : w3 3 = Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 3 := by
        rcases hk with rfl | rfl <;> simp [w3]
      have hs0 : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 0 = 0 := by simp [h0k]
      have hs1 : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 1 = 0 := by simp [h1k]
      rw [hw0, hw1, hw2, hw3, hs0, hs1, h0, h1]
      cases y 0 <;> cases y 1 <;> simp [pauli1]
    · have hzero1 : pauli4 w3 x y = 0 := by
        by_cases h0 : x 0 = y 0
        · have h1 : x 1 ≠ y 1 := fun h => h01 ⟨h0, h⟩
          exact pauli4_zero_of_site w3 x y 1 (by
            have hw1 : w3 1 = 3 := by simp [w3, h1k]
            rw [hw1]; exact pauli1_eq_zero_of_ne_iz 3 (x 1) (y 1) h1 (Or.inr rfl))
        · exact pauli4_zero_of_site w3 x y 0 (by
            have hw0 : w3 0 = 3 := by simp [w3, h0k]
            rw [hw0]; exact pauli1_eq_zero_of_ne_iz 3 (x 0) (y 0) h0 (Or.inr rfl))
      have hzero2 : pauliSiteN 4 k a x y = 0 := by
        by_cases h0 : x 0 = y 0
        · have h1 : x 1 ≠ y 1 := fun h => h01 ⟨h0, h⟩
          exact pauli4_zero_of_site _ x y 1 (by
            have hs1 : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 1 = 0 := by simp [h1k]
            rw [hs1]; exact pauli1_eq_zero_of_ne_iz 0 (x 1) (y 1) h1 (Or.inl rfl))
        · exact pauli4_zero_of_site _ x y 0 (by
            have hs0 : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 0 = 0 := by simp [h0k]
            rw [hs0]; exact pauli1_eq_zero_of_ne_iz 0 (x 0) (y 0) h0 (Or.inl rfl))
      rw [hzero1, hzero2, mul_zero]
  rw [hfac]
  cases x 0 <;> cases x 1 <;> simp <;> ring

private lemma abs_le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2) :
    |a| ≤ b := by
  rw [abs_le]; constructor <;> nlinarith

private lemma sq_le_sq_of_nonneg_le_neg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ -b) :
    a ^ 2 ≤ b ^ 2 := by
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Theorem 2b (Direct three-body lower bound from `P_{00}` and `P_{33}`)**:
For any rank-five Hermitian orthogonal projector `P`, locally `Z`-aligned with
`m k = ((P * Z_k).trace).re` and `h = (8 - (m 0 + m 1)) / 2`,
`max 0 (m 2 - 2 * h) ^ 2 + max 0 (m 3 - 2 * h) ^ 2 ≤ A_sec 3 P`. -/
theorem direct_A3_lower_bound (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) :
    let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
    let h : ℝ := (8 - (m 0 + m 1)) / 2
    max 0 (m 2 - 2 * h) ^ 2 + max 0 (m 3 - 2 * h) ^ 2 ≤ A_sec 3 P := by
  dsimp only
  set m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  set h : ℝ := (8 - (m 0 + m 1)) / 2
  have hc0 := cornerP0_properties
  have hcmmH : cornerPmmᴴ = cornerPmm := by
    ext x y; simp only [Matrix.conjTranspose_apply, cornerPmm, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hcmm2 : cornerPmm * cornerPmm = cornerPmm := by
    ext x y; simp only [cornerPmm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  -- `A_pos = P₀ (1 - P) P₀ = ((1 - P) P₀)ᴴ ((1 - P) P₀)` and `P33 = (P P_{--})ᴴ (P P_{--})`
  let G0 : M4 := (1 - P) * cornerP0
  let G3 : M4 := P * cornerPmm
  have hG0 : G0ᴴ * G0 = cornerP0 * (1 - P) * cornerP0 := by
    dsimp only [G0]
    rw [Matrix.conjTranspose_mul, hc0.1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
    have h1mP2 : (1 - P) * (1 - P) = 1 - P := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel
    calc cornerP0 * (1 - P) * ((1 - P) * cornerP0)
        = cornerP0 * ((1 - P) * (1 - P)) * cornerP0 := by simp [Matrix.mul_assoc]
      _ = cornerP0 * (1 - P) * cornerP0 := by rw [h1mP2]
  have hG3 : G3ᴴ * G3 = cornerPmm * P * cornerPmm := by
    dsimp only [G3]
    rw [Matrix.conjTranspose_mul, hcmmH, hPH]
    calc cornerPmm * P * (P * cornerPmm)
        = cornerPmm * (P * P) * cornerPmm := by simp [Matrix.mul_assoc]
      _ = cornerPmm * P * cornerPmm := by rw [hP2]
  -- `Tr(G0ᴴ G0) + Tr(G3ᴴ G3) = h`
  have htr_sum : ((G0ᴴ * G0).trace).re + ((G3ᴴ * G3).trace).re = h := by
    have ht0 : (G0ᴴ * G0).trace = 4 - (P * cornerP0).trace := by
      rw [hG0, Matrix.trace_mul_comm (cornerP0 * (1 - P)), ← Matrix.mul_assoc,
        Matrix.mul_assoc cornerP0, ← Matrix.mul_assoc cornerP0, hc0.2.1, mul_sub, Matrix.mul_one,
        Matrix.trace_sub, hc0.2.2.1, Matrix.trace_mul_comm cornerP0 P]
    have ht3 : (G3ᴴ * G3).trace = (P * cornerPmm).trace := by
      rw [hG3, Matrix.trace_mul_comm (cornerPmm * P), ← Matrix.mul_assoc, hcmm2,
        Matrix.trace_mul_comm cornerPmm P]
    have hm01 : m 0 + m 1 = 2 * ((P * cornerP0).trace).re - 2 * ((P * cornerPmm).trace).re := by
      have hZ := hc0.2.2.2.2.1
      have hC : (P * pauliSiteN 4 0 3).trace + (P * pauliSiteN 4 1 3).trace =
          2 * (P * cornerP0).trace - 2 * (P * cornerPmm).trace := by
        rw [← Matrix.trace_add, ← mul_add, hZ, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
          mul_sub, Matrix.trace_sub]; ring
      have hre := congrArg Complex.re hC
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat] at hre
      dsimp only [m]; linarith
    rw [ht0, ht3, Complex.sub_re]
    have h4re : ((4 : ℂ)).re = 4 := rfl
    rw [h4re]; dsimp only [h]; linarith
  -- `cornerP0` and `cornerPmm` commute with `pauliSiteN 4 k a` for `k ∈ {2, 3}`
  have hcomm_diag : ∀ (D : M4) (d : Bool → Bool → ℂ),
      (∀ x y : Q4, D x y = if x = y then d (x 0) (x 1) else 0) →
      ∀ k : Fin 4, (k = 2 ∨ k = 3) → ∀ a : Fin 4,
      D * pauliSiteN 4 k a = pauliSiteN 4 k a * D := by
    intro D d hD k hk a
    have h0k : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
    have h1k : (1 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
    ext x y
    simp only [Matrix.mul_apply, hD]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp only [↓reduceIte]
      by_cases h01 : x 0 = y 0 ∧ x 1 = y 1
      · rw [h01.1, h01.2]; ring
      · have hz : pauliSiteN 4 k a x y = 0 := by
          by_cases h0 : x 0 = y 0
          · have h1 : x 1 ≠ y 1 := fun h => h01 ⟨h0, h⟩
            exact pauli4_zero_of_site _ x y 1 (by
              have hs1 : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 1 = 0 := by simp [h1k]
              rw [hs1]; exact pauli1_eq_zero_of_ne_iz 0 (x 1) (y 1) h1 (Or.inl rfl))
          · exact pauli4_zero_of_site _ x y 0 (by
              have hs0 : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 0 = 0 := by simp [h0k]
              rw [hs0]; exact pauli1_eq_zero_of_ne_iz 0 (x 0) (y 0) h0 (Or.inl rfl))
        rw [hz, mul_zero, zero_mul]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ y) h
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hcomm0 : ∀ k : Fin 4, (k = 2 ∨ k = 3) → ∀ a : Fin 4,
      cornerP0 * pauliSiteN 4 k a = pauliSiteN 4 k a * cornerP0 := fun k hk a =>
    hcomm_diag cornerP0 (fun b0 b1 => if b0 = false ∧ b1 = false then 1 else 0)
      (fun x y => by simp only [cornerP0, Matrix.diagonal_apply]) k hk a
  have hcomm3 : ∀ k : Fin 4, (k = 2 ∨ k = 3) → ∀ a : Fin 4,
      cornerPmm * pauliSiteN 4 k a = pauliSiteN 4 k a * cornerPmm := fun k hk a =>
    hcomm_diag cornerPmm (fun b0 b1 => if b0 = true ∧ b1 = true then 1 else 0)
      (fun x y => by simp only [cornerPmm, Matrix.diagonal_apply]) k hk a
  -- For `k ∈ {2, 3}`, `Tr(P * (Z_0 Z_1 Z_k)) + m k = 2 * Tr((G3ᴴ G3 - G0ᴴ G0) * Z_k)`
  have hsite_bound : ∀ k : Fin 4, (k = 2 ∨ k = 3) →
      let w3 : W4 := Function.update (Function.update (Function.update (fun _ => 0) 0 3) 1 3) k 3
      max 0 (m k - 2 * h) ^ 2 ≤ ‖(pauli4 w3 * P).trace‖ ^ 2 := by
    intro k hk
    dsimp only
    set w3 : W4 := Function.update (Function.update (Function.update (fun _ => 0) 0 3) 1 3) k 3
    have hP0Z : (cornerP0 * pauliSiteN 4 k 3).trace = 0 := by
      have hre : ((cornerP0 * pauliSiteN 4 k 3).trace).re = 0 := by
        rcases hk with rfl | rfl
        · exact hc0.2.2.2.2.2.2.2.2.1
        · exact hc0.2.2.2.2.2.2.2.2.2.1
      have him : ((cornerP0 * pauliSiteN 4 k 3).trace).im = 0 := by
        have hH : (cornerP0 * pauliSiteN 4 k 3).trace = star ((cornerP0 * pauliSiteN 4 k 3).trace) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm,
            hc0.1, Matrix.trace_mul_comm]
        have := congrArg Complex.im hH
        simp at this; linarith
      exact Complex.ext hre him
    have hdiff_tr : (P * pauli4 w3).trace + (P * pauliSiteN 4 k 3).trace =
        (2 : ℂ) * ((G3ᴴ * G3 * pauliSiteN 4 k 3).trace - (G0ᴴ * G0 * pauliSiteN 4 k 3).trace) := by
      have h1 := Z0Z1_add_site_eq k hk 3
      have h2 : (P * (pauli4 w3 + pauliSiteN 4 k 3)).trace =
          (2 : ℂ) * (P * ((cornerP0 + cornerPmm) * pauliSiteN 4 k 3)).trace := by
        rw [h1, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      rw [mul_add, Matrix.trace_add] at h2
      rw [h2]
      apply congrArg ((2 : ℂ) * ·)
      have ht0 : (G0ᴴ * G0 * pauliSiteN 4 k 3).trace =
          (cornerP0 * pauliSiteN 4 k 3).trace - (P * cornerP0 * pauliSiteN 4 k 3).trace := by
        calc (G0ᴴ * G0 * pauliSiteN 4 k 3).trace
            = (cornerP0 * (1 - P) * (cornerP0 * pauliSiteN 4 k 3)).trace := by
              rw [hG0, Matrix.mul_assoc]
          _ = (cornerP0 * (1 - P) * (pauliSiteN 4 k 3 * cornerP0)).trace := by
              rw [hcomm0 k hk 3]
          _ = (cornerP0 * (cornerP0 * (1 - P) * pauliSiteN 4 k 3)).trace := by
              rw [← Matrix.mul_assoc (cornerP0 * (1 - P)), Matrix.trace_mul_comm _ cornerP0]
          _ = ((cornerP0 * cornerP0) * (1 - P) * pauliSiteN 4 k 3).trace := by
              simp only [Matrix.mul_assoc]
          _ = (cornerP0 * (1 - P) * pauliSiteN 4 k 3).trace := by
              rw [hc0.2.1]
          _ = (cornerP0 * pauliSiteN 4 k 3).trace - (cornerP0 * P * pauliSiteN 4 k 3).trace := by
              rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.trace_sub]
          _ = (cornerP0 * pauliSiteN 4 k 3).trace - (P * cornerP0 * pauliSiteN 4 k 3).trace := by
              have hsw : (cornerP0 * P * pauliSiteN 4 k 3).trace = (P * cornerP0 * pauliSiteN 4 k 3).trace := by
                calc (cornerP0 * P * pauliSiteN 4 k 3).trace
                    = (P * (pauliSiteN 4 k 3 * cornerP0)).trace := by
                      rw [Matrix.mul_assoc cornerP0, Matrix.trace_mul_comm cornerP0, Matrix.mul_assoc]
                  _ = (P * (cornerP0 * pauliSiteN 4 k 3)).trace := by rw [← hcomm0 k hk 3]
                  _ = (P * cornerP0 * pauliSiteN 4 k 3).trace := by rw [← Matrix.mul_assoc]
              rw [hsw]
      have ht3 : (G3ᴴ * G3 * pauliSiteN 4 k 3).trace = (P * cornerPmm * pauliSiteN 4 k 3).trace := by
        calc (G3ᴴ * G3 * pauliSiteN 4 k 3).trace
            = (cornerPmm * P * (cornerPmm * pauliSiteN 4 k 3)).trace := by
              rw [hG3, Matrix.mul_assoc]
          _ = (cornerPmm * P * (pauliSiteN 4 k 3 * cornerPmm)).trace := by
              rw [hcomm3 k hk 3]
          _ = (cornerPmm * (cornerPmm * P * pauliSiteN 4 k 3)).trace := by
              rw [← Matrix.mul_assoc (cornerPmm * P), Matrix.trace_mul_comm _ cornerPmm]
          _ = ((cornerPmm * cornerPmm) * P * pauliSiteN 4 k 3).trace := by
              simp only [Matrix.mul_assoc]
          _ = (cornerPmm * P * pauliSiteN 4 k 3).trace := by
              rw [hcmm2]
          _ = (P * (pauliSiteN 4 k 3 * cornerPmm)).trace := by
              rw [Matrix.mul_assoc cornerPmm, Matrix.trace_mul_comm cornerPmm, Matrix.mul_assoc]
          _ = (P * (cornerPmm * pauliSiteN 4 k 3)).trace := by
              rw [← hcomm3 k hk 3]
          _ = (P * cornerPmm * pauliSiteN 4 k 3).trace := by
              rw [← Matrix.mul_assoc]
      rw [ht0, ht3, hP0Z, zero_sub, sub_neg_eq_add, add_mul, mul_add, Matrix.trace_add,
        Matrix.mul_assoc P cornerP0, Matrix.mul_assoc P cornerPmm, add_comm]
    have hre := congrArg Complex.re hdiff_tr
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hre
    have hb0 : |((G0ᴴ * G0 * pauliSiteN 4 k 3).trace).re| ≤ ((G0ᴴ * G0).trace).re := by
      have hsq := psd_bloch_norm_le_trace G0 k
      have htr_nn : 0 ≤ ((G0ᴴ * G0).trace).re := by
        rw [← hsNormSq_eq_trace_re]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq3 : (((G0ᴴ * G0 * pauliSiteN 4 k 3).trace).re) ^ 2 ≤ (((G0ᴴ * G0).trace).re) ^ 2 :=
        le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) hsq
      exact abs_le_of_sq_le_sq_nonneg htr_nn hsq3
    have hb3 : |((G3ᴴ * G3 * pauliSiteN 4 k 3).trace).re| ≤ ((G3ᴴ * G3).trace).re := by
      have hsq := psd_bloch_norm_le_trace G3 k
      have htr_nn : 0 ≤ ((G3ᴴ * G3).trace).re := by
        rw [← hsNormSq_eq_trace_re]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq3 : (((G3ᴴ * G3 * pauliSiteN 4 k 3).trace).re) ^ 2 ≤ (((G3ᴴ * G3).trace).re) ^ 2 :=
        le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) hsq
      exact abs_le_of_sq_le_sq_nonneg htr_nn hsq3
    have habs : |((P * pauli4 w3).trace).re + m k| ≤ 2 * h := by
      rw [hre]
      have h1 : |2 * (((G3ᴴ * G3 * pauliSiteN 4 k 3).trace).re -
          ((G0ᴴ * G0 * pauliSiteN 4 k 3).trace).re)| ≤
          2 * (|((G3ᴴ * G3 * pauliSiteN 4 k 3).trace).re| +
               |((G0ᴴ * G0 * pauliSiteN 4 k 3).trace).re|) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := abs_sub ((G3ᴴ * G3 * pauliSiteN 4 k 3).trace).re ((G0ᴴ * G0 * pauliSiteN 4 k 3).trace).re
        linarith
      linarith [h1, hb0, hb3, htr_sum]
    have hre_ge : m k - 2 * h ≤ -((P * pauli4 w3).trace).re := by
      rw [abs_le] at habs; linarith
    have hmax_le : max 0 (m k - 2 * h) ^ 2 ≤ (((P * pauli4 w3).trace).re) ^ 2 := by
      by_cases hm : m k - 2 * h ≤ 0
      · rw [max_eq_left hm, zero_pow two_ne_zero]; exact sq_nonneg _
      · push Not at hm
        rw [max_eq_right (le_of_lt hm)]
        exact sq_le_sq_of_nonneg_le_neg (le_of_lt hm) hre_ge
    have hnorm_ge : (((P * pauli4 w3).trace).re) ^ 2 ≤ ‖(pauli4 w3 * P).trace‖ ^ 2 := by
      rw [Matrix.trace_mul_comm (pauli4 w3) P, Complex.sq_norm, Complex.normSq_apply, sq]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    exact le_trans hmax_le hnorm_ge
  let w2 : W4 := Function.update (Function.update (Function.update (fun _ => 0) 0 3) 1 3) 2 3
  let w3 : W4 := Function.update (Function.update (Function.update (fun _ => 0) 0 3) 1 3) 3 3
  have hw2_mem : w2 ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
  have hw3_mem : w3 ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
  have hne : w2 ≠ w3 := by decide
  have hsub : ({w2, w3} : Finset W4) ⊆ Finset.univ.filter (fun w : W4 => pauliWeight w = 3) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hw2_mem
    · exact hw3_mem
  have hsum_le : ‖(pauli4 w2 * P).trace‖ ^ 2 + ‖(pauli4 w3 * P).trace‖ ^ 2 ≤ A_sec 3 P := by
    unfold A_sec
    calc ‖(pauli4 w2 * P).trace‖ ^ 2 + ‖(pauli4 w3 * P).trace‖ ^ 2
        = ∑ w ∈ ({w2, w3} : Finset W4), ‖(pauli4 w * P).trace‖ ^ 2 := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3), ‖(pauli4 w * P).trace‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have h2 := hsite_bound 2 (Or.inl rfl)
  have h3 := hsite_bound 3 (Or.inr rfl)
  linarith

/-! ## Section 5: Intrinsic Residual One-Body Bound & Parity-Resolved Corner Theorem -/

/-- Helper: trace of `P * (Z_0 - Z_1) = 2 * (Tr(P_{01}) - Tr(P_{10}))`. -/
lemma Z0_sub_Z1_apply (x y : Q4) :
    (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) x y =
      if x = y then
        (if isBlk01 x then (2 : ℂ) else if isBlk10 x then -2 else 0)
      else 0 := by
  have hZ : ∀ k : Fin 4, pauliSiteN 4 k 3 x y =
      if x = y then (if x k then (-1 : ℂ) else 1) else 0 := by
    intro k
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, pauliSiteN, pauliN]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase k,
          pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j) (x j) (x j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp [pauli1]
      rw [hrest, mul_one]; cases x k <;> simp [pauli1]
    · simp only [hxy, ↓reduceIte, pauliSiteN, pauliN]
      have hex : ∃ j : Fin 4, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self]; cases hxj : x j <;> cases hyj : y j <;> simp_all [pauli1]
      · rw [Function.update_of_ne hjk]; simp [pauli1, hj]
  rw [Matrix.sub_apply, hZ 0, hZ 1]
  by_cases hxy : x = y
  · subst hxy; clear hZ; simp only [↓reduceIte, isBlk01, isBlk10]
    have haux : ∀ a b : Bool,
        ((if a = true then (-1 : ℂ) else 1) - if b = true then -1 else 1) =
        if (!a && b) = true then 2 else if (a && !b) = true then -2 else 0 := by
      intro a b; cases a <;> cases b <;> norm_num
    exact haux (x 0) (x 1)
  · simp [hxy]

end IsotropicZeroErrorSchmidt.ParityCorner
