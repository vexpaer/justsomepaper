import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import SpinFlipEnvelope
import SpinFlipRankClipping
import ShiftedSpinFlipThm1
import ShiftedSpinFlipCertificate
import CornerCompressionThm1
import CornerCompressionCertificate
import ParityCornerCore
import ParityCornerThm1
import ParityCornerTree

open scoped Matrix BigOperators
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip

namespace IsotropicZeroErrorSchmidt.ParityCorner

/-! ## Section 2: Soundness of `qCheckZ`, `pairMaxQuadZ`, `computeB1Hi`, `computeA3Lb`, `checkProj`, and `checkTree` -/

noncomputable section

private lemma pairMaxQuadZ_sound (a b0 b1 l0 h0 l1 h1 : ℤ) (x y : ℝ)
    (ha : 0 ≤ a)
    (hx0 : (l0 : ℝ) ≤ x) (hx1 : x ≤ (h0 : ℝ))
    (hy0 : (l1 : ℝ) ≤ y) (hy1 : y ≤ (h1 : ℝ))
    (hsum : x + y ≤ 8 * (cD : ℝ)) :
    ((a : ℝ) * x ^ 2 + (b0 : ℝ) * x) + ((a : ℝ) * y ^ 2 + (b1 : ℝ) * y) ≤
      (pairMaxQuadZ a b0 b1 l0 h0 l1 h1 : ℝ) := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hcv := ShiftedSpinFlip.convex_quad_pair_vertex_bound
    (a : ℝ) (b0 : ℝ) (b1 : ℝ) (8 * (cD : ℝ))
    (l0 : ℝ) (h0 : ℝ) (l1 : ℝ) (h1 : ℝ) x y haR hx0 hx1 hy0 hy1 hsum
  have heval : ∀ (b m : ℤ), (a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) = (evalQuadZ a b m : ℝ) := by
    intro b m; unfold evalQuadZ; push_cast; ring
  have hpair_eq : (pairMaxQuadZ a b0 b1 l0 h0 l1 h1 : ℝ) =
      max
        (max ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
             ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ)))
        (max
          (if (l1 : ℝ) ≤ 8 * (cD : ℝ) - (h0 : ℝ) then
            max ((evalQuadZ a b0 h0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
                ((evalQuadZ a b0 h0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - h0)) : ℝ))
           else
            max ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
                ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ)))
          (if 8 * (cD : ℝ) - (h0 : ℝ) ≤ (h1 : ℝ) then
            max ((evalQuadZ a b0 (8 * cD - max l1 (8 * cD - h0)) : ℝ) +
                 (evalQuadZ a b1 (max l1 (8 * cD - h0)) : ℝ))
                ((evalQuadZ a b0 (8 * cD - min h1 (8 * cD - l0)) : ℝ) +
                 (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ))
           else
            max ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 l1 : ℝ))
                ((evalQuadZ a b0 l0 : ℝ) + (evalQuadZ a b1 (min h1 (8 * cD - l0)) : ℝ)))) := by
    unfold pairMaxQuadZ
    have hc1 : l1 ≤ 8 * cD - h0 ↔ (l1 : ℝ) ≤ 8 * (cD : ℝ) - (h0 : ℝ) := by exact_mod_cast Iff.rfl
    have hc2 : 8 * cD - h0 ≤ h1 ↔ 8 * (cD : ℝ) - (h0 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast Iff.rfl
    simp only [Int.cast_max, Int.cast_add]
    congr 1; congr 1
    · by_cases h : l1 ≤ 8 * cD - h0
      · simp only [h, hc1.mp h, ↓reduceIte, Int.cast_max, Int.cast_add]
      · simp only [h, mt hc1.mpr h, ↓reduceIte, Int.cast_max, Int.cast_add]
    · by_cases h : 8 * cD - h0 ≤ h1
      · simp only [h, hc2.mp h, ↓reduceIte, Int.cast_max, Int.cast_add]
      · simp only [h, mt hc2.mpr h, ↓reduceIte, Int.cast_max, Int.cast_add]
  rw [hpair_eq]
  rw [← heval b0 l0, ← heval b1 l1, ← heval b1 (min h1 (8 * cD - l0)),
      ← heval b0 h0, ← heval b1 (min h1 (8 * cD - h0)),
      ← heval b0 (8 * cD - max l1 (8 * cD - h0)), ← heval b1 (max l1 (8 * cD - h0)),
      ← heval b0 (8 * cD - min h1 (8 * cD - l0))]
  push_cast
  exact hcv

private lemma qCheckZ_sound (q_int l0 l1 l2 l3 : ℤ) (m0 m1 m2 m3 q : ℝ)
    (hq_nn : 0 ≤ q)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hchk : qCheckZ q_int l0 l1 l2 l3 = true) :
    0 ≤ (q_int : ℝ) ∧ (q_int : ℝ) ≤ 1024 * q := by
  unfold qCheckZ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hq0, hl0_nn⟩, hl1_nn⟩, hl2_nn⟩, hl3_nn⟩, hcase⟩
  have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
  refine ⟨hqR, ?_⟩
  rcases hcase with (hqz | hlin) | hquad
  · subst hqz; simp; linarith
  · have hlinR : (q_int : ℝ) ≤ (l0 : ℝ) + (l1 : ℝ) + (l2 : ℝ) + (l3 : ℝ) - 9 * 1024 := by
      have : ((q_int : ℤ) : ℝ) ≤ ((l0 + l1 + l2 + l3 - 9 * cD : ℤ) : ℝ) := by exact_mod_cast hlin
      simp only [cD] at this; push_cast at this; linarith
    linarith
  · have hq_cast : 856 * (1024 : ℝ) ^ 2 + 32 * 1024 * (q_int : ℝ) + 18 * (q_int : ℝ) ^ 2 ≤
        25 * ((l0 : ℝ) ^ 2 + (l1 : ℝ) ^ 2 + (l2 : ℝ) ^ 2 + (l3 : ℝ) ^ 2) := by
      have : ((856 * cD2 + 32 * cD * q_int + 18 * q_int * q_int : ℤ) : ℝ) ≤
          ((25 * (l0 * l0 + l1 * l1 + l2 * l2 + l3 * l3) : ℤ) : ℝ) := by exact_mod_cast hquad
      simp only [cD, cD2] at this; push_cast at this; nlinarith
    have hl0R : (0 : ℝ) ≤ (l0 : ℝ) := by exact_mod_cast hl0_nn
    have hl1R : (0 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1_nn
    have hl2R : (0 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl2_nn
    have hl3R : (0 : ℝ) ≤ (l3 : ℝ) := by exact_mod_cast hl3_nn
    have hl_sq : (l0 : ℝ) ^ 2 + (l1 : ℝ) ^ 2 + (l2 : ℝ) ^ 2 + (l3 : ℝ) ^ 2 ≤
        (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) := by nlinarith
    have hbp_sc : 25 * ((1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2)) ≤
        856 * (1024 : ℝ) ^ 2 + 32 * 1024 * (1024 * q) + 18 * (1024 * q) ^ 2 := by nlinarith
    have hdiff : 32 * 1024 * (q_int : ℝ) + 18 * (q_int : ℝ) ^ 2 ≤
        32 * 1024 * (1024 * q) + 18 * (1024 * q) ^ 2 := by linarith
    have hfac : ((q_int : ℝ) - 1024 * q) * (32 * 1024 + 18 * ((q_int : ℝ) + 1024 * q)) ≤ 0 := by
      nlinarith
    have hpos : 0 < 32 * 1024 + 18 * ((q_int : ℝ) + 1024 * q) := by linarith
    nlinarith


private lemma computeB1Hi_sound (l0 l1 h0 h1 h2 h3 : ℤ) (m0 m1 m2 m3 : ℝ)
    (hm0 : m1 ≤ m0) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hc2 : m0 + m1 ≤ 8)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ)) :
    let h : ℝ := (8 - (m0 + m1)) / 2
    let H : ℤ := max 0 (8 * cD - l0 - l1)
    (1024 : ℝ) ^ 2 * max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
                         (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2) ≤
      (computeB1Hi l1 h0 h1 h2 h3 H : ℝ) := by
  dsimp only
  set h : ℝ := (8 - (m0 + m1)) / 2
  set H : ℤ := max 0 (8 * cD - l0 - l1)
  have hH_ge : 1024 * (2 * h) ≤ (H : ℝ) := by
    have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (H : ℝ) := by
      simp only [H, cD, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_max_right _ _
    have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
    rw [hcD] at h1
    dsimp only [h]; linarith only [h1, hl0, hl1]
  have hh_nn : 0 ≤ h := by dsimp only [h]; linarith only [hc2]
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := by
    simp only [H, Int.cast_max, Int.cast_zero]; exact le_max_left _ _
  unfold computeB1Hi
  simp only [cD, Int.cast_max, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · have hdivZ : ((h0 - l1) * (h0 - l1) : ℤ) ≤ 2 * (((h0 - l1) * (h0 - l1) + 1) / 2) := by omega
    have hdivR : ((h0 : ℝ) - (l1 : ℝ)) ^ 2 ≤ 2 * ((((h0 - l1) * (h0 - l1) + 1) / 2 : ℤ) : ℝ) := by
      have h' : (((h0 - l1) * (h0 - l1) : ℤ) : ℝ) ≤ ((2 * (((h0 - l1) * (h0 - l1) + 1) / 2) : ℤ) : ℝ) := by
        exact_mod_cast hdivZ
      push_cast at h'; nlinarith only [h']
    have hm01_sq : (1024 * (m0 - m1)) ^ 2 ≤ ((h0 : ℝ) - (l1 : ℝ)) ^ 2 := by
      have h01_nn : 0 ≤ 1024 * (m0 - m1) := by linarith only [hm0]
      have h01_le : 1024 * (m0 - m1) ≤ (h0 : ℝ) - (l1 : ℝ) := by linarith only [hh0, hl1]
      nlinarith only [h01_nn, h01_le]
    have hm2_sq : (1024 * m2) ^ 2 ≤ (h2 : ℝ) * (h2 : ℝ) := by nlinarith only [hm2, hh2]
    have hm3_sq : (1024 * m3) ^ 2 ≤ (h3 : ℝ) * (h3 : ℝ) := by nlinarith only [hm3, hh3]
    nlinarith only [hdivR, hm01_sq, hH_ge, hm2_sq, hm3_sq]
  · have hd1 : (1024 * (4 - m1)) ^ 2 ≤
        max ((4 * (1024 : ℝ) - (l1 : ℝ)) * (4 * 1024 - (l1 : ℝ)))
            ((4 * (1024 : ℝ) - (h1 : ℝ)) * (4 * 1024 - (h1 : ℝ))) := by
      by_cases hsign : 0 ≤ 4 - m1
      · refine le_trans ?_ (le_max_left _ _)
        have : 1024 * (4 - m1) ≤ 4 * 1024 - (l1 : ℝ) := by linarith only [hl1]
        nlinarith only [hsign, this]
      · refine le_trans ?_ (le_max_right _ _)
        have : 4 * 1024 - (h1 : ℝ) ≤ 1024 * (4 - m1) := by linarith only [hh1]
        nlinarith only [hsign, this]
    have hm2h_nn : 0 ≤ 1024 * (m2 + 2 * h) := by linarith only [hm2, hh_nn]
    have hm2h_le : 1024 * (m2 + 2 * h) ≤ (h2 : ℝ) + (H : ℝ) := by linarith only [hh2, hH_ge]
    have hm2h_sq : (1024 * (m2 + 2 * h)) ^ 2 ≤ ((h2 : ℝ) + (H : ℝ)) * ((h2 : ℝ) + (H : ℝ)) := by
      nlinarith only [hm2h_nn, hm2h_le]
    have hm3h_nn : 0 ≤ 1024 * (m3 + 2 * h) := by linarith only [hm3, hh_nn]
    have hm3h_le : 1024 * (m3 + 2 * h) ≤ (h3 : ℝ) + (H : ℝ) := by linarith only [hh3, hH_ge]
    have hm3h_sq : (1024 * (m3 + 2 * h)) ^ 2 ≤ ((h3 : ℝ) + (H : ℝ)) * ((h3 : ℝ) + (H : ℝ)) := by
      nlinarith only [hm3h_nn, hm3h_le]
    nlinarith only [hd1, hm2h_sq, hm3h_sq]

private lemma computeA3Lb_sound (l0 l1 l2 l3 : ℤ) (m0 m1 m2 m3 : ℝ)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3) :
    let h : ℝ := (8 - (m0 + m1)) / 2
    let H : ℤ := max 0 (8 * cD - l0 - l1)
    (computeA3Lb l2 l3 H : ℝ) ≤
      (1024 : ℝ) ^ 2 * (max 0 (m2 - 2 * h) ^ 2 + max 0 (m3 - 2 * h) ^ 2) := by
  dsimp only
  set h : ℝ := (8 - (m0 + m1)) / 2
  set H : ℤ := max 0 (8 * cD - l0 - l1)
  have hH_ge : 1024 * (2 * h) ≤ (H : ℝ) := by
    have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (H : ℝ) := by
      simp only [H, cD, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_max_right _ _
    have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
    rw [hcD] at h1
    dsimp only [h]; linarith only [h1, hl0, hl1]
  have hd2 : max (0 : ℝ) ((l2 : ℝ) - (H : ℝ)) ≤ 1024 * max 0 (m2 - 2 * h) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1024), mul_zero]
    exact max_le (le_max_left _ _) (le_trans (by linarith only [hl2, hH_ge]) (le_max_right _ _))
  have hd3 : max (0 : ℝ) ((l3 : ℝ) - (H : ℝ)) ≤ 1024 * max 0 (m3 - 2 * h) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1024), mul_zero]
    exact max_le (le_max_left _ _) (le_trans (by linarith only [hl3, hH_ge]) (le_max_right _ _))
  unfold computeA3Lb
  simp only [Int.cast_add, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_sub]
  have h2nn : (0 : ℝ) ≤ max 0 ((l2 : ℝ) - (H : ℝ)) := le_max_left _ _
  have h3nn : (0 : ℝ) ≤ max 0 ((l3 : ℝ) - (H : ℝ)) := le_max_left _ _
  nlinarith only [hd2, hd3, h2nn, h3nn]

/-- **Soundness of witness-verified parity-resolved projector steps**:
If `checkProjStepList a_hi dist b1_hi e e4 eo r_dist q_cur steps = some qf` and the point violates
the target bound `3138/100`, then every Theorem 1 step produces a valid lower bound
`0 ≤ qf ≤ 1024 * q`. -/
theorem checkProjSteps_sound (a_hi dist b1_hi e e4 eo r_dist : ℤ)
    (steps : List (ℤ × ℤ)) (q_cur qf : ℤ)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ))
    (hdist : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ))
    (hB1_hi :
      let h : ℝ := (8 - (m0 + m1)) / 2
      (1024 : ℝ) ^ 2 * max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
                           (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2) ≤ (b1_hi : ℝ))
    (he_nn : 0 ≤ (e : ℝ))
    (he_ge : 1024 * (4 * Real.sqrt (2 * ((8 - (m0 + m1)) / 2))) ≤ (e : ℝ))
    (he4_nn : 0 ≤ (e4 : ℝ))
    (he4_ge :
      let h : ℝ := (8 - (m0 + m1)) / 2
      1024 * min (4 * Real.sqrt (2 * h))
                 (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)) ≤ (e4 : ℝ))
    (heo_nn : 0 ≤ (eo : ℝ))
    (heo_ge :
      let h : ℝ := (8 - (m0 + m1)) / 2
      1024 * min (4 * Real.sqrt (2 * h))
                 (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)) ≤ (eo : ℝ))
    (hrd_nn : 0 ≤ (r_dist : ℝ)) (hrd_ge : (dist : ℝ) ≤ (r_dist : ℝ) ^ 2)
    (hT1 :
      let h : ℝ := (8 - (m0 + m1)) / 2
      let z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
      let E : ℝ := 4 * Real.sqrt (2 * h)
      let E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let B1 : ℝ := max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
                        (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + Eo) ^ 2)
      let U_1 : ℝ := min 4 (min U_o (min B1 ((z + E) ^ 2)))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E4) ≤ q)
    (hfail : 3138 / 100 < (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2)
    (hq_cur_nn : 0 ≤ (q_cur : ℝ)) (hq_cur_le : (q_cur : ℝ) ≤ 1024 * q)
    (hchk : checkProjStepList a_hi dist b1_hi e e4 eo r_dist q_cur steps = some qf) :
    0 ≤ (qf : ℝ) ∧ (qf : ℝ) ≤ 1024 * q := by
  induction steps generalizing q_cur with
  | nil =>
    simp only [checkProjStepList, Option.some.injEq] at hchk
    subst hchk
    exact ⟨hq_cur_nn, hq_cur_le⟩
  | cons st rest ih =>
    rcases st with ⟨r_odd, q_new⟩
    unfold checkProjStepList at hchk
    split at hchk
    · rename_i hcond1
      dsimp only at hchk
      split at hchk
      · rename_i hcond2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2
        rcases hcond1 with ⟨⟨hro_nn, hqn_nn⟩, ha3_ineq⟩
        have hroR : (0 : ℝ) ≤ (r_odd : ℝ) := by exact_mod_cast hro_nn
        have hqnR : (0 : ℝ) ≤ (q_new : ℝ) := by exact_mod_cast hqn_nn
        have ha3_cast : (388476 : ℝ) * (100 * 648000 * (a_hi : ℝ) - 3138 * 648000 * 1048576 -
            100 * 3672157 * (q_cur : ℝ) ^ 2) ≤
            100 * 648000 * 434515 * ((r_odd : ℝ) ^ 2 - (dist : ℝ)) := by
          have h' : ((cM * (cTD * cHM * a_hi - cTN * cHM * cD2 - cTD * cHN * q_cur * q_cur) : ℤ) : ℝ) ≤
              ((cTD * cHM * cN * (r_odd * r_odd - dist) : ℤ) : ℝ) := by exact_mod_cast ha3_ineq
          simp only [cM, cTD, cHM, cTN, cD2, cHN, cN] at h'
          push_cast at h'; nlinarith only [h']
        have hqsq : (q_cur : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith only [hq_cur_nn, hq_cur_le, hq_nn]
        have hA3_lt : (1024 : ℝ) ^ 2 * A3 ≤ (r_odd : ℝ) ^ 2 - (dist : ℝ) := by
          have hbet : betaVal = 434515 / 388476 := rfl
          have hgam : gammaVal = 3672157 / 648000 := rfl
          rw [hbet, hgam] at hfail
          nlinarith only [ha3_cast, hA1_hi, hqsq, hfail]
        set h : ℝ := (8 - (m0 + m1)) / 2
        set z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
        set E : ℝ := 4 * Real.sqrt (2 * h)
        set E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
        set Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
        set B1 : ℝ := max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
                          (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2)
        set U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + Eo) ^ 2)
        set U_1 : ℝ := min 4 (min U_o (min B1 ((z + E) ^ 2)))
        have hz_sq : z ^ 2 = (m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hro_ge : 1024 * Real.sqrt (z ^ 2 + A3) ≤ (r_odd : ℝ) := by
          have h1 : (1024 * Real.sqrt (z ^ 2 + A3)) ^ 2 ≤ (r_odd : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), hz_sq]; linarith only [hdist, hA3_lt]
          nlinarith only [h1, hroR, Real.sqrt_nonneg (z ^ 2 + A3)]
        have hrd_z : 1024 * z ≤ (r_dist : ℝ) := by
          have h1 : (1024 * z) ^ 2 ≤ (r_dist : ℝ) ^ 2 := by
            rw [mul_pow, hz_sq]; linarith only [hdist, hrd_ge]
          nlinarith only [h1, hrd_nn, Real.sqrt_nonneg ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)]
        have hEo_nn : 0 ≤ Eo := le_min (by positivity) (by positivity)
        set u_o : ℤ := min (8 * cD2) ((r_odd + eo) * (r_odd + eo))
        set u_1 : ℤ := min (4 * cD2) (min u_o (min b1_hi ((r_dist + e) * (r_dist + e))))
        have hUo_le : (1024 : ℝ) ^ 2 * U_o ≤ (u_o : ℝ) := by
          simp only [u_o, cD2, Int.cast_min, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
          refine le_min ?_ ?_
          · have : U_o ≤ 8 := min_le_left _ _; linarith only [this]
          · have h1 : U_o ≤ (Real.sqrt (z ^ 2 + A3) + Eo) ^ 2 := min_le_right _ _
            have h2 : 1024 * (Real.sqrt (z ^ 2 + A3) + Eo) ≤ (r_odd : ℝ) + (eo : ℝ) := by
              linarith only [hro_ge, heo_ge]
            have h3 : 0 ≤ Real.sqrt (z ^ 2 + A3) + Eo := by linarith only [Real.sqrt_nonneg (z ^ 2 + A3), hEo_nn]
            nlinarith only [h1, h2, h3, hroR, heo_nn]
        have hU1_le : (1024 : ℝ) ^ 2 * U_1 ≤ (u_1 : ℝ) := by
          simp only [u_1, cD2, Int.cast_min, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
          refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
          · have : U_1 ≤ 4 := min_le_left _ _; linarith only [this]
          · have : U_1 ≤ U_o := le_trans (min_le_right _ _) (min_le_left _ _); linarith only [this, hUo_le]
          · have : U_1 ≤ B1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            linarith only [this, hB1_hi]
          · have h1 : U_1 ≤ (z + E) ^ 2 :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            have h2 : 1024 * (z + E) ≤ (r_dist : ℝ) + (e : ℝ) := by linarith only [hrd_z, he_ge]
            have h3 : 0 ≤ z + E := by positivity
            nlinarith only [h1, h2, h3, hrd_nn, he_nn]
        have hqnew_cast : 2 * ((q_new : ℝ) + (e4 : ℝ)) ^ 2 ≤
            max (2 * (1024 : ℝ) ^ 2) (18 * (1024 : ℝ) ^ 2 - 2 * (u_1 : ℝ) - (u_o : ℝ)) := by
          have h' : ((2 * (q_new + e4) * (q_new + e4) : ℤ) : ℝ) ≤
              ((max (2 * cD2) (18 * cD2 - 2 * u_1 - u_o) : ℤ) : ℝ) := by exact_mod_cast hcond2
          simp only [cD2, Int.cast_max, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at h'
          rcases le_max_iff.mp h' with h1 | h2
          · exact le_max_of_le_left (by nlinarith only [h1])
          · exact le_max_of_le_right (by nlinarith only [h2])
        have hmax_le : max (2 * (1024 : ℝ) ^ 2) (18 * (1024 : ℝ) ^ 2 - 2 * (u_1 : ℝ) - (u_o : ℝ)) ≤
            2 * (1024 : ℝ) ^ 2 * max 1 (9 - U_1 - U_o / 2) := by
          refine max_le ?_ ?_
          · have : (1 : ℝ) ≤ max 1 (9 - U_1 - U_o / 2) := le_max_left _ _; linarith only [this]
          · have : 9 - U_1 - U_o / 2 ≤ max 1 (9 - U_1 - U_o / 2) := le_max_right _ _
            linarith only [this, hU1_le, hUo_le]
        have hsq_le : ((q_new : ℝ) + (e4 : ℝ)) ^ 2 ≤
            (1024 * Real.sqrt (max 1 (9 - U_1 - U_o / 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_trans (by norm_num) (le_max_left 1 _))]
          have hle := le_trans hqnew_cast hmax_le
          linarith only [hle]
        have hlin_le : (q_new : ℝ) + (e4 : ℝ) ≤ 1024 * Real.sqrt (max 1 (9 - U_1 - U_o / 2)) := by
          have hnn1 : 0 ≤ (q_new : ℝ) + (e4 : ℝ) := by linarith only [hqnR, he4_nn]
          have hnn2 : 0 ≤ 1024 * Real.sqrt (max 1 (9 - U_1 - U_o / 2)) := by positivity
          nlinarith only [hsq_le, hnn1, hnn2]
        have hT1' : Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E4 ≤ q :=
          le_trans (le_max_right _ _) hT1
        have hqn_le : (q_new : ℝ) ≤ 1024 * q := by linarith only [hlin_le, he4_ge, hT1']
        exact ih q_new hqnR hqn_le hchk
      · simp at hchk
    · simp at hchk

private lemma checkProj_sound (l0 l1 h0 h1 h2 h3 a_hi dist sh e e4 eo r_dist q0 qf : ℤ)
    (steps : List (ℤ × ℤ)) (m0 m1 m2 m3 q A3 : ℝ)
    (hm0 : m1 ≤ m0) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hc2 : m0 + m1 ≤ 8)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ))
    (hdist : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ))
    (hT1 :
      let h : ℝ := (8 - (m0 + m1)) / 2
      let z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
      let E : ℝ := 4 * Real.sqrt (2 * h)
      let E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let B1 : ℝ := max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
                        (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + Eo) ^ 2)
      let U_1 : ℝ := min 4 (min U_o (min B1 ((z + E) ^ 2)))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E4) ≤ q)
    (hfail : 3138 / 100 < (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2)
    (hq0_nn : 0 ≤ (q0 : ℝ)) (hq0_le : (q0 : ℝ) ≤ 1024 * q)
    (hchk : checkProj l0 l1 h0 h1 h2 h3 a_hi dist sh e e4 eo r_dist q0 steps = some qf) :
    0 ≤ (qf : ℝ) ∧ (qf : ℝ) ≤ 1024 * q := by
  unfold checkProj at hchk
  set H : ℤ := max 0 (8 * cD - l0 - l1)
  dsimp only at hchk
  split at hchk
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh_nn, he_nn⟩, he4_nn⟩, heo_nn⟩, hrd_nn⟩, hsh_sq⟩, he_sq⟩, he4_disj⟩, heo_disj⟩, hrd_sq⟩
    have hshR : (0 : ℝ) ≤ (sh : ℝ) := by exact_mod_cast hsh_nn
    have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_nn
    have he4R : (0 : ℝ) ≤ (e4 : ℝ) := by exact_mod_cast he4_nn
    have heoR : (0 : ℝ) ≤ (eo : ℝ) := by exact_mod_cast heo_nn
    have hrdR : (0 : ℝ) ≤ (r_dist : ℝ) := by exact_mod_cast hrd_nn
    have hrd_ge : (dist : ℝ) ≤ (r_dist : ℝ) ^ 2 := by
      have h' : ((dist : ℤ) : ℝ) ≤ ((r_dist * r_dist : ℤ) : ℝ) := by exact_mod_cast hrd_sq
      push_cast at h'; nlinarith only [h']
    set h : ℝ := (8 - (m0 + m1)) / 2
    have hh_nn : 0 ≤ h := by dsimp only [h]; linarith only [hc2]
    have hH_ge : 2048 * h ≤ (H : ℝ) := by
      have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (H : ℝ) := by
        simp only [H, cD, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_max_right _ _
      have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
      rw [hcD] at h1
      dsimp only [h]; linarith only [h1, hl0, hl1]
    have hH_nn : (0 : ℝ) ≤ (H : ℝ) := by linarith only [hh_nn, hH_ge]
    have hsh_ge : 2048 * Real.sqrt h ≤ (sh : ℝ) := by
      have h1 : 2 * 1024 * (H : ℝ) ≤ (sh : ℝ) ^ 2 := by
        have h' : ((2 * cD * H : ℤ) : ℝ) ≤ ((sh * sh : ℤ) : ℝ) := by exact_mod_cast hsh_sq
        simp only [cD, Int.cast_mul, Int.cast_ofNat] at h'
        nlinarith only [h']
      have h2 : (2048 * Real.sqrt h) ^ 2 ≤ (sh : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hh_nn]
        nlinarith only [h1, hH_ge]
      nlinarith only [h2, hshR, Real.sqrt_nonneg h]
    have he_ge : 1024 * (4 * Real.sqrt (2 * h)) ≤ (e : ℝ) := by
      have h1 : 16 * (H : ℝ) * 1024 ≤ (e : ℝ) ^ 2 := by
        have h' : ((16 * H * cD : ℤ) : ℝ) ≤ ((e * e : ℤ) : ℝ) := by exact_mod_cast he_sq
        simp only [cD, Int.cast_mul, Int.cast_ofNat] at h'
        nlinarith only [h']
      have h2 : (1024 * (4 * Real.sqrt (2 * h))) ^ 2 ≤ (e : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hh_nn])]
        nlinarith only [h1, hH_ge]
      nlinarith only [h2, heR, Real.sqrt_nonneg (2 * h)]
    have he4_ge : 1024 * min (4 * Real.sqrt (2 * h))
        (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)) ≤ (e4 : ℝ) := by
      rcases he4_disj with hE_alt | hE4_alt
      · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) ?_
        have h1 : 16 * (H : ℝ) * 1024 ≤ (e4 : ℝ) ^ 2 := by
          have h' : ((16 * H * cD : ℤ) : ℝ) ≤ ((e4 * e4 : ℤ) : ℝ) := by exact_mod_cast hE_alt
          simp only [cD, Int.cast_mul, Int.cast_ofNat] at h'
          nlinarith only [h']
        have h2 : (1024 * (4 * Real.sqrt (2 * h))) ^ 2 ≤ (e4 : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hh_nn])]
          nlinarith only [h1, hH_ge]
        nlinarith only [h2, he4R, Real.sqrt_nonneg (2 * h)]
      · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ?_
        have h1 : 8 * (2 * 1024 * (H : ℝ) + (H : ℝ) ^ 2) + 11 * (H : ℝ) * (sh : ℝ) ≤ 2 * (e4 : ℝ) ^ 2 := by
          have h' : ((8 * (2 * cD * H + H * H) + 11 * H * sh : ℤ) : ℝ) ≤ ((2 * e4 * e4 : ℤ) : ℝ) := by
            exact_mod_cast hE4_alt
          simp only [cD, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h'
          nlinarith only [h']
        have hrad_nn : 0 ≤ h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h := by positivity
        have hmul_sh : (2048 * h) * (2048 * Real.sqrt h) ≤ (H : ℝ) * (sh : ℝ) :=
          mul_le_mul hH_ge hsh_ge (by positivity) hH_nn
        have h2 : 2 * (1024 * (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))) ^ 2 ≤
            2 * (e4 : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
          nlinarith only [h1, hH_ge, hh_nn, hmul_sh]
        nlinarith only [h2, he4R, Real.sqrt_nonneg (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)]
    have heo_ge : 1024 * min (4 * Real.sqrt (2 * h))
        (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)) ≤ (eo : ℝ) := by
      rcases heo_disj with hE_alt | hEo_alt
      · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) ?_
        have h1 : 16 * (H : ℝ) * 1024 ≤ (eo : ℝ) ^ 2 := by
          have h' : ((16 * H * cD : ℤ) : ℝ) ≤ ((eo * eo : ℤ) : ℝ) := by exact_mod_cast hE_alt
          simp only [cD, Int.cast_mul, Int.cast_ofNat] at h'
          nlinarith only [h']
        have h2 : (1024 * (4 * Real.sqrt (2 * h))) ^ 2 ≤ (eo : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hh_nn])]
          nlinarith only [h1, hH_ge]
        nlinarith only [h2, heoR, Real.sqrt_nonneg (2 * h)]
      · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) ?_
        have h1 : 16 * 1024 * (H : ℝ) + 2 * (H : ℝ) ^ 2 + 11 * (H : ℝ) * (sh : ℝ) ≤ 2 * (eo : ℝ) ^ 2 := by
          have h' : ((16 * cD * H + 2 * H * H + 11 * H * sh : ℤ) : ℝ) ≤ ((2 * eo * eo : ℤ) : ℝ) := by
            exact_mod_cast hEo_alt
          simp only [cD, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h'
          nlinarith only [h']
        have hrad_nn : 0 ≤ h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h := by positivity
        have hmul_sh : (2048 * h) * (2048 * Real.sqrt h) ≤ (H : ℝ) * (sh : ℝ) :=
          mul_le_mul hH_ge hsh_ge (by positivity) hH_nn
        have h2 : 2 * (1024 * (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))) ^ 2 ≤
            2 * (eo : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
          nlinarith only [h1, hH_ge, hh_nn, hmul_sh]
        nlinarith only [h2, heoR, Real.sqrt_nonneg (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)]
    have hB1_hi := computeB1Hi_sound l0 l1 h0 h1 h2 h3 m0 m1 m2 m3 hm0 hm2 hm3 hc2 hl0 hl1 hh0 hh1 hh2 hh3
    exact checkProjSteps_sound a_hi dist (computeB1Hi l1 h0 h1 h2 h3 H) e e4 eo r_dist steps q0 qf
      m0 m1 m2 m3 q A3 hq_nn hA3_nn hA1_hi hdist hB1_hi heR he_ge he4R he4_ge heoR heo_ge
      hrdR hrd_ge hT1 hfail hq0_nn hq0_le hchk
  · simp at hchk
set_option maxHeartbeats 800000 in
private lemma shiftLeafCheck_sound (l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hc2 : m0 + m1 ≤ 8)
    (hqf_nn : 0 ≤ (qf : ℝ)) (hqf_le : (qf : ℝ) ≤ 1024 * q)
    (hshift : ∀ (y : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v) →
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 ≤
        (1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
        2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
        betaVal * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c))
    (hchk : shiftLeafCheck l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 a b c = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3138 / 100 := by
  unfold shiftLeafCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hminchk, hineq⟩
  let y : Fin 4 → ℝ := fun k =>
    match k.1 with
    | 0 => (Y0 : ℝ) / 128
    | 1 => (Y1 : ℝ) / 128
    | 2 => (Y2 : ℝ) / 128
    | _ => (Y3 : ℝ) / 128
  have hss : ∀ v : Fin 8, signedSum4 y v = (signedSumY Y0 Y1 Y2 Y3 v : ℝ) / 128 := by
    intro v
    have hdiv : ∀ (u w : ℝ), u = w / 128 → |u| = |w| / 128 := fun u w h => by
      rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    fin_cases v <;>
      simp only [signedSum4, signedSumY, y, Fin.val_zero, Fin.val_one, Fin.val_two,
        Int.cast_abs, Int.cast_add, Int.cast_sub] <;>
      exact hdiv _ _ (by norm_num; ring)
  unfold minCheckY at hminchk
  simp only [Bool.and_eq_true, bne_iff_ne] at hminchk
  rcases hminchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hm0c⟩, hm1c⟩, hm2c⟩, hm3c⟩, hm4c⟩, hm5c⟩, hm6c⟩, hm7c⟩
  have hmin_all : ∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
      signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v := by
    intro v hva hvb hvc
    have hchk_v : minCheckOneY Y0 Y1 Y2 Y3 a b c v = true := by
      fin_cases v
      · exact hm0c
      · exact hm1c
      · exact hm2c
      · exact hm3c
      · exact hm4c
      · exact hm5c
      · exact hm6c
      · exact hm7c
    unfold minCheckOneY at hchk_v
    have hcond : (v == a || v == b || v == c) = false := by simp [hva, hvb, hvc]
    rw [hcond] at hchk_v
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk_v
    rcases hchk_v with ⟨⟨h1, h2⟩, h3⟩
    rw [hss a, hss b, hss c, hss v]
    have h1R : (signedSumY Y0 Y1 Y2 Y3 a : ℝ) ≤ (signedSumY Y0 Y1 Y2 Y3 v : ℝ) := by exact_mod_cast h1
    have h2R : (signedSumY Y0 Y1 Y2 Y3 b : ℝ) ≤ (signedSumY Y0 Y1 Y2 Y3 v : ℝ) := by exact_mod_cast h2
    have h3R : (signedSumY Y0 Y1 Y2 Y3 c : ℝ) ≤ (signedSumY Y0 Y1 Y2 Y3 v : ℝ) := by exact_mod_cast h3
    exact ⟨div_le_div_of_nonneg_right h1R (by norm_num),
           div_le_div_of_nonneg_right h2R (by norm_num),
           div_le_div_of_nonneg_right h3R (by norm_num)⟩
  have hG_eq : 8 * (128 : ℝ) ^ 2 * G4_triple y a b c = (gSumY Y0 Y1 Y2 Y3 a b c : ℝ) := by
    unfold G4_triple
    let S : Finset (Fin 8) := {a, b, c}
    have hcomp : Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c) = Finset.univ \ S := by
      ext v; simp [S]
    rw [hcomp]
    have hcomb : (∑ v ∈ S, signedSum4 y v ^ 2) +
        (∑ v ∈ Finset.univ \ S, (max 0 (signedSum4 y v - 8)) ^ 2) =
        ∑ v : Fin 8, (if v ∈ S then signedSum4 y v ^ 2 else (max 0 (signedSum4 y v - 8)) ^ 2) := by
      rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [Finset.mem_sdiff]
    rw [hcomb, ← mul_assoc, show (8 * (128 : ℝ) ^ 2) * (1 / 8 : ℝ) = (128 : ℝ) ^ 2 by norm_num,
      Finset.mul_sum]
    have hpt : ∀ v : Fin 8,
        (128 : ℝ) ^ 2 * (if v ∈ S then signedSum4 y v ^ 2 else (max 0 (signedSum4 y v - 8)) ^ 2) =
        (gTermY Y0 Y1 Y2 Y3 a b c v : ℝ) := by
      intro v
      unfold gTermY
      have hmem : v ∈ S ↔ (v == a || v == b || v == c) = true := by simp [S, or_assoc]
      by_cases hv : v ∈ S
      · have hv' : (v == a || v == b || v == c) = true := hmem.mp hv
        simp only [hv, hv', ↓reduceIte]; rw [hss v]; push_cast; field_simp
      · have hv' : (v == a || v == b || v == c) = false := Bool.eq_false_iff.mpr (mt hmem.mpr hv)
        simp only [hv, hv', ↓reduceIte, Bool.false_eq_true]; rw [hss v]
        have hscale : (128 : ℝ) * max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) / 128 - 8) =
            max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) - 8 * 128) := by
          rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 128)]
          congr 1 <;> ring
        have hsq' : (128 : ℝ) ^ 2 * (max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) / 128 - 8)) ^ 2 =
            (max 0 ((signedSumY Y0 Y1 Y2 Y3 v : ℝ) - 8 * 128)) ^ 2 := by
          rw [← mul_pow, hscale]
        rw [hsq']
        simp only [cDY, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_ofNat]
        ring
    simp_rw [hpt, Fin.sum_univ_eight]
    unfold gSumY
    simp only [Int.cast_add]
  have hsh := hshift y a b c hab hac hbc hmin_all
  set qa : ℤ := (cM + cN) * cDY * cDY
  set b0 : ℤ := -2 * cN * cD * cDY * Y0
  set b1 : ℤ := -2 * cN * cD * cDY * Y1
  set b2 : ℤ := -2 * cN * cD * cDY * Y2
  set b3 : ℤ := -2 * cN * cD * cDY * Y3
  have hqa_nn : 0 ≤ qa := by unfold qa cM cN cDY; decide
  have hpair_le := pairMaxQuadZ_sound qa b0 b1 l0 h0 l1 h1 (1024 * m0) (1024 * m1)
    hqa_nn hl0 hh0 hl1 hh1 (by unfold cD; norm_num; linarith)
  have hv2_le : (qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2) ≤
      (max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) : ℝ) := by
    have h1 := ShiftedSpinFlip.convex_quad_interval_bound (qa : ℝ) (b2 : ℝ) (l2 : ℝ) (h2 : ℝ)
      (1024 * m2) (by exact_mod_cast hqa_nn) hl2 hh2
    have h2 : (max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) : ℝ) =
        max ((qa : ℝ) * (l2 : ℝ) ^ 2 + (b2 : ℝ) * (l2 : ℝ))
            ((qa : ℝ) * (h2 : ℝ) ^ 2 + (b2 : ℝ) * (h2 : ℝ)) := by
      simp only [evalQuadZ]; push_cast; congr 1 <;> ring
    rw [h2]; exact h1
  have hv3_le : (qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3) ≤
      (max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℝ) := by
    have h1 := ShiftedSpinFlip.convex_quad_interval_bound (qa : ℝ) (b3 : ℝ) (l3 : ℝ) (h3 : ℝ)
      (1024 * m3) (by exact_mod_cast hqa_nn) hl3 hh3
    have h2 : (max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℝ) =
        max ((qa : ℝ) * (l3 : ℝ) ^ 2 + (b3 : ℝ) * (l3 : ℝ))
            ((qa : ℝ) * (h3 : ℝ) ^ 2 + (b3 : ℝ) * (h3 : ℝ)) := by
      simp only [evalQuadZ]; push_cast; congr 1 <;> ring
    rw [h2]; exact h1
  have hcub_le :
      ((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
      ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
      ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
      ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3)) ≤
      ((pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
        max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
        max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℤ) : ℝ) := by
    push_cast; linarith only [hpair_le, hv2_le, hv3_le]
  have hineqR : (cTD : ℝ) * ((cHM : ℝ) * (8 * ((pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
        max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
        max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3) : ℤ) : ℝ) +
      8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
      (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
      8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) ≤
      (cTN : ℝ) * 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
    have h' : ((cTD * (cHM * (8 * (pairMaxQuadZ qa b0 b1 l0 h0 l1 h1 +
          max (evalQuadZ qa b2 l2) (evalQuadZ qa b2 h2) +
          max (evalQuadZ qa b3 l3) (evalQuadZ qa b3 h3)) +
        8 * cN * cD2 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2 + Y3 * Y3) -
        cN * cD2 * gSumY Y0 Y1 Y2 Y3 a b c) -
        8 * cM * cHN * cDY * cDY * qf * qf) : ℤ) : ℝ) ≤
        ((cTN * 8 * cM * cHM * cD2 * cDY * cDY : ℤ) : ℝ) := by exact_mod_cast hineq
    convert h' using 1 <;> (push_cast; ring)
  have hysum : ∑ k : Fin 4, y k ^ 2 =
      ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_four]; simp only [y, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  have hqsq : (qf : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith only [hqf_nn, hqf_le]
  have hbet : betaVal = 434515 / 388476 := rfl
  have hgam : gammaVal = 3672157 / 648000 := rfl
  rw [hysum] at hsh
  have hsh_sc :
      (cTD : ℝ) * (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
        ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2) ≤
      (cTD : ℝ) * ((cHM : ℝ) * (8 * (((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
          ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
          ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
          ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
        8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
        (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
        8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) := by
    have hRHS_id :
        (cHM : ℝ) * (8 * (((qa : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
            ((qa : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
            ((qa : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
            ((qa : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
          8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
          (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) =
        8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 *
          ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
           2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
           betaVal * (((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 -
             G4_triple y a b c)) := by
      rw [← hG_eq, hbet]
      simp only [qa, b0, b1, b2, b3, cM, cN, cHM, cD, cD2, cDY, y, Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast; norm_num; ring
    rw [hRHS_id]
    have hqterm : 8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2 ≤
        8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 * (gammaVal * q ^ 2) := by
      rw [hgam]; simp only [cM, cHN, cHM, cD2, cDY]; push_cast; nlinarith only [hqsq]
    have hpos1 : (0 : ℝ) < 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
      simp only [cM, cHM, cD2, cDY]; norm_num
    have hpos2 : (0 : ℝ) < (cTD : ℝ) := by simp only [cTD]; norm_num
    have hstep1 := mul_le_mul_of_nonneg_left hsh hpos1.le
    have hstep2 : 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 *
        ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2) ≤
        8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 *
        ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
         2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
         betaVal * (((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 -
           G4_triple y a b c)) -
        8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2 := by
      linarith only [hstep1, hqterm]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hstep2 hpos2.le
  have hcomb : (cTD : ℝ) * (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) *
      ((m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2) ≤
      (cTN : ℝ) * 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
    simp only [cTD, cHM] at hsh_sc hineqR ⊢
    norm_num at hsh_sc hineqR ⊢
    push_cast at hcub_le
    linarith only [hsh_sc, hcub_le, hineqR]
  simp only [cTD, cTN, cM, cHM, cD2, cDY] at hcomb
  push_cast at hcomb
  linarith only [hcomb]


set_option maxHeartbeats 1200000 in
/-- **Soundness of the full dyadic certificate tree**:
Every point `(m0, m1, m2, m3, q, A3)` in `[l, h]/1024` satisfying the rank-five parity-resolved
corner bounds and shifted spectral envelope obeys
`m0² + m1² + m2² + m3² - β A₃ - γ q² ≤ 3138 / 100`. -/
theorem checkTree_sound (tree : CertTree) (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ)
    (m0 m1 m2 m3 q A3 : ℝ)
    (hm0 : m1 ≤ m0) (hm1 : m2 ≤ m1) (hm2 : m3 ≤ m2) (hm3 : 0 ≤ m3)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hc2 : m0 + m1 ≤ 8) (hc3 : m0 + m1 + m2 ≤ 9)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hA1_36 : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 36)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hA3_lb :
      let h : ℝ := (8 - (m0 + m1)) / 2
      max 0 (m2 - 2 * h) ^ 2 + max 0 (m3 - 2 * h) ^ 2 ≤ A3)
    (hT1 :
      let h : ℝ := (8 - (m0 + m1)) / 2
      let z : ℝ := Real.sqrt ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2)
      let E : ℝ := 4 * Real.sqrt (2 * h)
      let E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let B1 : ℝ := max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
                        (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A3) + Eo) ^ 2)
      let U_1 : ℝ := min 4 (min U_o (min B1 ((z + E) ^ 2)))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E4) ≤ q)
    (hshift : ∀ (y : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v) →
      (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 ≤
        (1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
        2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
        betaVal * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c))
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hchk : checkTree tree l0 l1 l2 l3 h0 h1 h2 h3 = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3138 / 100 := by
  induction tree generalizing l0 l1 l2 l3 h0 h1 h2 h3 with
  | triv q0 =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * cD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3, hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith only [hc2, hl1'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith only [hh0', hm0]) (by linarith only [hc2, hl0']))
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith only [hh1', hm1]) (by linarith only [hc3, hl0', hl1']))
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith only [hh2', hm2])
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hqchk, hineq⟩
    have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
      hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
    have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
      (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith only [hc2])
    set a_hi : ℤ := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
    set H : ℤ := max 0 (8 * cD - l0' - l1')
    set a3_lb : ℤ := computeA3Lb l2' l3' H
    have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ) := by
      simp only [a_hi, cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      refine le_min (by nlinarith only [hA1_36]) ?_
      change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
      simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
      have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
      have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
      nlinarith only [hp01, h2nn, h3nn, hh2', hh3']
    have ha3_le : (a3_lb : ℝ) ≤ (1024 : ℝ) ^ 2 * A3 :=
      le_trans (computeA3Lb_sound l0' l1' l2' l3' m0 m1 m2 m3 hl0' hl1' hl2' hl3)
        (mul_le_mul_of_nonneg_left hA3_lb (by positivity))
    have hineqR : (100 : ℝ) * (388476 * 648000 * (a_hi : ℝ) - 434515 * 648000 * (a3_lb : ℝ) -
        388476 * 3672157 * (q0 : ℝ) ^ 2) ≤ 3138 * 388476 * 648000 * 1048576 := by
      have h' : ((cTD * (cM * cHM * a_hi - cN * cHM * a3_lb - cM * cHN * q0 * q0) : ℤ) : ℝ) ≤
          ((cTN * cM * cHM * cD2 : ℤ) : ℝ) := by exact_mod_cast hineq
      simp only [cTD, cM, cHM, cN, cHN, cTN, cD2] at h'; push_cast at h'; nlinarith only [h']
    have hqsq : (q0 : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith only [hq0_nn, hq0_le, hq_nn]
    have hbet : betaVal = 434515 / 388476 := rfl
    have hgam : gammaVal = 3672157 / 648000 := rfl
    rw [hbet, hgam]; nlinarith only [hineqR, hA1_hi, ha3_le, hqsq]
  | proj q0 sh e e4 eo r_dist steps =>
    by_cases hdone : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3138 / 100
    · exact hdone
    · push Not at hdone
      unfold checkTree at hchk; dsimp only at hchk
      set l3' : ℤ := l3
      set l2' : ℤ := max l2 l3
      set l1' : ℤ := max l1 l2'
      set l0' : ℤ := max l0 l1'
      set h0' : ℤ := min h0 (8 * cD - l1')
      set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
      set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
      set h3' : ℤ := min h3 h2'
      have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3, hm2])
      have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
      have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
      have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
        simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh0 (by linarith only [hc2, hl1'])
      have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
        simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh1 (le_min (by linarith only [hh0', hm0]) (by linarith only [hc2, hl0']))
      have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
        simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh2 (le_min (by linarith only [hh1', hm1]) (by linarith only [hc3, hl0', hl1']))
      have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith only [hh2', hm2])
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hqchk, hprojchk⟩
      have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
        hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
      set a_hi : ℤ := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
      set dist : ℤ := pairDistZ l0' h0' l1' h1' + h2' * h2' + h3' * h3'
      set H : ℤ := max 0 (8 * cD - l0' - l1')
      set a3_lb : ℤ := computeA3Lb l2' l3' H
      have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith only [hc2])
      have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ) := by
        simp only [a_hi, cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        refine le_min (by nlinarith only [hA1_36]) ?_
        change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        nlinarith only [hp01, h2nn, h3nn, hh2', hh3']
      have hpd01 := pairMaxQuadZ_sound 1 (-8 * cD) (-8 * cD) l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith only [hc2])
      have hdist_le : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ) := by
        simp only [dist, pairDistZ, cD2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        simp only [cD, Int.cast_one, one_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hpd01 ⊢
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        nlinarith only [hpd01, h2nn, h3nn, hh2', hh3']
      have ha3_le : (a3_lb : ℝ) ≤ (1024 : ℝ) ^ 2 * A3 :=
        le_trans (computeA3Lb_sound l0' l1' l2' l3' m0 m1 m2 m3 hl0' hl1' hl2' hl3)
          (mul_le_mul_of_nonneg_left hA3_lb (by positivity))
      cases hcp : checkProj l0' l1' h0' h1' h2' h3' a_hi dist sh e e4 eo r_dist q0 steps with
      | none => simp [hcp] at hprojchk
      | some qf =>
        simp only [hcp, decide_eq_true_eq] at hprojchk
        have ⟨hqf_nn, hqf_le⟩ := checkProj_sound l0' l1' h0' h1' h2' h3' a_hi dist sh e e4 eo r_dist q0 qf steps
          m0 m1 m2 m3 q A3 hm0 (by linarith only [hm2, hm3]) hm3 hc2 hq_nn hA3_nn
          hl0' hl1' hh0' hh1' hh2' hh3' hA1_hi hdist_le hT1 hdone hq0_nn hq0_le hcp
        have hineqR : (100 : ℝ) * (388476 * 648000 * (a_hi : ℝ) - 434515 * 648000 * (a3_lb : ℝ) -
            388476 * 3672157 * (qf : ℝ) ^ 2) ≤ 3138 * 388476 * 648000 * 1048576 := by
          have h' : ((cTD * (cM * cHM * a_hi - cN * cHM * a3_lb - cM * cHN * qf * qf) : ℤ) : ℝ) ≤
              ((cTN * cM * cHM * cD2 : ℤ) : ℝ) := by exact_mod_cast hprojchk
          simp only [cTD, cM, cHM, cN, cHN, cTN, cD2] at h'; push_cast at h'; nlinarith only [h']
        have hqsq : (qf : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith only [hqf_nn, hqf_le, hq_nn]
        have hbet : betaVal = 434515 / 388476 := rfl
        have hgam : gammaVal = 3672157 / 648000 := rfl
        rw [hbet, hgam]; nlinarith only [hineqR, hA1_hi, ha3_le, hqsq]
  | shift q0 Y0 Y1 Y2 Y3 a b c =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * cD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3, hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith only [hc2, hl1'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith only [hh0', hm0]) (by linarith only [hc2, hl0']))
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith only [hh1', hm1]) (by linarith only [hc3, hl0', hl1']))
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith only [hh2', hm2])
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hqchk, hshchk⟩
    have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
      hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
    exact shiftLeafCheck_sound l0' l1' l2' l3' h0' h1' h2' h3' q0 Y0 Y1 Y2 Y3 a b c
      m0 m1 m2 m3 q A3 hl0' hl1' hl2' hl3 hh0' hh1' hh2' hh3' hc2 hq0_nn hq0_le hshift hshchk
  | projShift q0 sh e e4 eo r_dist steps Y0 Y1 Y2 Y3 a b c =>
    by_cases hdone : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 3138 / 100
    · exact hdone
    · push Not at hdone
      unfold checkTree at hchk; dsimp only at hchk
      set l3' : ℤ := l3
      set l2' : ℤ := max l2 l3
      set l1' : ℤ := max l1 l2'
      set l0' : ℤ := max l0 l1'
      set h0' : ℤ := min h0 (8 * cD - l1')
      set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
      set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
      set h3' : ℤ := min h3 h2'
      have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3, hm2])
      have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
      have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
      have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
        simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh0 (by linarith only [hc2, hl1'])
      have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
        simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh1 (le_min (by linarith only [hh0', hm0]) (by linarith only [hc2, hl0']))
      have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
        simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_min hh2 (le_min (by linarith only [hh1', hm1]) (by linarith only [hc3, hl0', hl1']))
      have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith only [hh2', hm2])
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hqchk, hprojchk⟩
      have ⟨hq0_nn, hq0_le⟩ := qCheckZ_sound q0 l0' l1' l2' l3' m0 m1 m2 m3 q
        hq_nn hl0' hl1' hl2' hl3 hc_par hbp hqchk
      set a_hi : ℤ := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
      set dist : ℤ := pairDistZ l0' h0' l1' h1' + h2' * h2' + h3' * h3'
      have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith only [hc2])
      have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ) := by
        simp only [a_hi, cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        refine le_min (by nlinarith only [hA1_36]) ?_
        change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
        simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        nlinarith only [hp01, h2nn, h3nn, hh2', hh3']
      have hpd01 := pairMaxQuadZ_sound 1 (-8 * cD) (-8 * cD) l0' h0' l1' h1' (1024 * m0) (1024 * m1)
        (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith only [hc2])
      have hdist_le : (1024 : ℝ) ^ 2 * ((m0 - 4) ^ 2 + (m1 - 4) ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (dist : ℝ) := by
        simp only [dist, pairDistZ, cD2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        simp only [cD, Int.cast_one, one_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hpd01 ⊢
        have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
        have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
        nlinarith only [hpd01, h2nn, h3nn, hh2', hh3']
      cases hcp : checkProj l0' l1' h0' h1' h2' h3' a_hi dist sh e e4 eo r_dist q0 steps with
      | none => simp [hcp] at hprojchk
      | some qf =>
        simp only [hcp] at hprojchk
        have ⟨hqf_nn, hqf_le⟩ := checkProj_sound l0' l1' h0' h1' h2' h3' a_hi dist sh e e4 eo r_dist q0 qf steps
          m0 m1 m2 m3 q A3 hm0 (by linarith only [hm2, hm3]) hm3 hc2 hq_nn hA3_nn
          hl0' hl1' hh0' hh1' hh2' hh3' hA1_hi hdist_le hT1 hdone hq0_nn hq0_le hcp
        exact shiftLeafCheck_sound l0' l1' l2' l3' h0' h1' h2' h3' qf Y0 Y1 Y2 Y3 a b c
          m0 m1 m2 m3 q A3 hl0' hl1' hl2' hl3 hh0' hh1' hh2' hh3' hc2 hqf_nn hqf_le hshift hprojchk
  | split ax mid L R ihL ihR =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := l3
    set l2' : ℤ := max l2 l3
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h0' : ℤ := min h0 (8 * cD - l1')
    set h1' : ℤ := min h1 (min h0' (8 * cD - l0'))
    set h2' : ℤ := min h2 (min h1' (9 * cD - l0' - l1'))
    set h3' : ℤ := min h3 h2'
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3, hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh0 (by linarith only [hc2, hl1'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh1 (le_min (by linarith only [hh0', hm0]) (by linarith only [hc2, hl0']))
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh2 (le_min (by linarith only [hh1', hm1]) (by linarith only [hc3, hl0', hl1']))
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by simp only [h3', Int.cast_min]; exact le_min hh3 (by linarith only [hh2', hm2])
    fin_cases ax
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m0) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' mid h1' h2' h3' hl0' hl1' hl2' hl3 hle hh1' hh2' hh3' hchk.1
      · exact ihR mid l1' l2' l3' h0' h1' h2' h3' hge hl1' hl2' hl3 hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m1) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' mid h2' h3' hl0' hl1' hl2' hl3 hh0' hle hh2' hh3' hchk.1
      · exact ihR l0' mid l2' l3' h0' h1' h2' h3' hl0' hge hl2' hl3 hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m2) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' mid h3' hl0' hl1' hl2' hl3 hh0' hh1' hle hh3' hchk.1
      · exact ihR l0' l1' mid l3' h0' h1' h2' h3' hl0' hl1' hge hl3 hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m3) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' h2' mid hl0' hl1' hl2' hl3 hh0' hh1' hh2' hle hchk.1
      · exact ihR l0' l1' l2' mid h0' h1' h2' h3' hl0' hl1' hl2' hge hh0' hh1' hh2' hh3' hchk.2

/-! ## Section 3: Theorem 2 (Certified Signed Profile Bound `≤ 31.38`) -/
/-- Signed-permutation equivalence on `Fin 8` (identical to `ShiftedSpinFlipCertificate`). -/
private lemma signedSum4_perm_equiv_local (π : Fin 4 ≃ Fin 4) (sgn : Fin 4 → ℝ)
    (hsgn : ∀ k, sgn k = 1 ∨ sgn k = -1) (y_ord : Fin 4 → ℝ) :
    let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
    ∃ τ : Fin 8 ≃ Fin 8, ∀ v : Fin 8, signedSum4 y_orig (τ v) = signedSum4 y_ord v := by
  dsimp only
  let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
  let e8 : Fin 8 ≃ {x : Q4 // x 0 = false} :=
    { toFun := fun v => ⟨fun k => match k.1 with
        | 0 => false
        | 1 => decide (v.1 % 2 = 1)
        | 2 => decide ((v.1 / 2) % 2 = 1)
        | _ => decide ((v.1 / 4) % 2 = 1), rfl⟩
      invFun := fun x =>
        ⟨(if x.1 1 then 1 else 0) + (if x.1 2 then 2 else 0) + (if x.1 3 then 4 else 0), by
          cases x.1 1 <;> cases x.1 2 <;> cases x.1 3 <;> decide⟩
      left_inv := fun v => by fin_cases v <;> decide
      right_inv := fun x => by
        apply Subtype.ext; funext k
        have h0 : x.1 0 = false := x.2
        fin_cases k
        · exact h0.symm
        · cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> cases h3 : x.1 3 <;> simp [h1, h2, h3]
        · cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> cases h3 : x.1 3 <;> simp [h1, h2, h3]
        · cases h1 : x.1 1 <;> cases h2 : x.1 2 <;> cases h3 : x.1 3 <;> simp [h1, h2, h3] }
  have hss_eq : ∀ (y : Fin 4 → ℝ) (v : Fin 8),
      signedSum4 y v = |∑ k : Fin 4, y k * (if (e8 v).1 k then (-1 : ℝ) else 1)| := by
    intro y v
    fin_cases v <;>
      simp only [signedSum4, e8, Equiv.coe_fn_mk, Fin.sum_univ_four,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      norm_num
  let bSgn : Fin 4 → Bool := fun k => decide (sgn k = -1)
  let act : Q4 → Q4 := fun x j => xor (x (π.symm j)) (bSgn (π.symm j))
  let norm0 : Q4 → {x : Q4 // x 0 = false} := fun z =>
    if h : z 0 = false then ⟨z, h⟩ else ⟨fun j => !(z j), by
      have : z 0 = true := by cases hz : z 0 <;> simp_all
      simp [this]⟩
  let actInv : Q4 → Q4 := fun z k => xor (z (π k)) (bSgn k)
  let τFun : Fin 8 → Fin 8 := fun v => e8.symm (norm0 (act (e8 v).1))
  let τInv : Fin 8 → Fin 8 := fun w => e8.symm (norm0 (actInv (e8 w).1))
  have hact_inv : ∀ x : Q4, actInv (act x) = x := fun x => by
    funext k; simp only [actInv, act, Equiv.symm_apply_apply]; cases x k <;> cases bSgn k <;> rfl
  have hact_inv2 : ∀ z : Q4, act (actInv z) = z := fun z => by
    funext j; simp only [actInv, act, Equiv.apply_symm_apply]; cases z j <;> cases bSgn (π.symm j) <;> rfl
  have hnorm0_eq : ∀ z : Q4, (norm0 z).1 = z ∨ (norm0 z).1 = fun j => !(z j) := fun z => by
    dsimp only [norm0]; split_ifs with h
    · left; rfl
    · right; rfl
  have hact_neg : ∀ x : Q4, act (fun k => !(x k)) = fun j => !(act x j) := fun x => by
    funext j; simp only [act]; cases x (π.symm j) <;> cases bSgn (π.symm j) <;> rfl
  have hactInv_neg : ∀ z : Q4, actInv (fun j => !(z j)) = fun k => !(actInv z k) := fun z => by
    funext k; simp only [actInv]; cases z (π k) <;> cases bSgn k <;> rfl
  have hnorm0_self : ∀ x : {x : Q4 // x 0 = false}, norm0 x.1 = x := fun x => by
    dsimp only [norm0]; simp [x.2]
  have hnorm0_neg : ∀ z : Q4, norm0 (fun j => !(z j)) = norm0 z := fun z => by
    apply Subtype.ext; dsimp only [norm0]; split_ifs with h1 h2
    · exfalso; rw [h2] at h1; simp at h1
    · rfl
    · funext j; simp
    · exfalso; cases h : z 0 <;> simp_all
  let τ : Fin 8 ≃ Fin 8 :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun v => by
        dsimp only [τFun, τInv]
        rw [Equiv.apply_symm_apply]
        rcases hnorm0_eq (act (e8 v).1) with h | h
        · rw [h, hact_inv, hnorm0_self, Equiv.symm_apply_apply]
        · rw [h, hactInv_neg, hact_inv, hnorm0_neg, hnorm0_self, Equiv.symm_apply_apply]
      right_inv := fun w => by
        dsimp only [τFun, τInv]
        rw [Equiv.apply_symm_apply]
        rcases hnorm0_eq (actInv (e8 w).1) with h | h
        · rw [h, hact_inv2, hnorm0_self, Equiv.symm_apply_apply]
        · rw [h, hact_neg, hact_inv2, hnorm0_neg, hnorm0_self, Equiv.symm_apply_apply] }
  refine ⟨τ, fun v => ?_⟩
  rw [hss_eq y_orig (τ v), hss_eq y_ord v]
  dsimp only [τ, Equiv.coe_fn_mk, τFun]
  simp only [Equiv.apply_symm_apply]
  have hsum_act : ∀ z : Q4,
      |∑ j : Fin 4, y_orig j * (if (norm0 z).1 j then (-1 : ℝ) else 1)| =
      |∑ j : Fin 4, y_orig j * (if z j then (-1 : ℝ) else 1)| := fun z => by
    rcases hnorm0_eq z with h | h
    · rw [h]
    · rw [h]
      have hneg : ∑ j : Fin 4, y_orig j * (if !(z j) then (-1 : ℝ) else 1) =
          -(∑ j : Fin 4, y_orig j * (if z j then (-1 : ℝ) else 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases z j <;> norm_num
      rw [hneg, abs_neg]
  rw [hsum_act, ← Equiv.sum_comp π]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [y_orig, act, Equiv.symm_apply_apply]
  have hbSgn : sgn k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1) =
      (if (e8 v).1 k then (-1 : ℝ) else 1) := by
    rcases hsgn k with hk | hk
    · have hb : bSgn k = false := by simp only [bSgn, hk, decide_eq_false_iff_not]; norm_num
      cases (e8 v).1 k <;> simp [hb, hk]
    · have hb : bSgn k = true := by simp [bSgn, hk]
      cases (e8 v).1 k <;> simp [hb, hk]
  calc sgn k * y_ord k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1)
      = y_ord k * (sgn k * (if xor ((e8 v).1 k) (bSgn k) then (-1 : ℝ) else 1)) := by ring
    _ = y_ord k * (if (e8 v).1 k then (-1 : ℝ) else 1) := by rw [hbSgn]


set_option maxHeartbeats 1600000 in
/-- **Theorem 2 (Paper Section 3 Certified Profile Bound)**:
For every four-qubit rank-five locally `Z`-aligned Hermitian orthogonal projector `P : M4`
(unconditionally, with zero extra hypotheses), with `β = 434515/388476` and `γ = 3672157/648000`:
`A₁(P) - β A₃(P) - γ A₄(P) ≤ 3138 / 100` (strictly sharpening `3173 / 100`). -/
theorem thm2_parity_corner_rank5_profile (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3138 / 100 := by
  let raw : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  let absRaw : Fin 4 → ℝ := fun k => |raw k|
  have hex_π : ∃ π : Fin 4 ≃ Fin 4, Antitone (fun k => absRaw (π k)) :=
    ⟨Fin.revPerm.trans (Tuple.sort absRaw), fun a b hab =>
      Tuple.monotone_sort absRaw (Fin.rev_le_rev.mpr hab)⟩
  obtain ⟨π, hm_anti⟩ := hex_π
  let m : Fin 4 → ℝ := fun k => absRaw (π k)
  let sgn : Fin 4 → ℝ := fun k => if 0 ≤ raw (π k) then 1 else -1
  let ε : Fin 4 → Bool := fun j => decide (raw j < 0)
  have hsgn_pm : ∀ k : Fin 4, sgn k = 1 ∨ sgn k = -1 := fun k => by
    simp only [sgn]; split_ifs <;> simp
  have hm_sgn : ∀ k : Fin 4, m k = sgn k * ((P * pauliSiteN 4 (π k) 3).trace).re := fun k => by
    change absRaw (π k) = sgn k * raw (π k)
    simp only [absRaw, sgn]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hm_eps : ∀ k : Fin 4,
      (if ε (π k) then -((P * pauliSiteN 4 (π k) 3).trace).re else ((P * pauliSiteN 4 (π k) 3).trace).re) = m k := by
    intro k
    change (if decide (raw (π k) < 0) then -raw (π k) else raw (π k)) = |raw (π k)|
    split_ifs with h
    · rw [decide_eq_true_eq] at h; rw [abs_of_neg h]
    · simp only [decide_eq_true_eq, not_lt] at h; rw [abs_of_nonneg h]
  have hm0 : m 1 ≤ m 0 := hm_anti (by decide : (0 : Fin 4) ≤ 1)
  have hm1 : m 2 ≤ m 1 := hm_anti (by decide : (1 : Fin 4) ≤ 2)
  have hm2 : m 3 ≤ m 2 := hm_anti (by decide : (2 : Fin 4) ≤ 3)
  have hm3 : 0 ≤ m 3 := abs_nonneg _
  have hperm : ∃ (e : Fin 4 ≃ Fin 4) (s : Fin 4 → ℝ),
      (∀ k, s k = 1 ∨ s k = -1) ∧
      m 0 = s 0 * ((P * pauliSiteN 4 (e 0) 3).trace).re ∧
      m 1 = s 1 * ((P * pauliSiteN 4 (e 1) 3).trace).re ∧
      m 2 = s 2 * ((P * pauliSiteN 4 (e 2) 3).trace).re ∧
      m 3 = s 3 * ((P * pauliSiteN 4 (e 3) 3).trace).re :=
    ⟨π, sgn, hsgn_pm, hm_sgn 0, hm_sgn 1, hm_sgn 2, hm_sgn 3⟩
  have hA1_eq : A_sec 1 P = m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
    have hA1N : A_sec 1 P = A_secN 4 1 P := by
      unfold A_sec A_secN
      refine Finset.sum_congr rfl fun w _ => by
        rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
    rw [hA1N, A_secN_one_eq_sum_sq P hPH halign, ← Equiv.sum_comp π, Fin.sum_univ_four]
    have hsq : ∀ k : Fin 4, raw (π k) ^ 2 = m k ^ 2 := fun k => by simp [m, absRaw, sq_abs]
    simp only [raw] at hsq; simp_rw [hsq]
  have hA3_nn : 0 ≤ A_sec 3 P := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA4_nn : 0 ≤ A_sec 4 P := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpref := rank5_ordered_prefix_and_parity_bounds P hPH hP2 hPtr (m 0) (m 1) (m 2) (m 3) hperm
  have hA1_36 : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 ≤ 36 := by
    rw [← hA1_eq]; exact universal_rank5_A1_le_36.1 P hPH hP2 hPtr
  have hbp : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 ≤
      856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * Real.sqrt (A_sec 4 P) ^ 2 := by
    rw [← hA1_eq, Real.sq_sqrt hA4_nn]
    exact CornerCompression.m4_sharper_universal_A4_bound P hPH hP2 hPtr halign
  have hT1_both := thm1_parity_resolved_corner_permuted P hPH hP2 hPtr halign π ε
    (by rw [hm_eps 0, hm_eps 1]; exact hm0)
    (by rw [hm_eps 2]; linarith only [hm2, hm3])
    (by rw [hm_eps 3]; exact hm3)
  have hA3_lb :
      let h : ℝ := (8 - (m 0 + m 1)) / 2
      max 0 (m 2 - 2 * h) ^ 2 + max 0 (m 3 - 2 * h) ^ 2 ≤ A_sec 3 P := by
    have h1 := hT1_both.1
    dsimp only at h1 ⊢
    rw [hm_eps 0, hm_eps 1, hm_eps 2, hm_eps 3] at h1
    exact h1
  have hT1 :
      let h : ℝ := (8 - (m 0 + m 1)) / 2
      let z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
      let E : ℝ := 4 * Real.sqrt (2 * h)
      let E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
      let B1 : ℝ := max ((m 0 - m 1) ^ 2 / 2 + 4 * h + m 2 ^ 2 + m 3 ^ 2)
                        (2 * (4 - m 1) ^ 2 + (m 2 + 2 * h) ^ 2 + (m 3 + 2 * h) ^ 2)
      let U_o : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + Eo) ^ 2)
      let U_1 : ℝ := min 4 (min U_o (min B1 ((z + E) ^ 2)))
      max 0 (Real.sqrt (max 1 (9 - U_1 - U_o / 2)) - E4) ≤ Real.sqrt (A_sec 4 P) := by
    have h1 := hT1_both.2
    dsimp only at h1 ⊢
    rw [hm_eps 0, hm_eps 1, hm_eps 2, hm_eps 3] at h1
    exact h1
  have hshift : ∀ (y_ord : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y_ord a ≤ signedSum4 y_ord v ∧
        signedSum4 y_ord b ≤ signedSum4 y_ord v ∧
        signedSum4 y_ord c ≤ signedSum4 y_ord v) →
      (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) - betaVal * A_sec 3 P ≤
        (1 + betaVal) * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) -
        2 * betaVal * (m 0 * y_ord 0 + m 1 * y_ord 1 + m 2 * y_ord 2 + m 3 * y_ord 3) +
        betaVal * ((∑ k : Fin 4, y_ord k ^ 2) - G4_triple y_ord a b c) := by
    intro y_ord a b c hab hac hbc hmin_ord
    let y_orig : Fin 4 → ℝ := fun j => sgn (π.symm j) * y_ord (π.symm j)
    obtain ⟨τ, hτ⟩ := signedSum4_perm_equiv_local π sgn hsgn_pm y_ord
    have hab' : τ a ≠ τ b := fun h => hab (τ.injective h)
    have hac' : τ a ≠ τ c := fun h => hac (τ.injective h)
    have hbc' : τ b ≠ τ c := fun h => hbc (τ.injective h)
    have hmin_orig : ∀ v : Fin 8, v ≠ τ a → v ≠ τ b → v ≠ τ c →
        signedSum4 y_orig (τ a) ≤ signedSum4 y_orig v ∧
        signedSum4 y_orig (τ b) ≤ signedSum4 y_orig v ∧
        signedSum4 y_orig (τ c) ≤ signedSum4 y_orig v := by
      intro v hva hvb hvc
      have hne_a : τ.symm v ≠ a := fun h => hva (by rw [← h, τ.apply_symm_apply])
      have hne_b : τ.symm v ≠ b := fun h => hvb (by rw [← h, τ.apply_symm_apply])
      have hne_c : τ.symm v ≠ c := fun h => hvc (by rw [← h, τ.apply_symm_apply])
      have hord := hmin_ord (τ.symm v) hne_a hne_b hne_c
      have hv_eq : signedSum4 y_orig v = signedSum4 y_ord (τ.symm v) := by
        rw [← hτ (τ.symm v), τ.apply_symm_apply]
      rw [hτ a, hτ b, hτ c, hv_eq]
      exact hord
    have hcor := cor_four_qubit_shifted_quadratic_bound P hPH hP2 hPtr halign y_orig
      betaVal (by unfold betaVal; norm_num) (τ a) (τ b) (τ c) hab' hac' hbc' hmin_orig
    have hsum_raw_sq : ∑ k : Fin 4, ((P * pauliSiteN 4 k 3).trace).re ^ 2 =
        m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 := by
      rw [← Equiv.sum_comp π, Fin.sum_univ_four]
      have hsq : ∀ k : Fin 4, raw (π k) ^ 2 = m k ^ 2 := fun k => by simp [m, absRaw, sq_abs]
      simp only [raw] at hsq; simp_rw [hsq]
    have hsum_dot : ∑ k : Fin 4, ((P * pauliSiteN 4 k 3).trace).re * y_orig k =
        m 0 * y_ord 0 + m 1 * y_ord 1 + m 2 * y_ord 2 + m 3 * y_ord 3 := by
      rw [← Equiv.sum_comp π, Fin.sum_univ_four]
      have hpt : ∀ k : Fin 4, raw (π k) * y_orig (π k) = m k * y_ord k := fun k => by
        simp only [y_orig, Equiv.symm_apply_apply]; rw [hm_sgn k]; ring
      simp only [raw] at hpt; simp_rw [hpt]
    have hsum_ysq : ∑ k : Fin 4, y_orig k ^ 2 = ∑ k : Fin 4, y_ord k ^ 2 := by
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [y_orig, Equiv.symm_apply_apply, mul_pow]
      rcases hsgn_pm k with h | h <;> rw [h] <;> norm_num
    have hG_eq : G4_triple y_orig (τ a) (τ b) (τ c) = G4_triple y_ord a b c := by
      unfold G4_triple
      congr 1
      have hS1 : ∑ v ∈ ({τ a, τ b, τ c} : Finset (Fin 8)), signedSum4 y_orig v ^ 2 =
          ∑ v ∈ ({a, b, c} : Finset (Fin 8)), signedSum4 y_ord v ^ 2 := by
        have him : ({τ a, τ b, τ c} : Finset (Fin 8)) = ({a, b, c} : Finset (Fin 8)).image τ := by
          ext v; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
          · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> simp
        rw [him, Finset.sum_image (fun x _ y _ h => τ.injective h)]
        refine Finset.sum_congr rfl fun v _ => by rw [hτ v]
      have hS2 : ∑ v ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ τ a ∧ v ≠ τ b ∧ v ≠ τ c),
            (max 0 (signedSum4 y_orig v - 8)) ^ 2 =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c),
            (max 0 (signedSum4 y_ord v - 8)) ^ 2 := by
        refine Finset.sum_bij (fun v _ => τ.symm v) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨fun h => hv.1 (by rw [← h, τ.apply_symm_apply]),
                 fun h => hv.2.1 (by rw [← h, τ.apply_symm_apply]),
                 fun h => hv.2.2 (by rw [← h, τ.apply_symm_apply])⟩
        · intro u _ v _ h; exact τ.symm.injective h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨τ v, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hv.1 (τ.injective h), fun h => hv.2.1 (τ.injective h), fun h => hv.2.2 (τ.injective h)⟩,
            τ.symm_apply_apply v⟩
        · intro v _
          have hv_eq : signedSum4 y_orig v = signedSum4 y_ord (τ.symm v) := by
            rw [← hτ (τ.symm v), τ.apply_symm_apply]
          rw [hv_eq]
      rw [hS1, hS2]
    dsimp only at hcor
    rw [hA1_eq, hsum_raw_sq, hsum_dot, hsum_ysq, hG_eq] at hcor
    exact hcor
  have hmain := checkTree_sound certTree 0 0 0 0 5120 5120 5120 5120
    (m 0) (m 1) (m 2) (m 3) (Real.sqrt (A_sec 4 P)) (A_sec 3 P)
    hm0 hm1 hm2 hm3 (Real.sqrt_nonneg _) hA3_nn
    hpref.2.1 hpref.2.2.1 hpref.2.2.2.2 hA1_36 hbp hA3_lb hT1 hshift
    (by norm_num; linarith only [hm0, hm1, hm2, hm3])
    (by norm_num; linarith only [hm1, hm2, hm3])
    (by norm_num; linarith only [hm2, hm3])
    (by norm_num; linarith only [hm3])
    (by have := hpref.1; norm_num; linarith only [this])
    (by have := hpref.1; norm_num; linarith only [this, hm0])
    (by have := hpref.1; norm_num; linarith only [this, hm0, hm1])
    (by have := hpref.1; norm_num; linarith only [this, hm0, hm1, hm2])
    certTree_valid
  rw [← hA1_eq, Real.sq_sqrt hA4_nn] at hmain
  exact hmain

/-! ## Section 4: Paper Section 3 Witness Constants & Two-Sided Support Obstruction -/

def S_min_parity : ℝ := 3826440 / 4411843
def CVal_parity : ℝ := 55 / c1 - S_min_parity
def pVal_parity : ℝ := 55 / CVal_parity
def mStar_parity : ℝ := (5 / 16) * (121 / CVal_parity - dVal)

/-- **Section 3a (Exact rational constants of Section 3 and strict improvement over `CornerCompression`)**:
1. `ell2 * (55 - 3138 / 100) = 3826440 / 4411843 = S_min_parity`.
2. `CVal_parity = 116238560 / 4411843`, `pVal_parity = 48530273 / 23247712`,
   `mStar_parity = -175625417 / 9299084800 < 0`.
3. Strictly sharper than `CornerCompression`:
   `CornerCompression.S_min_corner < S_min_parity`, `CVal_parity < CornerCompression.CVal_corner`, and `CornerCompression.mStar_corner < mStar_parity < 0`. -/
theorem section3_parity_corner_constants_and_S_min :
    ell2 * (55 - 3138 / 100) = S_min_parity ∧
    CVal_parity = 116238560 / 4411843 ∧
    pVal_parity = 48530273 / 23247712 ∧
    mStar_parity = -175625417 / 9299084800 ∧
    mStar_parity < 0 ∧
    CornerCompression.S_min_corner < S_min_parity ∧
    CVal_parity < CornerCompression.CVal_corner ∧
    CornerCompression.mStar_corner < mStar_parity := by
  simp only [ell2, S_min_parity, CVal_parity, pVal_parity, mStar_parity,
    CornerCompression.S_min_corner, CornerCompression.CVal_corner, CornerCompression.mStar_corner, c0, c1, c2, dVal]
  norm_num

/-- **Section 3b (Strengthened uniform rank-five lower bound `q(L) ≥ m_* ‖L‖_HS²`)**:
For any complex matrix `L ∈ M₁₆(ℂ)` admitting a rank-five left or right support projection `P`
satisfying `A₁(P) - β A₃(P) - γ A₄(P) ≤ 3138 / 100`:
1. `S_prof P ≥ 3826440 / 4411843`;
2. `qWit L ≥ (-175625417 / 9299084800) * hsNormSq L`. -/
theorem parity_corner_uniform_rank5_lower_bound (L P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (hside : P * L = L ∨ L * P = L)
    (hprof : A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 3138 / 100) :
    S_min_parity ≤ S_prof P ∧ mStar_parity * hsNormSq L ≤ qWit L := by
  have hc := section3_parity_corner_constants_and_S_min
  have hc4 := section4_constants_and_S_min
  have hell2_pos : 0 < ell2 := witness_coeffs_and_threshold_identities.2.2.2.2.2.1
  have hc1_pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hsum55 : A_sec 1 P + A_sec 2 P + A_sec 3 P + A_sec 4 P = 55 := by
    have hpars := (pauli4_orthonormal_and_parseval P).2.2.1
    have hnormP : hsNormSq P = 5 := by
      have h : hsInner P P = (5 : ℂ) := by
        have htr : hsInner P P = (Pᴴ * P).trace := by
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [htr, hPH, hP2, hPtr]
      have hself : hsInner P P = (hsNormSq P : ℂ) := by
        unfold hsInner hsNormSq
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hself] at h; exact_mod_cast h
    have hA0 : A_sec 0 P = 25 := by
      unfold A_sec
      have hfilt : Finset.univ.filter (fun w : W4 => pauliWeight w = 0) = {fun _ => 0} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        constructor
        · intro h; funext k; by_contra hne; exact h trivial hne
        · intro h k _; rw [h]; simp
      rw [hfilt, Finset.sum_singleton]
      have h01 : pauli4 (fun _ => 0) = (1 : M4) := by
        ext x y; by_cases hxy : x = y
        · subst hxy; simp [pauli4, pauli1]
        · simp only [pauli4, Matrix.one_apply, hxy, ↓reduceIte]
          have hex : ∃ k : Fin 4, x k ≠ y k := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          rcases hex with ⟨k, hk⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pauli1, hk])
      rw [h01, Matrix.one_mul, hPtr]; norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hpars
    linarith
  have hS_ge : S_min_parity ≤ S_prof P := by
    have hS_id : S_prof P = ell2 * (55 - (A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P)) := by
      unfold S_prof
      have hb : ell2 * betaVal = ell3 - ell2 := by
        rw [hc4.1, mul_div_cancel₀ _ (ne_of_gt hell2_pos)]
      have hg : ell2 * gammaVal = ell4 - ell2 := by
        rw [hc4.2.1, mul_div_cancel₀ _ (ne_of_gt hell2_pos)]
      have hA2 : A_sec 2 P = 55 - A_sec 1 P - A_sec 3 P - A_sec 4 P := by linarith
      rw [hA2]
      linear_combination -A_sec 3 P * hb - A_sec 4 P * hg
    rw [hS_id, ← hc.1]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hell2_pos)
  have hleft : ∀ M : M4, P * M = M → mStar_parity * hsNormSq M ≤ qWit M := by
    intro M hPM
    have hCpos : 0 < CVal_parity := by rw [hc.2.1]; norm_num
    set p1 : ℝ := 55 / CVal_parity
    have hp1_pos : 0 < p1 := div_pos (by norm_num) hCpos
    have hPne : P ≠ 0 := by
      intro h0; rw [h0, Matrix.trace_zero] at hPtr; norm_num at hPtr
    obtain ⟨X₀, ⟨hPX₀, hPDX₀, ha_pos, hbound, _⟩, _⟩ :=
      lemma1_compression_bound_and_sharpness hp1_pos P hPH hP2 hPne
    obtain ⟨z, ⟨hQz, hQEz, _⟩, _⟩ :=
      lemma1_schur_complement_identity hp1_pos P X₀ hPH hP2 hPX₀ hPDX₀
    have hEq2 := (leakage_cauchy_schwarz_and_eigenvalue_bounds hp1_pos P X₀ z
      hPH hP2 hPtr hPX₀ hPDX₀ hQz hQEz).2.2
    have hminpos : 0 < min p1 c1 := lt_min hp1_pos hc1_pos
    have hleak_nn : 0 ≤ min p1 c1 * hsNormSq ((1 - P) * Ep p1 P) :=
      mul_nonneg (le_of_lt hminpos) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ha_ub : (hsInner P X₀).re ≤ (25 / p1 + CVal_parity) / 16 := by
      unfold CVal_parity
      linarith only [hEq2, hS_ge, hleak_nn]
    have hden_pos : 0 < (25 / p1 + CVal_parity) / 16 := by
      have : (25 / p1 + CVal_parity) / 16 = (16 / 11) * CVal_parity / 16 := by
        unfold p1; field_simp [ne_of_gt hCpos]; ring
      linarith [hCpos]
    have hinv_ge : ((25 / p1 + CVal_parity) / 16)⁻¹ ≤ (hsInner P X₀).re⁻¹ :=
      (inv_le_inv₀ hden_pos ha_pos).mpr ha_ub
    have hcoeff : ((25 / p1 + CVal_parity) / 16)⁻¹ - tVal p1 = (121 / CVal_parity - dVal) / 16 := by
      unfold p1 tVal
      field_simp [ne_of_gt hCpos]; ring
    have htr_le : ‖M.trace‖ ^ 2 ≤ 5 * hsNormSq M := by
      have hPM_inner : hsInner P M = M.trace := by
        have h1 : hsInner P M = (Pᴴ * M).trace := by
          unfold hsInner
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
        rw [h1, hPH, hPM]
      set α : ℂ := hsInner P M / 5
      have hnn : 0 ≤ ∑ x : Q4, ∑ y : Q4, ‖M x y - α * P x y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ((∑ x : Q4, ∑ y : Q4, ‖M x y - α * P x y‖ ^ 2 : ℝ) : ℂ) =
          ((hsNormSq M - ‖hsInner P M‖ ^ 2 / 5 : ℝ) : ℂ) := by
        have hpt : ∀ x y : Q4, ((‖M x y - α * P x y‖ ^ 2 : ℝ) : ℂ) =
            star (M x y) * M x y - α * (star (M x y) * P x y) -
            star α * (star (P x y) * M x y) + (star α * α) * (star (P x y) * P x y) := by
          intro x y
          rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
          simp only [star_sub, star_mul']; ring
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have hMM : ∑ x : Q4, ∑ y : Q4, star (M x y) * M x y = (hsNormSq M : ℂ) := by
          unfold hsNormSq; rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hPP : ∑ x : Q4, ∑ y : Q4, star (P x y) * P x y = (5 : ℂ) := by
          have h1 : ∑ x : Q4, ∑ y : Q4, star (P x y) * P x y = (Pᴴ * P).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]
          rw [h1, hPH, hP2, hPtr]
        have hMP : ∑ x : Q4, ∑ y : Q4, star (M x y) * P x y = star (hsInner P M) := by
          unfold hsInner; simp only [star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
        have hPM' : ∑ x : Q4, ∑ y : Q4, star (P x y) * M x y = hsInner P M := by
          unfold hsInner; simp only [Complex.star_def]
        rw [hMM, hPP, hMP, hPM']
        have hnorm_sq : ((‖hsInner P M‖ ^ 2 : ℝ) : ℂ) = star (hsInner P M) * hsInner P M := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp only [Complex.ofReal_sub, Complex.ofReal_div, hnorm_sq, α, Complex.ofReal_ofNat,
          star_div₀, star_ofNat]
        ring
      have hre := congrArg Complex.re hexp
      simp only [Complex.ofReal_re] at hre
      rw [← hPM_inner]; linarith
    have hneg_coeff : (121 / CVal_parity - dVal) / 16 < 0 := by
      have hm_neg : mStar_parity < 0 := hc.2.2.2.2.1
      unfold mStar_parity at hm_neg; linarith
    have hqM := hbound M hPM
    have hstep1 : ((121 / CVal_parity - dVal) / 16) * ‖M.trace‖ ^ 2 ≤
        ((hsInner P X₀).re⁻¹ - tVal p1) * ‖M.trace‖ ^ 2 := by
      rw [← hcoeff]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hstep2 : mStar_parity * hsNormSq M ≤ ((121 / CVal_parity - dVal) / 16) * ‖M.trace‖ ^ 2 := by
      unfold mStar_parity; nlinarith
    linarith
  refine ⟨hS_ge, ?_⟩
  rcases hside with hPL | hLP
  · exact hleft L hPL
  · rw [← (pauli4_orthonormal_and_parseval L).2.2.2.2]
    have hnorm : hsNormSq Lᴴ = hsNormSq L := by
      unfold hsNormSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp [Matrix.conjTranspose_apply]
    rw [← hnorm]
    have hPLh : P * Lᴴ = Lᴴ := by
      calc P * Lᴴ = Pᴴ * Lᴴ := by rw [hPH]
        _ = (L * P)ᴴ := (Matrix.conjTranspose_mul L P).symm
        _ = Lᴴ := by rw [hLP]
    exact hleft Lᴴ hPLh


/-- **Section 3c (Exact rational probability-mass ratios at `F = 0.7476, 0.74765, 0.74767`)**:
1. At `F₁ = 1869/2500 = 0.7476`: `g(F₁) / m_* > 1602 / 10000` (`0.1602`).
2. At `F₂ = 14953/20000 = 0.74765`: `g(F₂) / m_* > 1911 / 10000` (`0.1911`).
3. At `F₃ = 74767/100000 = 0.74767`: `g(F₃) / m_* > 2034 / 10000` (`0.2034`). -/
theorem parity_corner_three_fidelity_probability_thresholds :
    gBernstein F1_thresh / mStar_parity = 85912206281262292741 / 535966238403320312500 ∧
    (1602 : ℝ) / 10000 < gBernstein F1_thresh / mStar_parity ∧
    gBernstein F2_thresh / mStar_parity = 419639123187275822999701 / 2195317712500000000000000 ∧
    (1911 : ℝ) / 10000 < gBernstein F2_thresh / mStar_parity ∧
    gBernstein F3_thresh / mStar_parity = 279212288756357676879868341 / 1372073570312500000000000000 ∧
    (2034 : ℝ) / 10000 < gBernstein F3_thresh / mStar_parity := by
  have hm := section3_parity_corner_constants_and_S_min.2.2.2.1
  rw [hm]
  simp only [gBernstein, F1_thresh, F2_thresh, F3_thresh, c0, c1, c2, c3, c4]
  norm_num

/-- **Section 3 Main Theorem (Parity-resolved corner two-sided support obstruction)**:
For any finite unit-norm ensemble `{(w_i, L_i)}_{i ∈ s}` with witness expectation `g(F)`
at `F ∈ [0.7476, 1]`, the sub-ensemble `Bad` of rank-five seeds whose both support projections
strictly fail the two-sided resolvent certificate satisfies:
1. `A₃(P) < 25/2` and `A₄(P) < 123/50` on both supports;
2. `∑_{i ∈ Bad} w_i ≥ g(F) / m_*`;
3. `0.1602 < ∑_{i ∈ Bad} w_i` (for all `F ≥ 0.7476`);
4. `F ≥ 0.74765 → 0.1911 < ∑_{i ∈ Bad} w_i`;
5. `F ≥ 0.74767 → 0.2034 < ∑_{i ∈ Bad} w_i`. -/
theorem thm_parity_corner_two_sided_support_obstruction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (L : ι → M4) (isR5 : ι → Prop) [DecidablePred isR5]
    (P4 : ι → M4) (PL PR : ι → M4) (F : ℝ)
    (hF_lo : F1_thresh ≤ F) (hF_hi : F ≤ 1)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i)
    (hL_unit : ∀ i ∈ s, hsNormSq (L i) = 1)
    (hR4 : ∀ i ∈ s, ¬ isR5 i →
      (P4 i)ᴴ = P4 i ∧ P4 i * P4 i = P4 i ∧ ((P4 i).trace).re ≤ 4 ∧ P4 i * L i = L i)
    (hR5 : ∀ i ∈ s, isR5 i →
      (PL i)ᴴ = PL i ∧ PL i * PL i = PL i ∧ (PL i).trace = 5 ∧ PL i * L i = L i ∧
      (PR i)ᴴ = PR i ∧ PR i * PR i = PR i ∧ (PR i).trace = 5 ∧ L i * PR i = L i ∧
      (∀ k : Fin 4, (PL i * pauliSiteN 4 k 1).trace = 0 ∧ (PL i * pauliSiteN 4 k 2).trace = 0))
    (hexp : ∑ i ∈ s, w i * qWit (L i) = gBernstein F) :
    let fail3 (P : M4) : Prop := S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
    let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
    (∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50) ∧
    gBernstein F / mStar_parity ≤ ∑ i ∈ Bad, w i ∧
    (1602 : ℝ) / 10000 < ∑ i ∈ Bad, w i ∧
    (F2_thresh ≤ F → (1911 : ℝ) / 10000 < ∑ i ∈ Bad, w i) ∧
    (F3_thresh ≤ F → (2034 : ℝ) / 10000 < ∑ i ∈ Bad, w i) := by
  classical
  dsimp only
  let fail3 : M4 → Prop := fun P => S_prof P + 16 * c1 * hsNormSq ((1 - P) * Ep p0 P) < T_cert
  let Bad := s.filter (fun i => isR5 i ∧ fail3 (PL i) ∧ fail3 (PR i))
  have hc1pos : 0 < c1 := witness_coeffs_and_threshold_identities.2.2.2.2.1
  have hBad_A34 : ∀ i ∈ Bad,
      A_sec 3 (PL i) < 25 / 2 ∧ A_sec 4 (PL i) < 123 / 50 ∧
      A_sec 3 (PR i) < 25 / 2 ∧ A_sec 4 (PR i) < 123 / 50 := by
    intro i hi
    have his : i ∈ s := (Finset.mem_filter.mp hi).1
    rcases (Finset.mem_filter.mp hi).2 with ⟨hr5, hfailL, hfailR⟩
    rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, _, hPRH, hPR2, hPRtr, _, _⟩
    have hSL : S_prof (PL i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailL
    have hSR : S_prof (PR i) < T_cert := by
      have hnn : 0 ≤ 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hfailR
    have hL34 := failed_certificate_A3_A4_bounds (PL i) hPLH hPL2 hPLtr hSL
    have hR34 := failed_certificate_A3_A4_bounds (PR i) hPRH hPR2 hPRtr hSR
    exact ⟨hL34.2.1, hL34.2.2, hR34.2.1, hR34.2.2⟩
  have hpt : ∀ i ∈ s, (if i ∈ Bad then mStar_parity * w i else 0) ≤ w i * qWit (L i) := by
    intro i his
    by_cases hiBad : i ∈ Bad
    · simp only [hiBad, ↓reduceIte]
      rcases (Finset.mem_filter.mp hiBad).2 with ⟨hr5, _, _⟩
      rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, _, _, _, _, halignL⟩
      have hprof := thm2_parity_corner_rank5_profile (PL i) hPLH hPL2 hPLtr halignL
      have hlb := (parity_corner_uniform_rank5_lower_bound (L i) (PL i) hPLH hPL2 hPLtr (Or.inl hPLL) hprof).2
      rw [hL_unit i his, mul_one] at hlb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlb (hw_nn i his)
    · simp only [hiBad, ↓reduceIte]
      have hq_nn : 0 ≤ qWit (L i) := by
        by_cases hr5 : isR5 i
        · rcases hR5 i his hr5 with ⟨hPLH, hPL2, hPLtr, hPLL, hPRH, hPR2, hPRtr, hLPR, _⟩
          have hnotboth : ¬ (fail3 (PL i) ∧ fail3 (PR i)) := fun h =>
            hiBad (Finset.mem_filter.mpr ⟨his, hr5, h⟩)
          have hcert : S_prof (PL i) + 16 * c1 * hsNormSq ((1 - PL i) * Ep p0 (PL i)) ≥ T_cert ∨
              S_prof (PR i) + 16 * c1 * hsNormSq ((1 - PR i) * Ep p0 (PR i)) ≥ T_cert := by
            by_contra h; push Not at h; exact hnotboth h
          exact two_sided_support_certificate_eq3 (L i) (PL i) (PR i)
            hPLH hPL2 hPLtr hPLL hPRH hPR2 hPRtr hLPR hcert
        · rcases hR4 i his hr5 with ⟨hP4H, hP42, hP4tr, hP4L⟩
          exact rank_le_four_witness_nonneg (L i) (P4 i) hP4H hP42 hP4tr hP4L
      exact mul_nonneg (hw_nn i his) hq_nn
  have hsum_le : mStar_parity * ∑ i ∈ Bad, w i ≤ gBernstein F := by
    have h1 := Finset.sum_le_sum hpt
    rw [hexp] at h1
    have hbad_sum : ∑ i ∈ s, (if i ∈ Bad then mStar_parity * w i else 0) =
        mStar_parity * ∑ i ∈ Bad, w i := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Bad]
    linarith only [h1, hbad_sum]
  have hm_neg : mStar_parity < 0 := section3_parity_corner_constants_and_S_min.2.2.2.2.1
  have hF_ge : gBernstein F / mStar_parity ≤ ∑ i ∈ Bad, w i :=
    (div_le_iff_of_neg hm_neg).mpr (by linarith only [hsum_le])
  have hmono : ∀ F_ref : ℝ, 0 ≤ F_ref → F_ref ≤ F →
      gBernstein F_ref / mStar_parity ≤ gBernstein F / mStar_parity := by
    intro F_ref h0 hle
    have hg_le : gBernstein F ≤ gBernstein F_ref := by
      by_cases hEq : F_ref = F
      · rw [hEq]
      · exact le_of_lt (bernstein_mean_antitone_and_F0_ratio.1 F_ref F h0
          (lt_of_le_of_ne hle hEq) hF_hi)
    exact (div_le_iff_of_neg hm_neg).mpr (by
      rw [div_mul_cancel₀ _ (ne_of_lt hm_neg)]; exact hg_le)
  have hth := parity_corner_three_fidelity_probability_thresholds
  refine ⟨hBad_A34, hF_ge, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hth.2.1
      (le_trans (hmono F1_thresh (by unfold F1_thresh; norm_num) hF_lo) hF_ge)
  · intro hF2
    exact lt_of_lt_of_le hth.2.2.2.1
      (le_trans (hmono F2_thresh (by unfold F2_thresh; norm_num) hF2) hF_ge)
  · intro hF3
    exact lt_of_lt_of_le hth.2.2.2.2.2
      (le_trans (hmono F3_thresh (by unfold F3_thresh; norm_num) hF3) hF_ge)

end

end IsotropicZeroErrorSchmidt.ParityCorner
