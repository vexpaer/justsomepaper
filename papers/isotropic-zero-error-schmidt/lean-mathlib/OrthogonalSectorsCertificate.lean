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
import ParityCornerCertificate
import OrthogonalSectorsCore
import OrthogonalSectorsThm1
import OrthogonalSectorsTree

open scoped Matrix BigOperators
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip

namespace IsotropicZeroErrorSchmidt.OrthogonalSectors

/-! ## Section 1: Soundness of `pairMaxQuadZ`, `checkZWit`, `checkWWit`, `checkQWit`, `checkShiftZ`, and `checkTree` -/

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

set_option maxHeartbeats 800000 in
private lemma checkZWit_sound (l0 l1 h1 h2 h3 gap : ℤ) (zw : ZWit)
    (m0 m1 m2 m3 z δ p a b E s : ℝ)
    (hm0 : m1 ≤ m0) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hc2 : m0 + m1 ≤ 8)
    (hz0 : 0 ≤ z) (hδ0 : 0 ≤ δ) (hδh : δ ≤ (8 - (m0 + m1)) / 2)
    (hp0 : 0 ≤ p) (hph : p ≤ (8 - (m0 + m1)) / 2 - δ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (habp : a + b + p = 1)
    (hE_imb : E ^ 2 + ((m0 - m1) / 2 - |a - b|) ^ 2 ≤ δ ^ 2)
    (hs0 : 0 ≤ s)
    (hZ : |a - b| + (1 - p - |a - b|) * s ≤ z + p + 2 * δ)
    (hpur : (8 - (m0 + m1)) / 2 ≤ 1 / 4 →
      Real.sqrt (max 0 (min
        (1 - 4 * ((8 - (m0 + m1)) / 2) + 6 * ((8 - (m0 + m1)) / 2) ^ 2 + (m0 - m1) ^ 2 / 2 - m2 ^ 2 - m3 ^ 2)
        (1 + 2 * (max 0 ((m0 - m1) / 2 - (8 - (m0 + m1)) / 2)) ^ 2 -
          (m2 + 2 * ((8 - (m0 + m1)) / 2)) ^ 2 - (m3 + 2 * ((8 - (m0 + m1)) / 2)) ^ 2))) -
        2 * Real.sqrt 3 * ((8 - (m0 + m1)) / 2) ≤ z)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hh1 : 1024 * m1 ≤ (h1 : ℝ)) (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hgap : gap = max 0 (8 * cD - l0 - l1))
    (hchk : checkZWit l0 l1 h1 h2 h3 gap zw = true) :
    0 ≤ (zWitVal zw : ℝ) ∧ (zWitVal zw : ℝ) ≤ 1024 * z := by
  set h : ℝ := (8 - (m0 + m1)) / 2
  set d : ℝ := m0 - m1
  have hh_nn : 0 ≤ h := by dsimp only [h]; linarith only [hc2]
  have hd_nn : 0 ≤ d := by dsimp only [d]; linarith only [hm0]
  cases zw with
  | zProd zb =>
    unfold checkZWit at hchk
    simp only [zWitVal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨hzb0, hzb_z | hzb_le⟩
    · subst hzb_z; simp; linarith only [hz0]
    · have hzbR : (0 : ℝ) ≤ (zb : ℝ) := by exact_mod_cast hzb0
      refine ⟨hzbR, ?_⟩
      have h1 : |a - b| ≤ 1 - p := by
        rw [abs_le]; constructor <;> linarith only [ha0, hb0, habp]
      have h2 : |a - b| ≤ z + p + 2 * δ := by
        have : 0 ≤ (1 - p - |a - b|) * s := mul_nonneg (by linarith only [h1]) hs0
        linarith only [hZ, this]
      have h3 : d / 2 - |a - b| ≤ δ := by
        have hsq : (d / 2 - |a - b|) ^ 2 ≤ δ ^ 2 := by nlinarith only [hE_imb, sq_nonneg E]
        nlinarith only [hsq, hδ0]
      have h4 : 2 * m0 + m1 - 12 ≤ z := by
        have : 2 * m0 + m1 - 12 = d / 2 - 3 * h := by dsimp only [d, h]; ring
        linarith only [this, h2, h3, hδh, hph]
      have h5 : (zb : ℝ) ≤ 2 * (l0 : ℝ) + (l1 : ℝ) - 12 * 1024 := by
        have h' : ((zb : ℤ) : ℝ) ≤ ((2 * l0 + l1 - 12 * cD : ℤ) : ℝ) := by exact_mod_cast hzb_le
        simp only [cD] at h'; push_cast at h'; linarith only [h']
      linarith only [h4, h5, hl0, hl1]
  | zPur zb s0 s3 =>
    unfold checkZWit at hchk
    simp only [zWitVal, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hzb0, _hs0_nn⟩, hs3_nn⟩, hgap_le⟩, hb0_le⟩, hbh_le⟩, hs3_ge⟩, hzb_le⟩
    have hzbR : (0 : ℝ) ≤ (zb : ℝ) := by exact_mod_cast hzb0
    have hs3R : (0 : ℝ) ≤ (s3 : ℝ) := by exact_mod_cast hs3_nn
    refine ⟨hzbR, ?_⟩
    set h' : ℝ := (gap : ℝ) / 2048
    have hgap_ge : 2048 * h ≤ (gap : ℝ) := by
      have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (gap : ℝ) := by
        rw [hgap]; simp only [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_max_right _ _
      have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
      rw [hcD] at h1; dsimp only [h]; linarith only [h1, hl0, hl1]
    have hh_le_h' : h ≤ h' := by dsimp only [h']; linarith only [hgap_ge]
    have hh'_le : h' ≤ 1 / 4 := by
      have h' : ((2 * gap : ℤ) : ℝ) ≤ ((cD : ℤ) : ℝ) := by exact_mod_cast hgap_le
      simp only [cD] at h'; push_cast at h'; dsimp only [h']; linarith only [h']
    have hh_le_14 : h ≤ 1 / 4 := le_trans hh_le_h' hh'_le
    have hpur' := hpur hh_le_14
    set dlo : ℤ := max 0 (l0 - h1)
    have hdlo_nn : (0 : ℝ) ≤ (dlo : ℝ) := by
      simp only [dlo, Int.cast_max, Int.cast_zero]; exact le_max_left _ _
    have hdlo_le : (dlo : ℝ) ≤ 1024 * d := by
      simp only [dlo, Int.cast_max, Int.cast_zero, Int.cast_sub]
      exact max_le (by linarith only [hd_nn]) (by dsimp only [d]; linarith only [hl0, hh1])
    have hh2_nn : (0 : ℝ) ≤ (h2 : ℝ) := by linarith only [hm2, hh2]
    have hh3_nn : (0 : ℝ) ≤ (h3 : ℝ) := by linarith only [hm3, hh3]
    have hB0_mono : ((s0 : ℝ) / 1024) ^ 2 ≤
        1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m2 ^ 2 - m3 ^ 2 := by
      have hcast : 2 * (s0 : ℝ) ^ 2 ≤ 2 * (1024 : ℝ) ^ 2 - 4 * (gap : ℝ) * 1024 +
          3 * (gap : ℝ) ^ 2 + (dlo : ℝ) ^ 2 - 2 * ((h2 : ℝ) ^ 2 + (h3 : ℝ) ^ 2) := by
        have h' : ((2 * s0 * s0 : ℤ) : ℝ) ≤
            ((2 * cD2 - 4 * gap * cD + 3 * gap * gap + dlo * dlo - 2 * (h2 * h2 + h3 * h3) : ℤ) : ℝ) := by
          exact_mod_cast hb0_le
        simp only [cD, cD2] at h'; push_cast at h'; nlinarith only [h']
      have hpoly : 1 - 4 * h' + 6 * h' ^ 2 ≤ 1 - 4 * h + 6 * h ^ 2 := by
        have hfac : (1 - 4 * h + 6 * h ^ 2) - (1 - 4 * h' + 6 * h' ^ 2) =
            (h' - h) * (4 - 6 * (h + h')) := by ring
        nlinarith only [hfac, hh_le_h', hh'_le, hh_le_14]
      have hd_sq : ((dlo : ℝ) / 1024) ^ 2 ≤ d ^ 2 := by nlinarith only [hdlo_nn, hdlo_le, hd_nn]
      have hm2_sq : m2 ^ 2 ≤ ((h2 : ℝ) / 1024) ^ 2 := by nlinarith only [hm2, hh2, hh2_nn]
      have hm3_sq : m3 ^ 2 ≤ ((h3 : ℝ) / 1024) ^ 2 := by nlinarith only [hm3, hh3, hh3_nn]
      have hdiv : ((s0 : ℝ) / 1024) ^ 2 ≤
          1 - 4 * h' + 6 * h' ^ 2 + ((dlo : ℝ) / 1024) ^ 2 / 2 -
            ((h2 : ℝ) / 1024) ^ 2 - ((h3 : ℝ) / 1024) ^ 2 := by
        dsimp only [h']; nlinarith only [hcast]
      linarith only [hdiv, hpoly, hd_sq, hm2_sq, hm3_sq]
    have hBh_mono : ((s0 : ℝ) / 1024) ^ 2 ≤
        1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m2 + 2 * h) ^ 2 - (m3 + 2 * h) ^ 2 := by
      have hcast : 2 * (s0 : ℝ) ^ 2 ≤ 2 * (1024 : ℝ) ^ 2 +
          (max (0 : ℝ) ((dlo : ℝ) - (gap : ℝ))) ^ 2 -
          2 * (((h2 : ℝ) + (gap : ℝ)) ^ 2 + ((h3 : ℝ) + (gap : ℝ)) ^ 2) := by
        have h' : ((2 * s0 * s0 : ℤ) : ℝ) ≤
            ((2 * cD2 + max 0 (dlo - gap) * max 0 (dlo - gap) -
              2 * ((h2 + gap) * (h2 + gap) + (h3 + gap) * (h3 + gap)) : ℤ) : ℝ) := by
          exact_mod_cast hbh_le
        simp only [cD2, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat] at h'
        nlinarith only [h']
      have hmax_le : max (0 : ℝ) ((dlo : ℝ) - (gap : ℝ)) ≤ 2048 * max 0 (d / 2 - h) := by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2048), mul_zero]
        exact max_le (le_max_left _ _) (le_trans (by linarith only [hdlo_le, hgap_ge]) (le_max_right _ _))
      have hmax_sq : (max (0 : ℝ) ((dlo : ℝ) - (gap : ℝ))) ^ 2 ≤ (2048 * max 0 (d / 2 - h)) ^ 2 := by
        have h1 : (0 : ℝ) ≤ max 0 ((dlo : ℝ) - (gap : ℝ)) := le_max_left _ _
        nlinarith only [h1, hmax_le]
      have hm2h_sq : (1024 * (m2 + 2 * h)) ^ 2 ≤ ((h2 : ℝ) + (gap : ℝ)) ^ 2 := by
        have h1 : 0 ≤ 1024 * (m2 + 2 * h) := by linarith only [hm2, hh_nn]
        have h2' : 1024 * (m2 + 2 * h) ≤ (h2 : ℝ) + (gap : ℝ) := by linarith only [hh2, hgap_ge]
        nlinarith only [h1, h2']
      have hm3h_sq : (1024 * (m3 + 2 * h)) ^ 2 ≤ ((h3 : ℝ) + (gap : ℝ)) ^ 2 := by
        have h1 : 0 ≤ 1024 * (m3 + 2 * h) := by linarith only [hm3, hh_nn]
        have h2' : 1024 * (m3 + 2 * h) ≤ (h3 : ℝ) + (gap : ℝ) := by linarith only [hh3, hgap_ge]
        nlinarith only [h1, h2']
      nlinarith only [hcast, hmax_sq, hm2h_sq, hm3h_sq]
    have hs0_le : (s0 : ℝ) / 1024 ≤
        Real.sqrt (max 0 (min
          (1 - 4 * h + 6 * h ^ 2 + d ^ 2 / 2 - m2 ^ 2 - m3 ^ 2)
          (1 + 2 * (max 0 (d / 2 - h)) ^ 2 - (m2 + 2 * h) ^ 2 - (m3 + 2 * h) ^ 2))) := by
      exact Real.le_sqrt_of_sq_le (le_trans (le_min hB0_mono hBh_mono) (le_max_right _ _))
    have hs3_le : 2 * Real.sqrt 3 * h ≤ (s3 : ℝ) / 1024 := by
      have hcast : 3 * (gap : ℝ) ^ 2 ≤ (s3 : ℝ) ^ 2 := by
        have h' : ((3 * gap * gap : ℤ) : ℝ) ≤ ((s3 * s3 : ℤ) : ℝ) := by exact_mod_cast hs3_ge
        push_cast at h'; nlinarith only [h']
      have hsq : (2048 * Real.sqrt 3 * h) ^ 2 ≤ (s3 : ℝ) ^ 2 := by
        have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h1 : (2048 * Real.sqrt 3 * h) ^ 2 = 3 * (2048 * h) ^ 2 := by
          linear_combination (2048 * h) ^ 2 * hsq3
        have h2 : (2048 * h) ^ 2 ≤ (gap : ℝ) ^ 2 := by nlinarith only [hh_nn, hgap_ge]
        nlinarith only [h1, h2, hcast]
      have hnn1 : 0 ≤ 2048 * Real.sqrt 3 * h := by positivity
      nlinarith only [hsq, hnn1, hs3R]
    have hzb_leR : (zb : ℝ) ≤ (s0 : ℝ) - (s3 : ℝ) := by exact_mod_cast hzb_le
    linarith only [hzb_leR, hs0_le, hs3_le, hpur']

set_option maxHeartbeats 800000 in
private lemma checkWWit_sound (l0 l1 h0 gap : ℤ) (ww : WWit)
    (m0 m1 w δ p a b E s : ℝ)
    (hm0 : m1 ≤ m0) (hc2 : m0 + m1 ≤ 8)
    (hw0 : 0 ≤ w) (hδ0 : 0 ≤ δ) (hδh : δ ≤ (8 - (m0 + m1)) / 2)
    (hp0 : 0 ≤ p) (hph : p ≤ (8 - (m0 + m1)) / 2 - δ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (habp : a + b + p = 1)
    (hE0 : 0 ≤ E) (hE_imb : E ^ 2 + ((m0 - m1) / 2 - |a - b|) ^ 2 ≤ δ ^ 2)
    (hs1 : s ≤ 1)
    (hW2 : 2 * Real.sqrt (a * b) * Real.sqrt (2 - s) - 2 * E ≤ w / Real.sqrt 2)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1) (hh0 : 1024 * m0 ≤ (h0 : ℝ))
    (hgap : gap = max 0 (8 * cD - l0 - l1))
    (hchk : checkWWit l1 h0 gap ww = true) :
    0 ≤ (wWitVal ww : ℝ) ∧ (wWitVal ww : ℝ) ≤ 1024 * w := by
  cases ww with
  | wZero =>
    simp only [wWitVal, Int.cast_zero]
    exact ⟨le_refl _, by linarith only [hw0]⟩
  | wPos db sw0 swh s2 =>
    unfold checkWWit at hchk
    simp only [wWitVal, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdb0, _hsw0_nn⟩, _hswh_nn⟩, hs2_nn⟩, hgap_le⟩, hl1_ge⟩, hsw0_le⟩, hswh_le⟩, hs2_ge⟩, hdb_le1⟩, hdb_le2⟩
    have hdbR : (0 : ℝ) ≤ (db : ℝ) := by exact_mod_cast hdb0
    have hs2R : (0 : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast hs2_nn
    refine ⟨hdbR, ?_⟩
    set h : ℝ := (8 - (m0 + m1)) / 2
    set d : ℝ := m0 - m1
    have hh_nn : 0 ≤ h := by dsimp only [h]; linarith only [hc2]
    have hd_nn : 0 ≤ d := by dsimp only [d]; linarith only [hm0]
    have hgap_ge : 2048 * h ≤ (gap : ℝ) := by
      have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (gap : ℝ) := by
        rw [hgap]; simp only [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_max_right _ _
      have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
      rw [hcD] at h1; dsimp only [h]; linarith only [h1, hl0, hl1]
    have hh_le1 : h ≤ 1 := by
      have h' : ((gap : ℤ) : ℝ) ≤ ((2 * cD : ℤ) : ℝ) := by exact_mod_cast hgap_le
      simp only [cD] at h'; push_cast at h'; linarith only [h', hgap_ge]
    have hl1_geR : 3 * 1024 ≤ (l1 : ℝ) := by
      have h' : ((3 * cD : ℤ) : ℝ) ≤ ((l1 : ℤ) : ℝ) := by exact_mod_cast hl1_ge
      simp only [cD] at h'; push_cast at h'; linarith only [h']
    have hdh_eq : d / 2 + h = 4 - m1 := by dsimp only [d, h]; ring
    have hdh_le1 : d / 2 + h ≤ 1 := by linarith only [hdh_eq, hl1, hl1_geR]
    have hdiff : |a - b| ≤ d / 2 + δ := by
      have hsq : (d / 2 - |a - b|) ^ 2 ≤ δ ^ 2 := by nlinarith only [hE_imb, sq_nonneg E]
      nlinarith only [hsq, hδ0]
    have hE_le_δ : E ≤ δ := by
      have hsq : E ^ 2 ≤ δ ^ 2 := by nlinarith only [hE_imb, sq_nonneg (d / 2 - |a - b|)]
      nlinarith only [hsq, hE0, hδ0]
    have hw_ge_wstar : Real.sqrt (8 * a * b) - 2 * Real.sqrt 2 * δ ≤ w := by
      have h1_le_s : (1 : ℝ) ≤ Real.sqrt (2 - s) :=
        Real.le_sqrt_of_sq_le (by linarith only [hs1])
      have hab_nn : 0 ≤ a * b := mul_nonneg ha0 hb0
      have h8ab_eq : Real.sqrt (8 * a * b) = 2 * Real.sqrt 2 * Real.sqrt (a * b) := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq_ab : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab_nn
        have hlhs_nn : 0 ≤ Real.sqrt (8 * a * b) := Real.sqrt_nonneg _
        have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (a * b) := by positivity
        have hsq : (Real.sqrt (8 * a * b)) ^ 2 = (2 * Real.sqrt 2 * Real.sqrt (a * b)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hsq2, hsq_ab]; ring
        nlinarith only [hsq, hlhs_nn, hrhs_nn]
      have hstep1 : Real.sqrt (8 * a * b) ≤ Real.sqrt 2 * (2 * Real.sqrt (a * b) * Real.sqrt (2 - s)) := by
        rw [h8ab_eq]
        have hnn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (a * b) := by positivity
        nlinarith only [hnn, h1_le_s]
      have hmul := mul_le_mul_of_nonneg_left hW2 (Real.sqrt_nonneg 2)
      have hdiv : Real.sqrt 2 * (w / Real.sqrt 2) = w := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hs2_ne]
      rw [mul_sub, hdiv] at hmul
      have hE_mul : 2 * Real.sqrt 2 * E ≤ 2 * Real.sqrt 2 * δ :=
        mul_le_mul_of_nonneg_left hE_le_δ (by positivity)
      linarith only [hstep1, hmul, hE_mul]
    have hmin := w_star_endpoint_min hh_nn hh_le1 hd_nn hdh_le1 hδ0 hδh hp0 hph habp hdiff
    have hmin_w : min (Real.sqrt (2 * (1 - h) ^ 2 - d ^ 2 / 2))
        (Real.sqrt (2 * (1 - (d / 2 + h) ^ 2)) - 2 * Real.sqrt 2 * h) ≤ w :=
      le_trans hmin hw_ge_wstar
    have hsw0_bound : (sw0 : ℝ) / 1024 ≤ Real.sqrt (2 * (1 - h) ^ 2 - d ^ 2 / 2) := by
      set dhi : ℤ := max 0 (h0 - l1)
      have hdhi_ge : 1024 * d ≤ (dhi : ℝ) := by
        simp only [dhi, Int.cast_max, Int.cast_zero, Int.cast_sub]
        exact le_trans (by dsimp only [d]; linarith only [hh0, hl1]) (le_max_right _ _)
      have hcast : 2 * (sw0 : ℝ) ^ 2 ≤ (2 * 1024 - (gap : ℝ)) ^ 2 - (dhi : ℝ) ^ 2 := by
        have h' : ((2 * sw0 * sw0 : ℤ) : ℝ) ≤
            (((2 * cD - gap) * (2 * cD - gap) - dhi * dhi : ℤ) : ℝ) := by exact_mod_cast hsw0_le
        simp only [cD] at h'; push_cast at h'; nlinarith only [h']
      have hgap_sq : (2 * 1024 - (gap : ℝ)) ^ 2 ≤ (2 * 1024 * (1 - h)) ^ 2 := by
        have h1 : 0 ≤ 2 * 1024 - (gap : ℝ) := by
          have h' : ((gap : ℤ) : ℝ) ≤ ((2 * cD : ℤ) : ℝ) := by exact_mod_cast hgap_le
          simp only [cD] at h'; push_cast at h'; linarith only [h']
        have h2 : 2 * 1024 - (gap : ℝ) ≤ 2 * 1024 * (1 - h) := by linarith only [hgap_ge]
        nlinarith only [h1, h2]
      have hd_sq : (1024 * d) ^ 2 ≤ (dhi : ℝ) ^ 2 := by nlinarith only [hd_nn, hdhi_ge]
      exact Real.le_sqrt_of_sq_le (by nlinarith only [hcast, hgap_sq, hd_sq])
    have hswh_bound : (swh : ℝ) / 1024 ≤ Real.sqrt (2 * (1 - (d / 2 + h) ^ 2)) := by
      have hcast : (swh : ℝ) ^ 2 ≤ 2 * ((1024 : ℝ) ^ 2 - (4 * 1024 - (l1 : ℝ)) ^ 2) := by
        have h' : ((swh * swh : ℤ) : ℝ) ≤
            ((2 * (cD2 - (4 * cD - l1) * (4 * cD - l1)) : ℤ) : ℝ) := by exact_mod_cast hswh_le
        simp only [cD, cD2] at h'; push_cast at h'; nlinarith only [h']
      have hdh_nn : 0 ≤ d / 2 + h := by linarith only [hd_nn, hh_nn]
      have hdh_le_l1 : 1024 * (d / 2 + h) ≤ 4 * 1024 - (l1 : ℝ) := by linarith only [hdh_eq, hl1]
      have hsq : (1024 * (d / 2 + h)) ^ 2 ≤ (4 * 1024 - (l1 : ℝ)) ^ 2 := by
        nlinarith only [hdh_nn, hdh_le_l1]
      exact Real.le_sqrt_of_sq_le (by nlinarith only [hcast, hsq])
    have hs2_bound : 2 * Real.sqrt 2 * h ≤ (s2 : ℝ) / 1024 := by
      have hcast : 2 * (gap : ℝ) ^ 2 ≤ (s2 : ℝ) ^ 2 := by
        have h' : ((2 * gap * gap : ℤ) : ℝ) ≤ ((s2 * s2 : ℤ) : ℝ) := by exact_mod_cast hs2_ge
        push_cast at h'; nlinarith only [h']
      have hsq : (2048 * Real.sqrt 2 * h) ^ 2 ≤ (s2 : ℝ) ^ 2 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h1 : (2048 * Real.sqrt 2 * h) ^ 2 = 2 * (2048 * h) ^ 2 := by
          linear_combination (2048 * h) ^ 2 * hsq2
        have h2 : (2048 * h) ^ 2 ≤ (gap : ℝ) ^ 2 := by nlinarith only [hh_nn, hgap_ge]
        nlinarith only [h1, h2, hcast]
      have hnn1 : 0 ≤ 2048 * Real.sqrt 2 * h := by positivity
      nlinarith only [hsq, hnn1, hs2R]
    have hdb1R : (db : ℝ) ≤ (sw0 : ℝ) := by exact_mod_cast hdb_le1
    have hdb2R : (db : ℝ) ≤ (swh : ℝ) - (s2 : ℝ) := by exact_mod_cast hdb_le2
    have hdb_min : (db : ℝ) / 1024 ≤ min (Real.sqrt (2 * (1 - h) ^ 2 - d ^ 2 / 2))
        (Real.sqrt (2 * (1 - (d / 2 + h) ^ 2)) - 2 * Real.sqrt 2 * h) :=
      le_min (by linarith only [hdb1R, hsw0_bound]) (by linarith only [hdb2R, hswh_bound, hs2_bound])
    linarith only [hdb_min, hmin_w]

set_option maxHeartbeats 1200000 in
private lemma checkQWit_sound (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ) (qw : QWit)
    (m0 m1 m2 m3 q z w δ p a b E s : ℝ)
    (hm0 : m1 ≤ m0) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (hc2 : m0 + m1 ≤ 8)
    (hq_nn : 0 ≤ q) (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ (8 - (m0 + m1)) / 2)
    (hp0 : 0 ≤ p) (hph : p ≤ (8 - (m0 + m1)) / 2 - δ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (habp : a + b + p = 1)
    (hE0 : 0 ≤ E) (hE_imb : E ^ 2 + ((m0 - m1) / 2 - |a - b|) ^ 2 ≤ δ ^ 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hZ : |a - b| + (1 - p - |a - b|) * s ≤ z + p + 2 * δ)
    (hW1 : 2 * Real.sqrt (a * b) * Real.sqrt s - E ≤ w / Real.sqrt 2)
    (hW2 : 2 * Real.sqrt (a * b) * Real.sqrt (2 - s) - 2 * E ≤ w / Real.sqrt 2)
    (hpur : (8 - (m0 + m1)) / 2 ≤ 1 / 4 →
      Real.sqrt (max 0 (min
        (1 - 4 * ((8 - (m0 + m1)) / 2) + 6 * ((8 - (m0 + m1)) / 2) ^ 2 + (m0 - m1) ^ 2 / 2 - m2 ^ 2 - m3 ^ 2)
        (1 + 2 * (max 0 ((m0 - m1) / 2 - (8 - (m0 + m1)) / 2)) ^ 2 -
          (m2 + 2 * ((8 - (m0 + m1)) / 2)) ^ 2 - (m3 + 2 * ((8 - (m0 + m1)) / 2)) ^ 2))) -
        2 * Real.sqrt 3 * ((8 - (m0 + m1)) / 2) ≤ z)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hl0 : (l0 : ℝ) ≤ 1024 * m0) (hl1 : (l1 : ℝ) ≤ 1024 * m1)
    (hl2 : (l2 : ℝ) ≤ 1024 * m2) (hl3 : (l3 : ℝ) ≤ 1024 * m3)
    (hh0 : 1024 * m0 ≤ (h0 : ℝ)) (hh1 : 1024 * m1 ≤ (h1 : ℝ))
    (hh2 : 1024 * m2 ≤ (h2 : ℝ)) (hh3 : 1024 * m3 ≤ (h3 : ℝ))
    (hchk : checkQWit l0 l1 l2 l3 h0 h1 h2 h3 qw = true) :
    0 ≤ (qWitVal qw : ℝ) ∧ (qWitVal qw : ℝ) ≤ 1024 * q := by
  set h : ℝ := (8 - (m0 + m1)) / 2
  set d : ℝ := m0 - m1
  have hh_nn : 0 ≤ h := by dsimp only [h]; linarith only [hc2]
  have hab_nn : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hrT : |a - b| ^ 2 + (2 * Real.sqrt (a * b)) ^ 2 = (1 - p) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hab_nn]
    have : a + b = 1 - p := by linarith only [habp]
    nlinarith only [this]
  have hr_le_R0 : |a - b| ≤ 1 - p := by
    rw [abs_le]; constructor <;> linarith only [ha0, hb0, habp]
  cases qw with
  | qPar q_int =>
    unfold checkQWit at hchk
    simp only [qWitVal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨⟨⟨⟨hq0, hl0_nn⟩, hl1_nn⟩, hl2_nn⟩, hl3_nn⟩, hcase⟩
    have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
    refine ⟨hqR, ?_⟩
    rcases hcase with (hqz | hlin) | hquad
    · subst hqz; simp; linarith only [hq_nn]
    · have hlinR : (q_int : ℝ) ≤ (l0 : ℝ) + (l1 : ℝ) + (l2 : ℝ) + (l3 : ℝ) - 9 * 1024 := by
        have h' : ((q_int : ℤ) : ℝ) ≤ ((l0 + l1 + l2 + l3 - 9 * cD : ℤ) : ℝ) := by exact_mod_cast hlin
        simp only [cD] at h'; push_cast at h'; linarith only [h']
      linarith only [hlinR, hl0, hl1, hl2, hl3, hc_par]
    · have hq_cast : 856 * (1024 : ℝ) ^ 2 + 32 * 1024 * (q_int : ℝ) + 18 * (q_int : ℝ) ^ 2 ≤
          25 * ((l0 : ℝ) ^ 2 + (l1 : ℝ) ^ 2 + (l2 : ℝ) ^ 2 + (l3 : ℝ) ^ 2) := by
        have h' : ((856 * cD2 + 32 * cD * q_int + 18 * q_int * q_int : ℤ) : ℝ) ≤
            ((25 * (l0 * l0 + l1 * l1 + l2 * l2 + l3 * l3) : ℤ) : ℝ) := by exact_mod_cast hquad
        simp only [cD, cD2] at h'; push_cast at h'; nlinarith only [h']
      have hl0R : (0 : ℝ) ≤ (l0 : ℝ) := by exact_mod_cast hl0_nn
      have hl1R : (0 : ℝ) ≤ (l1 : ℝ) := by exact_mod_cast hl1_nn
      have hl2R : (0 : ℝ) ≤ (l2 : ℝ) := by exact_mod_cast hl2_nn
      have hl3R : (0 : ℝ) ≤ (l3 : ℝ) := by exact_mod_cast hl3_nn
      have hl_sq : (l0 : ℝ) ^ 2 + (l1 : ℝ) ^ 2 + (l2 : ℝ) ^ 2 + (l3 : ℝ) ^ 2 ≤
          (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) := by
        nlinarith only [hl0R, hl1R, hl2R, hl3R, hl0, hl1, hl2, hl3]
      have hbp_sc : 25 * ((1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2)) ≤
          856 * (1024 : ℝ) ^ 2 + 32 * 1024 * (1024 * q) + 18 * (1024 * q) ^ 2 := by
        nlinarith only [hbp]
      have hfac : ((q_int : ℝ) - 1024 * q) * (32 * 1024 + 18 * ((q_int : ℝ) + 1024 * q)) ≤ 0 := by
        nlinarith only [hq_cast, hl_sq, hbp_sc]
      have hpos : 0 < 32 * 1024 + 18 * ((q_int : ℝ) + 1024 * q) := by linarith only [hqR, hq_nn]
      nlinarith only [hfac, hpos]
  | qOrth q_int zw ww =>
    unfold checkQWit at hchk
    simp only [qWitVal, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨⟨hq0, hzw_chk⟩, hww_chk⟩, hq_sq⟩
    have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
    refine ⟨hqR, ?_⟩
    set gap : ℤ := max 0 (8 * cD - l0 - l1)
    have ⟨hzb0, hzb_le⟩ := checkZWit_sound l0 l1 h1 h2 h3 gap zw m0 m1 m2 m3 z δ p a b E s
      hm0 hm2 hm3 hc2 hz0 hδ0 hδh hp0 hph ha0 hb0 habp hE_imb hs0 hZ hpur hl0 hl1 hh1 hh2 hh3 rfl hzw_chk
    have ⟨hdb0, hdb_le⟩ := checkWWit_sound l0 l1 h0 gap ww m0 m1 w δ p a b E s
      hm0 hc2 hw0 hδ0 hδh hp0 hph ha0 hb0 habp hE0 hE_imb hs1 hW2 hl0 hl1 hh0 rfl hww_chk
    have hq_sqR : (q_int : ℝ) ^ 2 ≤ (zWitVal zw : ℝ) ^ 2 + (wWitVal ww : ℝ) ^ 2 := by
      have h' : ((q_int * q_int : ℤ) : ℝ) ≤
          ((zWitVal zw * zWitVal zw + wWitVal ww * wWitVal ww : ℤ) : ℝ) := by exact_mod_cast hq_sq
      push_cast at h'; nlinarith only [h']
    have hzw_sc : (zWitVal zw : ℝ) ^ 2 + (wWitVal ww : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by
      nlinarith only [hzb0, hzb_le, hdb0, hdb_le, hzw]
    nlinarith only [hq_sqR, hzw_sc, hqR, hq_nn]
  | qGap0 q_int =>
    unfold checkQWit at hchk
    simp only [qWitVal, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨hgap0, hq0⟩, hq_le⟩
    have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
    refine ⟨hqR, ?_⟩
    have hgap_ge : 2048 * h ≤ (max 0 (8 * cD - l0 - l1) : ℝ) := by
      have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (max 0 (8 * cD - l0 - l1) : ℝ) := by
        simp only [Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_max_right _ _
      have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
      rw [hcD] at h1; dsimp only [h]; linarith only [h1, hl0, hl1]
    have hgapR : (max 0 (8 * cD - l0 - l1) : ℝ) = 0 := by exact_mod_cast hgap0
    have hh_zero : h = 0 := by linarith only [hh_nn, hgap_ge, hgapR]
    have hδ_zero : δ = 0 := by linarith only [hδ0, hδh, hh_zero]
    have hp_zero : p = 0 := by linarith only [hp0, hph, hh_zero, hδ_zero]
    have hE_zero : E = 0 := by
      have hsq : E ^ 2 ≤ 0 := by nlinarith only [hE_imb, hδ_zero, sq_nonneg (d / 2 - |a - b|)]
      nlinarith only [hsq, hE0]
    have hpair := (shared_axis_paired_ineq (abs_nonneg (a - b)) (by positivity : 0 ≤ 2 * Real.sqrt (a * b))
      (by positivity : 0 ≤ w / Real.sqrt 2) hE0 hs0 hs1 hrT
      (by
        have : 0 ≤ (1 - p - |a - b|) * s := mul_nonneg (by linarith only [hr_le_R0]) hs0
        linarith only [hZ, this, hp_zero, hδ_zero])
      hW1 hW2).2
    rw [hp_zero, hE_zero] at hpair
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hw_div_sq : (w / Real.sqrt 2) ^ 2 = w ^ 2 / 2 := by rw [div_pow, hsq2]
    have h1_le_q2 : 1 ≤ q ^ 2 := by nlinarith only [hpair, hw_div_sq, hzw, sq_nonneg w]
    have h1_le_q : 1 ≤ q := by nlinarith only [h1_le_q2, hq_nn]
    have hq_leR : (q_int : ℝ) ≤ 1024 := by
      have h' : ((q_int : ℤ) : ℝ) ≤ ((cD : ℤ) : ℝ) := by exact_mod_cast hq_le
      simp only [cD] at h'; push_cast at h'; linarith only [h']
    linarith only [hq_leR, h1_le_q]
  | qC2 q_int =>
    unfold checkQWit at hchk
    simp only [qWitVal, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨⟨⟨hgap_pos, _hgap_lt⟩, hq0⟩, hq_lt⟩, hpoly⟩
    have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
    refine ⟨hqR, ?_⟩
    set gap : ℤ := max 0 (8 * cD - l0 - l1)
    set h' : ℝ := (gap : ℝ) / 2048
    set J : ℝ := (q_int : ℝ) / 1024
    have hgap_ge : 2048 * h ≤ (gap : ℝ) := by
      have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (gap : ℝ) := by
        simp only [gap, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_max_right _ _
      have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
      rw [hcD] at h1; dsimp only [h]; linarith only [h1, hl0, hl1]
    have hh_le_h' : h ≤ h' := by dsimp only [h']; linarith only [hgap_ge]
    have hh'_pos : 0 < h' := by
      have h1 : (0 : ℝ) < (gap : ℝ) := by exact_mod_cast hgap_pos
      dsimp only [h']; linarith only [h1]
    have hJ0 : 0 ≤ J := by dsimp only [J]; linarith only [hqR]
    have hJ_lt : J < 1 - 2 * h' := by
      have h1 : (q_int : ℝ) < 1024 - (gap : ℝ) := by
        have h' : ((q_int : ℤ) : ℝ) < ((cD - gap : ℤ) : ℝ) := by exact_mod_cast hq_lt
        simp only [cD] at h'; push_cast at h'; linarith only [h']
      dsimp only [J, h']; linarith only [h1]
    by_cases hq_ge : 1 - 2 * h' ≤ q
    · have : J ≤ q := le_trans (le_of_lt hJ_lt) hq_ge
      dsimp only [J] at this; linarith only [this]
    · push Not at hq_ge
      have hδh' : δ ≤ h' := le_trans hδh hh_le_h'
      have hph' : p ≤ h' - δ := le_trans hph (by linarith only [hh_le_h'])
      have hE_le_δ : E ≤ δ := by
        have hsq : E ^ 2 ≤ δ ^ 2 := by nlinarith only [hE_imb, sq_nonneg (d / 2 - |a - b|)]
        nlinarith only [hsq, hE0, hδ0]
      have hw_le_q : w ≤ q := by nlinarith only [hw0, hq_nn, hzw, sq_nonneg z]
      have hsharp := (shared_axis_sharper_ineq hδ0 hδh' hp0 hph' hz0 hw0 hq_nn hw_le_q
        (abs_nonneg (a - b)) hr_le_R0 (by positivity : 0 ≤ 2 * Real.sqrt (a * b))
        hE0 hE_le_δ hs0 hs1 rfl hrT hZ hW2 hq_ge).2
      have hrZ : |a - b| ≤ z + p + 2 * δ := by
        have : 0 ≤ (1 - p - |a - b|) * s := mul_nonneg (by linarith only [hr_le_R0]) hs0
        linarith only [hZ, this]
      have hd_lo : ((l0 : ℝ) - (h1 : ℝ)) / 1024 ≤ d := by dsimp only [d]; linarith only [hl0, hh1]
      set km : ℤ := max 0 (max (l0 - h1 - 2 * cD) (l0 - h1 - 2 * q_int - 2 * gap))
      set gm : ℤ := max 0 (gap * gap - km * km)
      have hkm_eq : (km : ℝ) / 2048 =
          max 0 (max (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - 1)
                     (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - J - 2 * h')) := by
        simp only [km, cD, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        rw [max_div_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2048), zero_div,
            max_div_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2048)]
        dsimp only [J, h']; congr 1; congr 1 <;> ring
      have hgm_eq : (gm : ℝ) / (1024 : ℝ) ^ 2 =
          4 * max 0 (h' ^ 2 - (max 0 (max (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - 1)
                                          (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - J - 2 * h'))) ^ 2) := by
        rw [← hkm_eq]
        simp only [gm, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul]
        rw [max_div_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (1024 : ℝ) ^ 2), zero_div,
            mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_zero]
        dsimp only [h']; congr 1; ring
      have htest :
          let κ := max 0 (max (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - 1)
                              (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - J - 2 * h'))
          let G := max 0 (h' ^ 2 - κ ^ 2)
          (2 * ((J + 2 * h') ^ 2 - 1) + 4 * G) * (3 * J + 8 * h') + 4 * G * J < 0 := by
        dsimp only
        rw [← hgm_eq]
        have hcast : (2 * (((q_int : ℝ) + (gap : ℝ)) ^ 2 - (1024 : ℝ) ^ 2) + (gm : ℝ)) *
            (3 * (q_int : ℝ) + 4 * (gap : ℝ)) + (gm : ℝ) * (q_int : ℝ) < 0 := by
          have h' : (((2 * ((q_int + gap) * (q_int + gap) - cD2) + gm) *
              (3 * q_int + 4 * gap) + gm * q_int : ℤ) : ℝ) < 0 := by exact_mod_cast hpoly
          simp only [cD2] at h'; push_cast at h'; nlinarith only [h']
        have hid : ((2 * ((J + 2 * h') ^ 2 - 1) + (gm : ℝ) / (1024 : ℝ) ^ 2) * (3 * J + 8 * h') +
            (gm : ℝ) / (1024 : ℝ) ^ 2 * J) * (1024 : ℝ) ^ 3 =
            (2 * (((q_int : ℝ) + (gap : ℝ)) ^ 2 - (1024 : ℝ) ^ 2) + (gm : ℝ)) *
              (3 * (q_int : ℝ) + 4 * (gap : ℝ)) + (gm : ℝ) * (q_int : ℝ) := by
          dsimp only [J, h']; ring
        have hpos3 : (0 : ℝ) < (1024 : ℝ) ^ 3 := by positivity
        nlinarith only [hcast, hid, hpos3]
      have hJ_lt_q := shared_axis_test2_sharper hh'_pos hδ0 hδh' hp0 hph' hz0 hw0 hq_nn hzw
        (by linarith only [hr_le_R0, hp0]) hrZ hd_lo hE0 hE_imb hsharp hJ0 hJ_lt htest
      dsimp only [J] at hJ_lt_q; linarith only [hJ_lt_q]
  | qC3 q_int =>
    unfold checkQWit at hchk
    simp only [qWitVal, Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    rcases hchk with ⟨⟨⟨⟨hgap_pos, _hgap_lt⟩, hq0⟩, hq_lt⟩, hpoly⟩
    have hqR : (0 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq0
    refine ⟨hqR, ?_⟩
    set gap : ℤ := max 0 (8 * cD - l0 - l1)
    set h' : ℝ := (gap : ℝ) / 2048
    set J : ℝ := (q_int : ℝ) / 1024
    have hgap_ge : 2048 * h ≤ (gap : ℝ) := by
      have h1 : (8 * cD - l0 - l1 : ℝ) ≤ (gap : ℝ) := by
        simp only [gap, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        exact le_max_right _ _
      have hcD : (cD : ℝ) = 1024 := by unfold cD; norm_num
      rw [hcD] at h1; dsimp only [h]; linarith only [h1, hl0, hl1]
    have hh_le_h' : h ≤ h' := by dsimp only [h']; linarith only [hgap_ge]
    have hh'_pos : 0 < h' := by
      have h1 : (0 : ℝ) < (gap : ℝ) := by exact_mod_cast hgap_pos
      dsimp only [h']; linarith only [h1]
    have hJ0 : 0 ≤ J := by dsimp only [J]; linarith only [hqR]
    have hJ_lt : J < 1 - 2 * h' := by
      have h1 : (q_int : ℝ) < 1024 - (gap : ℝ) := by
        have h' : ((q_int : ℤ) : ℝ) < ((cD - gap : ℤ) : ℝ) := by exact_mod_cast hq_lt
        simp only [cD] at h'; push_cast at h'; linarith only [h']
      dsimp only [J, h']; linarith only [h1]
    by_cases hq_ge : 1 - 2 * h' ≤ q
    · have : J ≤ q := le_trans (le_of_lt hJ_lt) hq_ge
      dsimp only [J] at this; linarith only [this]
    · push Not at hq_ge
      have hδh' : δ ≤ h' := le_trans hδh hh_le_h'
      have hph' : p ≤ h' - δ := le_trans hph (by linarith only [hh_le_h'])
      have hE_le_δ : E ≤ δ := by
        have hsq : E ^ 2 ≤ δ ^ 2 := by nlinarith only [hE_imb, sq_nonneg (d / 2 - |a - b|)]
        nlinarith only [hsq, hE0, hδ0]
      have hw_le_q : w ≤ q := by nlinarith only [hw0, hq_nn, hzw, sq_nonneg z]
      have hsharp := (shared_axis_sharper_ineq hδ0 hδh' hp0 hph' hz0 hw0 hq_nn hw_le_q
        (abs_nonneg (a - b)) hr_le_R0 (by positivity : 0 ≤ 2 * Real.sqrt (a * b))
        hE0 hE_le_δ hs0 hs1 rfl hrT hZ hW2 hq_ge).2
      have hrZ : |a - b| ≤ z + p + 2 * δ := by
        have : 0 ≤ (1 - p - |a - b|) * s := mul_nonneg (by linarith only [hr_le_R0]) hs0
        linarith only [hZ, this]
      have hd_lo : ((l0 : ℝ) - (h1 : ℝ)) / 1024 ≤ d := by dsimp only [d]; linarith only [hl0, hh1]
      set K : ℤ := max 0 (l0 - h1 - 2 * q_int - 2 * gap)
      set Gi : ℤ := max 0 (gap * gap - K * K)
      have hK_eq : (K : ℝ) / 2048 = max 0 (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - J - 2 * h') := by
        simp only [K, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        rw [max_div_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2048), zero_div]
        dsimp only [J, h']; congr 1; ring
      have hGi_eq : (Gi : ℝ) / (1024 : ℝ) ^ 2 =
          4 * max 0 (h' ^ 2 - (max 0 (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - J - 2 * h')) ^ 2) := by
        rw [← hK_eq]
        simp only [Gi, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_mul]
        rw [max_div_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (1024 : ℝ) ^ 2), zero_div,
            mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_zero]
        dsimp only [h']; congr 1; ring
      have htest :
          let κ0 := max 0 (((l0 : ℝ) - (h1 : ℝ)) / 1024 / 2 - J - 2 * h')
          let G := max 0 (h' ^ 2 - κ0 ^ 2)
          (2 * ((J + 2 * h') ^ 2 - 1) + 4 * G) * (3 * J + 8 * h' + 8 * κ0) + 4 * G * J < 0 := by
        dsimp only
        rw [← hGi_eq, ← hK_eq]
        have hcast : (2 * (((q_int : ℝ) + (gap : ℝ)) ^ 2 - (1024 : ℝ) ^ 2) + (Gi : ℝ)) *
            (3 * (q_int : ℝ) + 4 * (gap : ℝ) + 4 * (K : ℝ)) + (Gi : ℝ) * (q_int : ℝ) < 0 := by
          have h' : (((2 * ((q_int + gap) * (q_int + gap) - cD2) + Gi) *
              (3 * q_int + 4 * gap + 4 * K) + Gi * q_int : ℤ) : ℝ) < 0 := by exact_mod_cast hpoly
          simp only [cD2] at h'; push_cast at h'; nlinarith only [h']
        have hid : ((2 * ((J + 2 * h') ^ 2 - 1) + (Gi : ℝ) / (1024 : ℝ) ^ 2) *
              (3 * J + 8 * h' + 8 * ((K : ℝ) / 2048)) + (Gi : ℝ) / (1024 : ℝ) ^ 2 * J) * (1024 : ℝ) ^ 3 =
            (2 * (((q_int : ℝ) + (gap : ℝ)) ^ 2 - (1024 : ℝ) ^ 2) + (Gi : ℝ)) *
              (3 * (q_int : ℝ) + 4 * (gap : ℝ) + 4 * (K : ℝ)) + (Gi : ℝ) * (q_int : ℝ) := by
          dsimp only [J, h']; ring
        have hpos3 : (0 : ℝ) < (1024 : ℝ) ^ 3 := by positivity
        nlinarith only [hcast, hid, hpos3]
      have hJ_lt_q := shared_axis_test3_coupled_kappa0 hh'_pos hδ0 hδh' hp0 hph' hz0 hw0 hq_nn hzw
        hrZ hd_lo hE0 hE_imb hsharp hJ0 hJ_lt htest
      dsimp only [J] at hJ_lt_q; linarith only [hJ_lt_q]

set_option maxHeartbeats 800000 in
private lemma checkShiftZ_sound (l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 : ℤ) (a b c : Fin 8)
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
    (hchk : checkShiftZ l0 l1 l2 l3 h0 h1 h2 h3 qf Y0 Y1 Y2 Y3 a b c = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 2890 / 100 := by
  unfold checkShiftZ at hchk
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