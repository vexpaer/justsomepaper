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
  set ca : ℤ := 8 * (cM + cN) * cDY * cDY
  set b0 : ℤ := -16 * cN * cDY * cD * Y0
  set b1 : ℤ := -16 * cN * cDY * cD * Y1
  set b2 : ℤ := -16 * cN * cDY * cD * Y2
  set b3 : ℤ := -16 * cN * cDY * cD * Y3
  have hca_nn : 0 ≤ ca := by unfold ca cM cN cDY; decide
  have hpair_le := pairMaxQuadZ_sound ca b0 b1 l0 h0 l1 h1 (1024 * m0) (1024 * m1)
    hca_nn hl0 hh0 hl1 hh1 (by unfold cD; norm_num; linarith only [hc2])
  have hv2_le : (ca : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2) ≤
      (max (evalQuadZ ca b2 l2) (evalQuadZ ca b2 h2) : ℝ) := by
    have h1 := ShiftedSpinFlip.convex_quad_interval_bound (ca : ℝ) (b2 : ℝ) (l2 : ℝ) (h2 : ℝ)
      (1024 * m2) (by exact_mod_cast hca_nn) hl2 hh2
    have h2 : (max (evalQuadZ ca b2 l2) (evalQuadZ ca b2 h2) : ℝ) =
        max ((ca : ℝ) * (l2 : ℝ) ^ 2 + (b2 : ℝ) * (l2 : ℝ))
            ((ca : ℝ) * (h2 : ℝ) ^ 2 + (b2 : ℝ) * (h2 : ℝ)) := by
      simp only [evalQuadZ]; push_cast; congr 1 <;> ring
    rw [h2]; exact h1
  have hv3_le : (ca : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3) ≤
      (max (evalQuadZ ca b3 l3) (evalQuadZ ca b3 h3) : ℝ) := by
    have h1 := ShiftedSpinFlip.convex_quad_interval_bound (ca : ℝ) (b3 : ℝ) (l3 : ℝ) (h3 : ℝ)
      (1024 * m3) (by exact_mod_cast hca_nn) hl3 hh3
    have h2 : (max (evalQuadZ ca b3 l3) (evalQuadZ ca b3 h3) : ℝ) =
        max ((ca : ℝ) * (l3 : ℝ) ^ 2 + (b3 : ℝ) * (l3 : ℝ))
            ((ca : ℝ) * (h3 : ℝ) ^ 2 + (b3 : ℝ) * (h3 : ℝ)) := by
      simp only [evalQuadZ]; push_cast; congr 1 <;> ring
    rw [h2]; exact h1
  have hcub_le :
      ((ca : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
      ((ca : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
      ((ca : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
      ((ca : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3)) ≤
      ((pairMaxQuadZ ca b0 b1 l0 h0 l1 h1 +
        max (evalQuadZ ca b2 l2) (evalQuadZ ca b2 h2) +
        max (evalQuadZ ca b3 l3) (evalQuadZ ca b3 h3) : ℤ) : ℝ) := by
    push_cast; linarith only [hpair_le, hv2_le, hv3_le]
  have hineqR : (cTD : ℝ) * ((cHM : ℝ) * (((pairMaxQuadZ ca b0 b1 l0 h0 l1 h1 +
        max (evalQuadZ ca b2 l2) (evalQuadZ ca b2 h2) +
        max (evalQuadZ ca b3 l3) (evalQuadZ ca b3 h3) : ℤ) : ℝ) +
      8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
      (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
      8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) ≤
      (cTN : ℝ) * 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 := by
    have h' : ((cTD * (cHM * (pairMaxQuadZ ca b0 b1 l0 h0 l1 h1 +
          max (evalQuadZ ca b2 l2) (evalQuadZ ca b2 h2) +
          max (evalQuadZ ca b3 l3) (evalQuadZ ca b3 h3) +
        (8 * cN * cD2 * (Y0 * Y0 + Y1 * Y1 + Y2 * Y2 + Y3 * Y3) -
        cN * cD2 * gSumY Y0 Y1 Y2 Y3 a b c)) -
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
      (cTD : ℝ) * ((cHM : ℝ) * ((((ca : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
          ((ca : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
          ((ca : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
          ((ca : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
        8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
        (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) -
        8 * (cM : ℝ) * (cHN : ℝ) * (cDY : ℝ) ^ 2 * (qf : ℝ) ^ 2) := by
    have hRHS_id :
        (cHM : ℝ) * ((((ca : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
            ((ca : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
            ((ca : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
            ((ca : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))) +
          8 * (cN : ℝ) * (cD2 : ℝ) * ((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) -
          (cN : ℝ) * (cD2 : ℝ) * (gSumY Y0 Y1 Y2 Y3 a b c : ℝ)) =
        8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 *
          ((1 + betaVal) * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) -
           2 * betaVal * (m0 * y 0 + m1 * y 1 + m2 * y 2 + m3 * y 3) +
           betaVal * (((Y0 : ℝ) ^ 2 + (Y1 : ℝ) ^ 2 + (Y2 : ℝ) ^ 2 + (Y3 : ℝ) ^ 2) / (128 : ℝ) ^ 2 -
             G4_triple y a b c)) := by
      rw [← hG_eq, hbet]
      simp only [ca, b0, b1, b2, b3, cM, cN, cHM, cD, cD2, cDY, y, Fin.val_zero, Fin.val_one, Fin.val_two]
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
    have hcTD_nn : (0 : ℝ) ≤ (cTD : ℝ) := by simp only [cTD]; norm_num
    have hcHM_nn : (0 : ℝ) ≤ (cHM : ℝ) := by simp only [cHM]; norm_num
    have hmul : (cTD : ℝ) * ((cHM : ℝ) *
        ((((ca : ℝ) * (1024 * m0) ^ 2 + (b0 : ℝ) * (1024 * m0)) +
          ((ca : ℝ) * (1024 * m1) ^ 2 + (b1 : ℝ) * (1024 * m1)) +
          ((ca : ℝ) * (1024 * m2) ^ 2 + (b2 : ℝ) * (1024 * m2)) +
          ((ca : ℝ) * (1024 * m3) ^ 2 + (b3 : ℝ) * (1024 * m3))))) ≤
        (cTD : ℝ) * ((cHM : ℝ) *
          ((pairMaxQuadZ ca b0 b1 l0 h0 l1 h1 +
            max (evalQuadZ ca b2 l2) (evalQuadZ ca b2 h2) +
            max (evalQuadZ ca b3 l3) (evalQuadZ ca b3 h3) : ℤ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcub_le hcHM_nn) hcTD_nn
    linarith only [hsh_sc, hmul, hineqR]
  have hpos_all : (0 : ℝ) < (cTD : ℝ) * (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2) := by
    simp only [cTD, cM, cHM, cD2, cDY]; norm_num
  have hrhs_eq : (cTN : ℝ) * 8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2 =
      ((cTD : ℝ) * (8 * (cM : ℝ) * (cHM : ℝ) * (cD2 : ℝ) * (cDY : ℝ) ^ 2)) * (2890 / 100) := by
    simp only [cTN, cTD]; norm_num; ring
  rw [hrhs_eq] at hcomb
  exact le_of_mul_le_mul_left hcomb hpos_all

/-- **Soundness of the 1,387-node pure-integer dyadic certificate tree (`checkTree`)**:
If `checkTree l0 l1 l2 l3 h0 h1 h2 h3 t = true`, then every ordered feasible point
`(m0, m1, m2, m3, q, A3)` in the box `[l0, h0] × [l1, h1] × [l2, h2] × [l3, h3] / 1024`
satisfying the orthogonal-sector Theorem 1 constraints and shifted spin-flip quadratic envelope
satisfies `(m0² + m1² + m2² + m3²) - β A₃ - γ q² ≤ 2890 / 100`. -/
set_option maxHeartbeats 1600000 in
theorem checkTree_sound (t : CertTree) (l0 l1 l2 l3 h0 h1 h2 h3 : ℤ)
    (m0 m1 m2 m3 q A3 z w δ p a b E s : ℝ)
    (hm0 : m1 ≤ m0) (hm1 : m2 ≤ m1) (hm2 : m3 ≤ m2) (hm3 : 0 ≤ m3)
    (hq_nn : 0 ≤ q) (hA3_nn : 0 ≤ A3)
    (hc1 : m0 ≤ 5) (hc2 : m0 + m1 ≤ 8) (hc3 : m0 + m1 + m2 ≤ 9) (hc4 : m0 + m1 + m2 + m3 ≤ 12)
    (hc_par : m0 + m1 + m2 + m3 ≤ 9 + q) (hA1_36 : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 36)
    (hbp : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2 ≤ 856 / 25 + (32 / 25) * q + (18 / 25) * q ^ 2)
    (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hzw : z ^ 2 + w ^ 2 ≤ q ^ 2)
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
    (hchk : checkTree l0 l1 l2 l3 h0 h1 h2 h3 t = true) :
    (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) - betaVal * A3 - gammaVal * q ^ 2 ≤ 2890 / 100 := by
  induction t generalizing l0 l1 l2 l3 h0 h1 h2 h3 with
  | empty =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := max l3 0
    set l2' : ℤ := max l2 l3'
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h1a : ℤ := min h1 h0
    set h2a : ℤ := min h2 h1a
    set h3a : ℤ := min h3 h2a
    set h0a : ℤ := min h0 (5 * cD)
    set h0b : ℤ := min h0a (8 * cD - l1')
    set h1b : ℤ := min h1a (8 * cD - l0')
    set h0c : ℤ := min h0b (9 * cD - l1' - l2')
    set h1c : ℤ := min h1b (9 * cD - l0' - l2')
    set h2c : ℤ := min h2a (9 * cD - l0' - l1')
    set h0' : ℤ := min h0c (12 * cD - l1' - l2' - l3')
    set h1' : ℤ := min h1c (12 * cD - l0' - l2' - l3')
    set h2' : ℤ := min h2c (12 * cD - l0' - l1' - l3')
    set h3' : ℤ := min h3a (12 * cD - l0' - l1' - l2')
    have hl3' : (l3' : ℝ) ≤ 1024 * m3 := by simp only [l3', Int.cast_max, Int.cast_zero]; exact max_le hl3 (by linarith only [hm3])
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3', hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hl3_nn : (0 : ℝ) ≤ (l3' : ℝ) := by simp only [l3', Int.cast_max, Int.cast_zero]; exact le_max_right _ _
    have hl2_nn : (0 : ℝ) ≤ (l2' : ℝ) := le_trans hl3_nn (by simp only [l2', Int.cast_max]; exact le_max_right _ _)
    have hl1_nn : (0 : ℝ) ≤ (l1' : ℝ) := le_trans hl2_nn (by simp only [l1', Int.cast_max]; exact le_max_right _ _)
    have hl0_nn : (0 : ℝ) ≤ (l0' : ℝ) := le_trans hl1_nn (by simp only [l0', Int.cast_max]; exact le_max_right _ _)
    have hh1a : 1024 * m1 ≤ (h1a : ℝ) := by simp only [h1a, Int.cast_min]; exact le_min hh1 (by linarith only [hh0, hm0])
    have hh2a : 1024 * m2 ≤ (h2a : ℝ) := by simp only [h2a, Int.cast_min]; exact le_min hh2 (by linarith only [hh1a, hm1])
    have hh3a : 1024 * m3 ≤ (h3a : ℝ) := by simp only [h3a, Int.cast_min]; exact le_min hh3 (by linarith only [hh2a, hm2])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', h0c, h0b, h0a, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min (le_min hh0 (by linarith only [hc1])) (by linarith only [hc2, hl1']))
        (by linarith only [hc3, hl1', hl2'])) (by linarith only [hc4, hl1', hl2', hl3'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', h1c, h1b, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min hh1a (by linarith only [hc2, hl0']))
        (by linarith only [hc3, hl0', hl2'])) (by linarith only [hc4, hl0', hl2', hl3'])
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', h2c, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min hh2a (by linarith only [hc3, hl0', hl1']))
        (by linarith only [hc4, hl0', hl1', hl3'])
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh3a (by linarith only [hc4, hl0', hl1', hl2'])
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    exfalso
    rcases hchk with (((h | h) | h) | h) | h
    · have : (h0' : ℝ) < (l0' : ℝ) := by exact_mod_cast h
      linarith only [hl0', hh0', this]
    · have : (h1' : ℝ) < (l1' : ℝ) := by exact_mod_cast h
      linarith only [hl1', hh1', this]
    · have : (h2' : ℝ) < (l2' : ℝ) := by exact_mod_cast h
      linarith only [hl2', hh2', this]
    · have : (h3' : ℝ) < (l3' : ℝ) := by exact_mod_cast h
      linarith only [hl3', hh3', this]
    · have h' : (36 * (1024 : ℝ) ^ 2) < (l0' : ℝ) ^ 2 + (l1' : ℝ) ^ 2 + (l2' : ℝ) ^ 2 + (l3' : ℝ) ^ 2 := by
        have h'' : ((36 * cD2 : ℤ) : ℝ) < ((l0' * l0' + l1' * l1' + l2' * l2' + l3' * l3' : ℤ) : ℝ) := by
          exact_mod_cast h
        simp only [cD2] at h''; push_cast at h''; nlinarith only [h'']
      nlinarith only [h', hA1_36, hl0_nn, hl1_nn, hl2_nn, hl3_nn, hl0', hl1', hl2', hl3']
  | direct qw =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := max l3 0
    set l2' : ℤ := max l2 l3'
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h1a : ℤ := min h1 h0
    set h2a : ℤ := min h2 h1a
    set h3a : ℤ := min h3 h2a
    set h0a : ℤ := min h0 (5 * cD)
    set h0b : ℤ := min h0a (8 * cD - l1')
    set h1b : ℤ := min h1a (8 * cD - l0')
    set h0c : ℤ := min h0b (9 * cD - l1' - l2')
    set h1c : ℤ := min h1b (9 * cD - l0' - l2')
    set h2c : ℤ := min h2a (9 * cD - l0' - l1')
    set h0' : ℤ := min h0c (12 * cD - l1' - l2' - l3')
    set h1' : ℤ := min h1c (12 * cD - l0' - l2' - l3')
    set h2' : ℤ := min h2c (12 * cD - l0' - l1' - l3')
    set h3' : ℤ := min h3a (12 * cD - l0' - l1' - l2')
    have hl3' : (l3' : ℝ) ≤ 1024 * m3 := by simp only [l3', Int.cast_max, Int.cast_zero]; exact max_le hl3 (by linarith only [hm3])
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3', hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hh1a : 1024 * m1 ≤ (h1a : ℝ) := by simp only [h1a, Int.cast_min]; exact le_min hh1 (by linarith only [hh0, hm0])
    have hh2a : 1024 * m2 ≤ (h2a : ℝ) := by simp only [h2a, Int.cast_min]; exact le_min hh2 (by linarith only [hh1a, hm1])
    have hh3a : 1024 * m3 ≤ (h3a : ℝ) := by simp only [h3a, Int.cast_min]; exact le_min hh3 (by linarith only [hh2a, hm2])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', h0c, h0b, h0a, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min (le_min hh0 (by linarith only [hc1])) (by linarith only [hc2, hl1']))
        (by linarith only [hc3, hl1', hl2'])) (by linarith only [hc4, hl1', hl2', hl3'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', h1c, h1b, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min hh1a (by linarith only [hc2, hl0']))
        (by linarith only [hc3, hl0', hl2'])) (by linarith only [hc4, hl0', hl2', hl3'])
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', h2c, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min hh2a (by linarith only [hc3, hl0', hl1']))
        (by linarith only [hc4, hl0', hl1', hl3'])
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh3a (by linarith only [hc4, hl0', hl1', hl2'])
    have hnot_emp : ¬ (h0' < l0' ∨ h1' < l1' ∨ h2' < l2' ∨ h3' < l3') := by
      rintro (h | h | h | h)
      · have : (h0' : ℝ) < (l0' : ℝ) := by exact_mod_cast h; linarith only [hl0', hh0', this]
      · have : (h1' : ℝ) < (l1' : ℝ) := by exact_mod_cast h; linarith only [hl1', hh1', this]
      · have : (h2' : ℝ) < (l2' : ℝ) := by exact_mod_cast h; linarith only [hl2', hh2', this]
      · have : (h3' : ℝ) < (l3' : ℝ) := by exact_mod_cast h; linarith only [hl3', hh3', this]
    rw [if_neg hnot_emp] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hqchk, hdir⟩
    have ⟨hqf_nn, hqf_le⟩ := checkQWit_sound l0' l1' l2' l3' h0' h1' h2' h3' qw
      m0 m1 m2 m3 q z w δ p a b E s hm0 (by linarith only [hm2, hm3]) hm3 hc2
      hq_nn hz0 hw0 hzw hδ0 hδh hp0 hph ha0 hb0 habp hE0 hE_imb hs0 hs1 hZ hW1 hW2 hpur
      hc_par hbp hl0' hl1' hl2' hl3' hh0' hh1' hh2' hh3' hqchk
    have hp01 := pairMaxQuadZ_sound 1 0 0 l0' h0' l1' h1' (1024 * m0) (1024 * m1)
      (by decide) hl0' hh0' hl1' hh1' (by unfold cD; norm_num; linarith only [hc2])
    set a_hi : ℤ := min (36 * cD2) (pairMaxSqZ l0' h0' l1' h1' + h2' * h2' + h3' * h3')
    have hA1_hi : (1024 : ℝ) ^ 2 * (m0 ^ 2 + m1 ^ 2 + m2 ^ 2 + m3 ^ 2) ≤ (a_hi : ℝ) := by
      simp only [a_hi, cD2, Int.cast_min, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      refine le_min (by nlinarith only [hA1_36]) ?_
      change _ ≤ (pairMaxQuadZ 1 0 0 l0' h0' l1' h1' : ℝ) + (h2' : ℝ) * (h2' : ℝ) + (h3' : ℝ) * (h3' : ℝ)
      simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hp01
      have h2nn : 0 ≤ 1024 * m2 := by linarith only [hm2, hm3]
      have h3nn : 0 ≤ 1024 * m3 := by linarith only [hm3]
      nlinarith only [hp01, h2nn, h3nn, hh2', hh3']
    have hdirR : (100 : ℝ) * (648000 * (a_hi : ℝ) - 3672157 * (qWitVal qw : ℝ) ^ 2) ≤
        2890 * 648000 * 1048576 := by
      have h' : ((cTD * (cHM * a_hi - cHN * qWitVal qw * qWitVal qw) : ℤ) : ℝ) ≤
          ((cTN * cHM * cD2 : ℤ) : ℝ) := by exact_mod_cast hdir
      simp only [cTD, cHM, cHN, cTN, cD2] at h'; push_cast at h'; nlinarith only [h']
    have hqsq : (qWitVal qw : ℝ) ^ 2 ≤ (1024 * q) ^ 2 := by nlinarith only [hqf_nn, hqf_le, hq_nn]
    have hbet_nn : 0 ≤ betaVal * A3 := mul_nonneg (by unfold betaVal; norm_num) hA3_nn
    have hgam : gammaVal = 3672157 / 648000 := rfl
    rw [hgam]; nlinarith only [hdirR, hA1_hi, hqsq, hbet_nn]
  | shift qw Y0 Y1 Y2 Y3 a b c =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := max l3 0
    set l2' : ℤ := max l2 l3'
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h1a : ℤ := min h1 h0
    set h2a : ℤ := min h2 h1a
    set h3a : ℤ := min h3 h2a
    set h0a : ℤ := min h0 (5 * cD)
    set h0b : ℤ := min h0a (8 * cD - l1')
    set h1b : ℤ := min h1a (8 * cD - l0')
    set h0c : ℤ := min h0b (9 * cD - l1' - l2')
    set h1c : ℤ := min h1b (9 * cD - l0' - l2')
    set h2c : ℤ := min h2a (9 * cD - l0' - l1')
    set h0' : ℤ := min h0c (12 * cD - l1' - l2' - l3')
    set h1' : ℤ := min h1c (12 * cD - l0' - l2' - l3')
    set h2' : ℤ := min h2c (12 * cD - l0' - l1' - l3')
    set h3' : ℤ := min h3a (12 * cD - l0' - l1' - l2')
    have hl3' : (l3' : ℝ) ≤ 1024 * m3 := by simp only [l3', Int.cast_max, Int.cast_zero]; exact max_le hl3 (by linarith only [hm3])
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3', hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hh1a : 1024 * m1 ≤ (h1a : ℝ) := by simp only [h1a, Int.cast_min]; exact le_min hh1 (by linarith only [hh0, hm0])
    have hh2a : 1024 * m2 ≤ (h2a : ℝ) := by simp only [h2a, Int.cast_min]; exact le_min hh2 (by linarith only [hh1a, hm1])
    have hh3a : 1024 * m3 ≤ (h3a : ℝ) := by simp only [h3a, Int.cast_min]; exact le_min hh3 (by linarith only [hh2a, hm2])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', h0c, h0b, h0a, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min (le_min hh0 (by linarith only [hc1])) (by linarith only [hc2, hl1']))
        (by linarith only [hc3, hl1', hl2'])) (by linarith only [hc4, hl1', hl2', hl3'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', h1c, h1b, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min hh1a (by linarith only [hc2, hl0']))
        (by linarith only [hc3, hl0', hl2'])) (by linarith only [hc4, hl0', hl2', hl3'])
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', h2c, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min hh2a (by linarith only [hc3, hl0', hl1']))
        (by linarith only [hc4, hl0', hl1', hl3'])
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh3a (by linarith only [hc4, hl0', hl1', hl2'])
    have hnot_emp : ¬ (h0' < l0' ∨ h1' < l1' ∨ h2' < l2' ∨ h3' < l3') := by
      rintro (h | h | h | h)
      · have : (h0' : ℝ) < (l0' : ℝ) := by exact_mod_cast h; linarith only [hl0', hh0', this]
      · have : (h1' : ℝ) < (l1' : ℝ) := by exact_mod_cast h; linarith only [hl1', hh1', this]
      · have : (h2' : ℝ) < (l2' : ℝ) := by exact_mod_cast h; linarith only [hl2', hh2', this]
      · have : (h3' : ℝ) < (l3' : ℝ) := by exact_mod_cast h; linarith only [hl3', hh3', this]
    rw [if_neg hnot_emp] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hqchk, hshchk⟩
    have ⟨hqf_nn, hqf_le⟩ := checkQWit_sound l0' l1' l2' l3' h0' h1' h2' h3' qw
      m0 m1 m2 m3 q z w δ p a b E s hm0 (by linarith only [hm2, hm3]) hm3 hc2
      hq_nn hz0 hw0 hzw hδ0 hδh hp0 hph ha0 hb0 habp hE0 hE_imb hs0 hs1 hZ hW1 hW2 hpur
      hc_par hbp hl0' hl1' hl2' hl3' hh0' hh1' hh2' hh3' hqchk
    exact checkShiftZ_sound l0' l1' l2' l3' h0' h1' h2' h3' (qWitVal qw) Y0 Y1 Y2 Y3 a b c
      m0 m1 m2 m3 q A3 hl0' hl1' hl2' hl3' hh0' hh1' hh2' hh3' hc2 hqf_nn hqf_le hshift hshchk
  | split ax mid L R ihL ihR =>
    unfold checkTree at hchk; dsimp only at hchk
    set l3' : ℤ := max l3 0
    set l2' : ℤ := max l2 l3'
    set l1' : ℤ := max l1 l2'
    set l0' : ℤ := max l0 l1'
    set h1a : ℤ := min h1 h0
    set h2a : ℤ := min h2 h1a
    set h3a : ℤ := min h3 h2a
    set h0a : ℤ := min h0 (5 * cD)
    set h0b : ℤ := min h0a (8 * cD - l1')
    set h1b : ℤ := min h1a (8 * cD - l0')
    set h0c : ℤ := min h0b (9 * cD - l1' - l2')
    set h1c : ℤ := min h1b (9 * cD - l0' - l2')
    set h2c : ℤ := min h2a (9 * cD - l0' - l1')
    set h0' : ℤ := min h0c (12 * cD - l1' - l2' - l3')
    set h1' : ℤ := min h1c (12 * cD - l0' - l2' - l3')
    set h2' : ℤ := min h2c (12 * cD - l0' - l1' - l3')
    set h3' : ℤ := min h3a (12 * cD - l0' - l1' - l2')
    have hl3' : (l3' : ℝ) ≤ 1024 * m3 := by simp only [l3', Int.cast_max, Int.cast_zero]; exact max_le hl3 (by linarith only [hm3])
    have hl2' : (l2' : ℝ) ≤ 1024 * m2 := by simp only [l2', Int.cast_max]; exact max_le hl2 (by linarith only [hl3', hm2])
    have hl1' : (l1' : ℝ) ≤ 1024 * m1 := by simp only [l1', Int.cast_max]; exact max_le hl1 (by linarith only [hl2', hm1])
    have hl0' : (l0' : ℝ) ≤ 1024 * m0 := by simp only [l0', Int.cast_max]; exact max_le hl0 (by linarith only [hl1', hm0])
    have hh1a : 1024 * m1 ≤ (h1a : ℝ) := by simp only [h1a, Int.cast_min]; exact le_min hh1 (by linarith only [hh0, hm0])
    have hh2a : 1024 * m2 ≤ (h2a : ℝ) := by simp only [h2a, Int.cast_min]; exact le_min hh2 (by linarith only [hh1a, hm1])
    have hh3a : 1024 * m3 ≤ (h3a : ℝ) := by simp only [h3a, Int.cast_min]; exact le_min hh3 (by linarith only [hh2a, hm2])
    have hh0' : 1024 * m0 ≤ (h0' : ℝ) := by
      simp only [h0', h0c, h0b, h0a, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min (le_min hh0 (by linarith only [hc1])) (by linarith only [hc2, hl1']))
        (by linarith only [hc3, hl1', hl2'])) (by linarith only [hc4, hl1', hl2', hl3'])
    have hh1' : 1024 * m1 ≤ (h1' : ℝ) := by
      simp only [h1', h1c, h1b, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min (le_min hh1a (by linarith only [hc2, hl0']))
        (by linarith only [hc3, hl0', hl2'])) (by linarith only [hc4, hl0', hl2', hl3'])
    have hh2' : 1024 * m2 ≤ (h2' : ℝ) := by
      simp only [h2', h2c, cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min (le_min hh2a (by linarith only [hc3, hl0', hl1']))
        (by linarith only [hc4, hl0', hl1', hl3'])
    have hh3' : 1024 * m3 ≤ (h3' : ℝ) := by
      simp only [h3', cD, Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      exact le_min hh3a (by linarith only [hc4, hl0', hl1', hl2'])
    have hnot_emp : ¬ (h0' < l0' ∨ h1' < l1' ∨ h2' < l2' ∨ h3' < l3') := by
      rintro (h | h | h | h)
      · have : (h0' : ℝ) < (l0' : ℝ) := by exact_mod_cast h; linarith only [hl0', hh0', this]
      · have : (h1' : ℝ) < (l1' : ℝ) := by exact_mod_cast h; linarith only [hl1', hh1', this]
      · have : (h2' : ℝ) < (l2' : ℝ) := by exact_mod_cast h; linarith only [hl2', hh2', this]
      · have : (h3' : ℝ) < (l3' : ℝ) := by exact_mod_cast h; linarith only [hl3', hh3', this]
    rw [if_neg hnot_emp] at hchk
    fin_cases ax
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m0) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' mid h1' h2' h3' hl0' hl1' hl2' hl3' hle hh1' hh2' hh3' hchk.1
      · exact ihR mid l1' l2' l3' h0' h1' h2' h3' hge hl1' hl2' hl3' hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m1) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' mid h2' h3' hl0' hl1' hl2' hl3' hh0' hle hh2' hh3' hchk.1
      · exact ihR l0' mid l2' l3' h0' h1' h2' h3' hl0' hge hl2' hl3' hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m2) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' mid h3' hl0' hl1' hl2' hl3' hh0' hh1' hle hh3' hchk.1
      · exact ihR l0' l1' mid l3' h0' h1' h2' h3' hl0' hl1' hge hl3' hh0' hh1' hh2' hh3' hchk.2
    · simp only [Bool.and_eq_true] at hchk
      rcases le_total (1024 * m3) (mid : ℝ) with hle | hge
      · exact ihL l0' l1' l2' l3' h0' h1' h2' mid hl0' hl1' hl2' hl3' hh0' hh1' hh2' hle hchk.1
      · exact ihR l0' l1' l2' mid h0' h1' h2' h3' hl0' hl1' hl2' hge hh0' hh1' hh2' hh3' hchk.2

/-! ## Section 2: Theorem 2 (Certified Signed Profile Bound `≤ 28.90`) -/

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
/-- **Theorem 2 (Paper Section 5 Certified Profile Bound `≤ 28.90`)**:
For every four-qubit rank-five locally `Z`-aligned Hermitian orthogonal projector `P : M4`
(unconditionally, with zero extra hypotheses), with `β = 434515/388476` and `γ = 3672157/648000`:
`A₁(P) - β A₃(P) - γ A₄(P) ≤ 2890 / 100` (strictly sharpening `3138 / 100`). -/
theorem thm2_orthogonal_sectors_rank5_profile (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0) :
    A_sec 1 P - betaVal * A_sec 3 P - gammaVal * A_sec 4 P ≤ 2890 / 100 := by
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
  have hc4 : m 0 + m 1 + m 2 + m 3 ≤ 12 := by
    nlinarith [hA1_36, sq_nonneg (m 0 - m 1), sq_nonneg (m 0 - m 2), sq_nonneg (m 0 - m 3),
      sq_nonneg (m 1 - m 2), sq_nonneg (m 1 - m 3), sq_nonneg (m 2 - m 3)]
  have hbp : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2 ≤
      856 / 25 + (32 / 25) * Real.sqrt (A_sec 4 P) + (18 / 25) * Real.sqrt (A_sec 4 P) ^ 2 := by
    rw [← hA1_eq, Real.sq_sqrt hA4_nn]
    exact CornerCompression.m4_sharper_universal_A4_bound P hPH hP2 hPtr halign
  have hT1 := thm1_orthogonal_sectors_permuted P hPH hP2 hPtr halign π ε
    (by rw [hm_eps 0, hm_eps 1]; exact hm0)
    (by rw [hm_eps 2]; linarith only [hm2, hm3])
    (by rw [hm_eps 3]; exact hm3)
  dsimp only at hT1
  rw [hm_eps 0, hm_eps 1, hm_eps 2, hm_eps 3] at hT1
  obtain ⟨z, w, δ, p, a, b, E, s, hz0, hw0, hzw_A4, hδ0, hδh, hp0, hph, ha0, hb0, habp,
    hE0, hE_imb, hs0, hs1, hZ, hW1, hW2, hpur⟩ := hT1
  have hzw : z ^ 2 + w ^ 2 ≤ Real.sqrt (A_sec 4 P) ^ 2 := by
    rw [Real.sq_sqrt hA4_nn]; exact hzw_A4
  have hshift : ∀ (y_ord : Fin 4 → ℝ) (a b c : Fin 8), a ≠ b → a ≠ c → b ≠ c →
      (∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
        signedSum4 y_ord a ≤ signedSum4 y_ord v ∧
        signedSum4 y_ord b ≤ signedSum4 y_ord v ∧
        signedSum4 y_ord c ≤ signedSum4 y_ord v) →
      (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) - betaVal * A_sec 3 P ≤
        (1 + betaVal) * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + m 3 ^ 2) -
        2 * betaVal * (m 0 * y_ord 0 + m 1 * y_ord 1 + m 2 * y_ord 2 + m 3 * y_ord 3) +