import AntisymExactCost.RatBasic
import AntisymExactCost.FiveAndAllDimensions

/-!
# Minimum LOCC Cost Locus for Antisymmetric Support States (v1.4.0)

This module formalizes the core algebraic, combinatorial, and quantitative stability
backbone of *The minimum LOCC cost locus for antisymmetric support states*
(`papers/antisymmetric-ququart-exact-cost/minimum-cost-locus/minimum-cost-slater-locus.tex`,
v1.4.0):

1. **Dimension-dependent stability constants `C_d` (Theorem 1)**:
   `C_2 = 0`, `C_3 = 6`, `C_4 = 44`, `C_5 = 72`, `C_d = 8 d` for `d ≥ 6`.
2. **Dimension 3 compressed swap & stability (Lemma 1, `d = 3`)**:
   - Exact `81`-entry kernel-verified identity (`decide`, zero `native_decide`) showing the
     compressed particle swap on `∧² ℂ³ ⊗ ∧² ℂ³` equals `(I + Swap)/4`.
   - Exact min bound `min(x, 2 - x/2) ≤ 4/3` and `6 δ ≥ 1 - Tr(τ²) ≥ 1 - λ_max(τ)`.
3. **Dimension 4 quantitative Hodge stability (Lemma 1, `d = 4`)**:
   - Weighted Cauchy–Schwarz and pairwise deficit bound `2 ∑_{r<s}(m_r m_s - a_r a_s) ≥ (1 - m_max) z²`.
   - Dominant pair weight bound `e ≤ 3 η / (2 - η) ≤ 2 η` (for `η ≤ 1/4`),
     off-pair imaginary bound `4 m e + 2 e² ≤ 4 e`, and Hodge-isotropic simple-wedge overlap
     `≥ m - (η + 4 e)/(2 m) ≥ 1 - 11 η = 1 - 44 δ`.
4. **Dimension 5 Haar deficit elimination & stability (Lemma 1, `d = 5`)**:
   - Exact elimination of `s_0` from the Haar 4-plane inequalities (`α_0 = 1/5`, `α_1 = 2/5`,
     `α_2 = 1/3`) yielding `δ ≥ (5/4) p_0 + (1/12) p_2` and `6 (p_0 + p_2) ≤ 72 δ`.
5. **All dimensions `d ≥ 6` transport & stability (Lemma 1, `d ≥ 6`)**:
   - Piecewise fractional-linear minimum `R δ ≥ c_d (p_0 + p_2)` with
     `c_d = min((R + 5)/2, (R - R_2)/2, 3 R (5 - R_2) / (2 (R_2 + 15))) > 0`.
   - Symbolic all-`d ≥ 6` constant bound `6 R / c_d ≤ 8 d` (proved for ALL `d ≥ 6`).
   - Universal `d ≥ 5` skew-SVD overlap assembly `ov ≥ 1 - C_d δ`.
6. **Tilted test & `d = 4` Hodge witness scope example (Section 3 & Theorem 1)**:
   - Completing-the-square exponent bound `-ε + 2 t L √ε ≤ t² L²`.
   - Optimal tilt `t = D / (4 C)` yielding quantitative cost excess `2 t D - t² L² ≥ D² / (4 C)`.
   - Exact `d = 4` boundary decomposition at `p = 2/5` and witness distance `D(ρ_p) = (5 p - 2)/3`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingMinimumCostLocus {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

/-! ### 0. Compact OrderedField Helpers -/

section FieldHelpers

variable {K : Type} [OrderedField K]

theorem of_mul_div_cancel_left {a b : K} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, div_mul_cancel hb]

theorem of_div_eq_iff {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, mul_div_cancel hb]

theorem of_mul_left_cancel {c a b : K} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : (a * c) / c = (b * c) / c := by rw [mul_comm a c, mul_comm b c, h]
  rwa [mul_div_cancel hc, mul_div_cancel hc] at h1

theorem of_le_of_mul_le_mul_left {c a b : K} (hc : (0 : K) < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  have ha : inv c * (c * a) = a := by rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul']
  have hb : inv c * (c * b) = b := by rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul']
  rwa [ha, hb] at h1

theorem of_add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

theorem of_add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 := add_lt_add_left a hb
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem of_sub_le_sub_left {a b : K} (c : K) (h : a ≤ b) : c - b ≤ c - a := by
  have h1 := add_le_add_left c (neg_le_neg h)
  simpa [sub_eq_add_neg] using h1

theorem of_sub_le_sub_right {a b : K} (c : K) (h : a ≤ b) : a - c ≤ b - c := by
  have h1 := add_le_add_right (-c) h
  simpa [sub_eq_add_neg] using h1

theorem of_sub_le_sub {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c :=
  le_trans (of_sub_le_sub_right d h1) (of_sub_le_sub_left b h2)

theorem of_mul_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h

theorem of_mul_le_mul {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d)
    (hc : (0 : K) ≤ c) (hb : (0 : K) ≤ b) : a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem of_div_lt_div_iff {a b c d : K} (hb : (0 : K) < b) (hd : (0 : K) < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [div_lt_iff hb, div_mul_eq_mul_div, lt_div_iff hd]

end FieldHelpers

/-! ### 1. Stability Constants `C_d` -/

/-- Dimension-dependent stability constant `C_d` in Theorem 1 (v1.4.0):
`C_2 = 0, C_3 = 6, C_4 = 44, C_5 = 72, C_d = 8 d` for `d ≥ 6`. -/
def slaterConst (d : Nat) : Nat :=
  match d with
  | 2 => 0
  | 3 => 6
  | 4 => 44
  | 5 => 72
  | n => 8 * n

theorem slaterConst_two : slaterConst 2 = 0 := rfl
theorem slaterConst_three : slaterConst 3 = 6 := rfl
theorem slaterConst_four : slaterConst 4 = 44 := rfl
theorem slaterConst_five : slaterConst 5 = 72 := rfl

theorem slaterConst_ge_six {d : Nat} (hd : 6 ≤ d) : slaterConst d = 8 * d := by
  match d, hd with
  | n + 6, _ => rfl

theorem slaterConst_eq_zero_iff {d : Nat} (hd : 2 ≤ d) : slaterConst d = 0 ↔ d = 2 := by
  constructor
  · intro h
    match d, hd, h with
    | 2, _, _ => rfl
    | 3, _, h => simp [slaterConst] at h
    | 4, _, h => simp [slaterConst] at h
    | 5, _, h => simp [slaterConst] at h
    | n + 6, _, h => simp [slaterConst] at h
  · intro h
    subst h
    rfl

theorem slaterConst_pos {d : Nat} (hd : 3 ≤ d) : 0 < slaterConst d := by
  match d, hd with
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | n + 6, _ => simp [slaterConst]

/-! ### 2. Dimension 3: Exact Compressed Swap (81 Entries) & Stability -/

/-- Raw integer antisymmetric wedge basis on `ℂ³` indexed by `Fin 3`:
`0 ↦ (0,1)`, `1 ↦ (0,2)`, `2 ↦ (1,2)`. -/
def rawWedge3 (w : Fin 3) (a b : Fin 3) : Int :=
  match w.val with
  | 0 => if a.val = 0 && b.val = 1 then 1 else if a.val = 1 && b.val = 0 then -1 else 0
  | 1 => if a.val = 0 && b.val = 2 then 1 else if a.val = 2 && b.val = 0 then -1 else 0
  | _ => if a.val = 1 && b.val = 2 then 1 else if a.val = 2 && b.val = 1 then -1 else 0

/-- Raw integer numerator of the compressed particle swap on `∧² ℂ³ ⊗ ∧² ℂ³`. -/
def compressedSwap3Num (i j k l : Fin 3) : Int :=
  let s3 (f : Fin 3 → Int) : Int := f 0 + f 1 + f 2
  s3 fun a => s3 fun b => s3 fun c => s3 fun d =>
    rawWedge3 i a b * rawWedge3 j c d * rawWedge3 k c b * rawWedge3 l a d

/-- Expected `(I + Swap)` integer entry on `Fin 3 × Fin 3`. -/
def idPlusSwap3 (i j k l : Fin 3) : Int :=
  (if i = k && j = l then 1 else 0) + (if i = l && j = k then 1 else 0)

/-- **Dimension-three compressed swap (Lemma 1, `d = 3`)**:
All `3⁴ = 81` integer entries of the compressed original-particle swap on `∧² ℂ³ ⊗ ∧² ℂ³`
equal `(I + Swap)/4` (kernel-verified by `decide`, zero `native_decide`). -/
theorem compressed_swap_d3_all_81 :
    ∀ i j k l : Fin 3, compressedSwap3Num i j k l = idPlusSwap3 i j k l := by
  decide

section OrderedFieldCore

variable {K : Type} [OrderedField K]

/-- Algebraic min bound in `d = 3`: if `y ≤ x` and `y ≤ 2 - x / 2`, then `y ≤ 4 / 3`. -/
theorem d3_min_four_thirds {x y : K} (h1 : y ≤ x) (h2 : y ≤ ofNat K 2 - x / ofNat K 2) :
    y ≤ ofNat K 4 / ofNat K 3 := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have hmul : ofNat K 2 * y ≤ ofNat K 4 - x := by
    have h := mul_le_mul_of_nonneg_left h2 (le_of_lt h2pos)
    have hrhs : ofNat K 2 * (ofNat K 2 - x / ofNat K 2) = ofNat K 4 - x := by
      rw [mul_sub, of_mul_div_cancel_left h2ne, ← ofNat_mul]
    rwa [hrhs] at h
  have hsum : y + ofNat K 2 * y ≤ x + (ofNat K 4 - x) := add_le_add h1 hmul
  have hlhs : y + ofNat K 2 * y = ofNat K 3 * y := by
    have h3 : ofNat K 3 = (1 : K) + ofNat K 2 := by rw [← ofNat_one, ← ofNat_add]
    rw [h3, right_distrib, one_mul']
  have hrhs : x + (ofNat K 4 - x) = ofNat K 4 := by grind
  rw [hlhs, hrhs] at hsum
  rw [le_div_iff h3pos, mul_comm]
  exact hsum

/-- Pairwise overlap cap in `d = 3`: from `r + w ≤ q_i + q_j` and
`(q_i + q_j + 2 r + 2 w) / 4 ≤ 1`, we obtain `r + w ≤ 4 / 3`. -/
theorem d3_overlap_cap {qi qj r w : K}
    (hcs : r + w ≤ qi + qj)
    (hphase : (qi + qj + ofNat K 2 * r + ofNat K 2 * w) / ofNat K 4 ≤ (1 : K)) :
    r + w ≤ ofNat K 4 / ofNat K 3 := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h4 : qi + qj + ofNat K 2 * r + ofNat K 2 * w ≤ ofNat K 4 := by
    have h := (div_le_iff h4pos).mp hphase
    rwa [one_mul'] at h
  have h2 : r + w ≤ ofNat K 2 - (qi + qj) / ofNat K 2 := by
    have hle : ofNat K 2 * (r + w) ≤ ofNat K 4 - (qi + qj) := by
      have hsub := of_sub_le_sub_right (qi + qj) h4
      have hl : qi + qj + ofNat K 2 * r + ofNat K 2 * w - (qi + qj) = ofNat K 2 * (r + w) := by
        grind
      rwa [hl] at hsub
    have hdiv := (le_div_iff h2pos).mpr (by rwa [mul_comm] : (r + w) * ofNat K 2 ≤ ofNat K 4 - (qi + qj))
    have hsimp : (ofNat K 4 - (qi + qj)) / ofNat K 2 = ofNat K 2 - (qi + qj) / ofNat K 2 := by
      rw [sub_div]
      have h42 : ofNat K 4 / ofNat K 2 = ofNat K 2 := (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
      rw [h42]
    rwa [hsimp] at hdiv
  exact d3_min_four_thirds hcs h2

/-- **Lemma 1 (`d = 3` stability)**:
If `4 F / N ≤ 2 tr2 + (4 / 3) (1 - tr2)` with `δ = 1 / 2 - F / N`, and `tr2 ≤ lamMax`,
then `lamMax ≥ 1 - 6 δ = 1 - C_3 δ`. -/
theorem d3_stability_bound {F N tr2 lamMax : K}
    (hpur : ofNat K 4 * F / N ≤ ofNat K 2 * tr2 + (ofNat K 4 / ofNat K 3) * ((1 : K) - tr2))
    (hmax : tr2 ≤ lamMax) :
    (1 : K) - ofNat K (slaterConst 3) * ((1 : K) / ofNat K 2 - F / N) ≤ lamMax := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  show (1 : K) - ofNat K 6 * ((1 : K) / ofNat K 2 - F / N) ≤ lamMax
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h6eq : ofNat K 6 = ofNat K 4 + ofNat K 2 := by rw [← ofNat_add]
  have hrhs : ofNat K 2 * tr2 + (ofNat K 4 / ofNat K 3) * ((1 : K) - tr2) =
      ofNat K 2 - (ofNat K 2 / ofNat K 3) * ((1 : K) - tr2) := by
    apply of_mul_left_cancel h3ne
    rw [left_distrib (ofNat K 3), mul_sub (ofNat K 3)]
    have ha : ofNat K 3 * ((ofNat K 4 / ofNat K 3) * ((1 : K) - tr2)) =
        ofNat K 4 * ((1 : K) - tr2) := by
      rw [← mul_assoc, of_mul_div_cancel_left h3ne]
    have hb : ofNat K 3 * ((ofNat K 2 / ofNat K 3) * ((1 : K) - tr2)) =
        ofNat K 2 * ((1 : K) - tr2) := by
      rw [← mul_assoc, of_mul_div_cancel_left h3ne]
    rw [ha, hb, h4eq, h3eq, h2eq]
    grind
  rw [hrhs] at hpur
  have hkey : (1 : K) - ofNat K 6 * ((1 : K) / ofNat K 2 - F / N) ≤ tr2 := by
    have h3mul := mul_le_mul_of_nonneg_left hpur (le_of_lt h3pos)
    have hl : ofNat K 3 * (ofNat K 4 * F / N) = ofNat K 12 * (F / N) := by
      rw [mul_div_assoc, mul_div_assoc, ← mul_assoc, ← ofNat_mul]
    have hr : ofNat K 3 * (ofNat K 2 - (ofNat K 2 / ofNat K 3) * ((1 : K) - tr2)) =
        ofNat K 6 - ofNat K 2 * ((1 : K) - tr2) := by
      rw [mul_sub, ← ofNat_mul, ← mul_assoc, of_mul_div_cancel_left h3ne]
    rw [hl, hr] at h3mul
    apply of_le_of_mul_le_mul_left h2pos
    have h62 : ofNat K 6 * ((1 : K) / ofNat K 2) = ofNat K 3 := by
      rw [mul_div_assoc, mul_one]; exact (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
    have h12 : ofNat K 2 * ofNat K 6 = ofNat K 12 := by rw [← ofNat_mul]
    have h6' : ofNat K 2 * ofNat K 3 = ofNat K 6 := by rw [← ofNat_mul]
    have hsimpL : ofNat K 2 * ((1 : K) - ofNat K 6 * ((1 : K) / ofNat K 2 - F / N)) =
        ofNat K 12 * (F / N) - ofNat K 4 := by
      rw [mul_sub, mul_one, mul_sub, h62, mul_sub, h6', ← mul_assoc, h12, h6eq, h4eq, h2eq]
      grind
    have hsimpR : ofNat K 6 - ofNat K 2 * ((1 : K) - tr2) = ofNat K 4 + ofNat K 2 * tr2 := by
      rw [h6eq, h4eq, h2eq]; grind
    rw [hsimpL]
    rw [hsimpR] at h3mul
    have hsub := of_sub_le_sub_right (ofNat K 4) h3mul
    have hcancel : ofNat K 4 + ofNat K 2 * tr2 - ofNat K 4 = ofNat K 2 * tr2 := by grind
    rwa [hcancel] at hsub
  exact le_trans hkey hmax

/-! ### 3. Dimension 4: Quantitative Hodge Stability (Lemma 1, `d = 4`) -/

/-- Pairwise deficit lower bound without square roots:
If `a_r² + x_r² ≤ m_r²` and `a_s² + x_s² ≤ m_s²` with `m_r, m_s > 0`, then
`2 (m_r m_s - a_r a_s) ≥ m_s (x_r² / m_r) + m_r (x_s² / m_s)`. -/
theorem d4_pairwise_deficit_lower {mr ms ar as xr xs : K}
    (hmr : (0 : K) < mr) (hms : (0 : K) < ms)
    (hr : ar * ar + xr * xr ≤ mr * mr) (hs : as * as + xs * xs ≤ ms * ms) :
    ms * (xr * xr / mr) + mr * (xs * xs / ms) ≤ ofNat K 2 * (mr * ms - ar * as) := by
  have hmr_ne : mr ≠ (0 : K) := ne_of_gt hmr
  have hms_ne : ms ≠ (0 : K) := ne_of_gt hms
  have hmrms : (0 : K) < mr * ms := mul_pos hmr hms
  apply of_le_of_mul_le_mul_left hmrms
  have hlhs : mr * ms * (ms * (xr * xr / mr) + mr * (xs * xs / ms)) =
      ms * ms * (xr * xr) + mr * mr * (xs * xs) := by
    rw [left_distrib]
    have h1 : mr * ms * (ms * (xr * xr / mr)) = ms * ms * (xr * xr) := by
      have : mr * ms * (ms * (xr * xr / mr)) = (ms * ms) * (mr * (xr * xr / mr)) := by grind
      rw [this, of_mul_div_cancel_left hmr_ne]
    have h2 : mr * ms * (mr * (xs * xs / ms)) = mr * mr * (xs * xs) := by
      have : mr * ms * (mr * (xs * xs / ms)) = (mr * mr) * (ms * (xs * xs / ms)) := by grind
      rw [this, of_mul_div_cancel_left hms_ne]
    rw [h1, h2]
  rw [hlhs]
  have hxr : xr * xr ≤ mr * mr - ar * ar := by
    have h := of_sub_le_sub_right (ar * ar) hr
    have hl : ar * ar + xr * xr - ar * ar = xr * xr := by grind
    rwa [hl] at h
  have hxs : xs * xs ≤ ms * ms - as * as := by
    have h := of_sub_le_sub_right (as * as) hs
    have hl : as * as + xs * xs - as * as = xs * xs := by grind
    rwa [hl] at h
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hxr (sq_nonneg ms))
    (mul_le_mul_of_nonneg_left hxs (sq_nonneg mr))
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hdiff : mr * ms * (ofNat K 2 * (mr * ms - ar * as)) -
      (ms * ms * (mr * mr - ar * ar) + mr * mr * (ms * ms - as * as)) =
      (mr * as - ms * ar) * (mr * as - ms * ar) := by
    rw [h2eq]; grind
  have hle : ms * ms * (mr * mr - ar * ar) + mr * mr * (ms * ms - as * as) ≤
      mr * ms * (ofNat K 2 * (mr * ms - ar * as)) :=
    (sub_nonneg).mp (by rw [hdiff]; exact sq_nonneg _)
  exact le_trans hsum hle

/-- Three-group weighted Cauchy–Schwarz without square roots:
For `m_1, m_2, m_3 > 0` with `m_1 + m_2 + m_3 = 1`,
`(x_1 + x_2 + x_3)² ≤ x_1² / m_1 + x_2² / m_2 + x_3² / m_3`. -/
theorem d4_weighted_cs_3 {m1 m2 m3 x1 x2 x3 : K}
    (hm1 : (0 : K) < m1) (hm2 : (0 : K) < m2) (hm3 : (0 : K) < m3)
    (hsum : m1 + m2 + m3 = (1 : K)) :
    (x1 + x2 + x3) * (x1 + x2 + x3) ≤
      x1 * x1 / m1 + x2 * x2 / m2 + x3 * x3 / m3 := by
  have hm1_ne : m1 ≠ (0 : K) := ne_of_gt hm1
  have hm2_ne : m2 ≠ (0 : K) := ne_of_gt hm2
  have hm3_ne : m3 ≠ (0 : K) := ne_of_gt hm3
  have hprod : (0 : K) < m1 * m2 * m3 := mul_pos (mul_pos hm1 hm2) hm3
  apply of_le_of_mul_le_mul_left hprod
  have hcancel : m1 * m2 * m3 * (x1 * x1 / m1 + x2 * x2 / m2 + x3 * x3 / m3) =
      m2 * m3 * (x1 * x1) + m1 * m3 * (x2 * x2) + m1 * m2 * (x3 * x3) := by
    rw [left_distrib, left_distrib]
    have h1 : m1 * m2 * m3 * (x1 * x1 / m1) = m2 * m3 * (x1 * x1) := by
      have : m1 * m2 * m3 * (x1 * x1 / m1) = (m2 * m3) * (m1 * (x1 * x1 / m1)) := by grind
      rw [this, of_mul_div_cancel_left hm1_ne]
    have h2 : m1 * m2 * m3 * (x2 * x2 / m2) = m1 * m3 * (x2 * x2) := by
      have : m1 * m2 * m3 * (x2 * x2 / m2) = (m1 * m3) * (m2 * (x2 * x2 / m2)) := by grind
      rw [this, of_mul_div_cancel_left hm2_ne]
    have h3 : m1 * m2 * m3 * (x3 * x3 / m3) = m1 * m2 * (x3 * x3) := by
      have : m1 * m2 * m3 * (x3 * x3 / m3) = (m1 * m2) * (m3 * (x3 * x3 / m3)) := by grind
      rw [this, of_mul_div_cancel_left hm3_ne]
    rw [h1, h2, h3]
  rw [hcancel]
  have hdiff : (m1 + m2 + m3) * (m2 * m3 * (x1 * x1) + m1 * m3 * (x2 * x2) + m1 * m2 * (x3 * x3)) -
      m1 * m2 * m3 * ((x1 + x2 + x3) * (x1 + x2 + x3)) =
      m3 * ((m2 * x1 - m1 * x2) * (m2 * x1 - m1 * x2)) +
      m2 * ((m3 * x1 - m1 * x3) * (m3 * x1 - m1 * x3)) +
      m1 * ((m3 * x2 - m2 * x3) * (m3 * x2 - m2 * x3)) := by
    grind
  rw [hsum, one_mul'] at hdiff
  have hnn : (0 : K) ≤
      m3 * ((m2 * x1 - m1 * x2) * (m2 * x1 - m1 * x2)) +
      m2 * ((m3 * x1 - m1 * x3) * (m3 * x1 - m1 * x3)) +
      m1 * ((m3 * x2 - m2 * x3) * (m3 * x2 - m2 * x3)) :=
    of_add_nonneg
      (of_add_nonneg (of_mul_nonneg (le_of_lt hm3) (sq_nonneg _))
                     (of_mul_nonneg (le_of_lt hm2) (sq_nonneg _)))
      (of_mul_nonneg (le_of_lt hm1) (sq_nonneg _))
  exact (sub_nonneg).mp (by rw [hdiff]; exact hnn)

/-- Dominant pair weight deficit bound in `d = 4`:
If `0 ≤ η ≤ 1/4`, `g = 2 - η ≤ 3 z²`, `η ≥ e · z²` where `e = 1 - m ≥ 0`, then
`e ≤ 3 η / (2 - η) ≤ 2 η`. -/
theorem d4_dominant_pair_deficit {η z2 e : K}
    (hη_nn : (0 : K) ≤ η) (hη_le : η ≤ (1 : K) / ofNat K 4)
    (he_nn : (0 : K) ≤ e)
    (hg : ofNat K 2 - η ≤ ofNat K 3 * z2)
    (hlow : e * z2 ≤ η) :
    e ≤ ofNat K 3 * η / (ofNat K 2 - η) ∧ ofNat K 3 * η / (ofNat K 2 - η) ≤ ofNat K 2 * η := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h2m_ge : ofNat K 3 / ofNat K 2 ≤ ofNat K 2 - η := by
    have h14 : (1 : K) / ofNat K 4 ≤ (1 : K) / ofNat K 2 :=
      div_le_div_of_nonneg_left zero_le_one h2pos (ofNat_le_ofNat (by decide : 2 ≤ 4))
    have hη_half : η ≤ (1 : K) / ofNat K 2 := le_trans hη_le h14
    have hsub := of_sub_le_sub_left (ofNat K 2) hη_half
    have h32 : ofNat K 2 - (1 : K) / ofNat K 2 = ofNat K 3 / ofNat K 2 := by
      apply of_mul_left_cancel h2ne
      rw [mul_sub, of_mul_div_cancel_left h2ne, of_mul_div_cancel_left h2ne, h3eq, h2eq]
      grind
    rwa [h32] at hsub
  have h32_pos : (0 : K) < ofNat K 3 / ofNat K 2 := div_pos (ofNat_pos (by decide : 0 < 3)) h2pos
  have hden_pos : (0 : K) < ofNat K 2 - η := lt_of_lt_of_le h32_pos h2m_ge
  constructor
  · rw [le_div_iff hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hg he_nn
    have h2 : e * (ofNat K 3 * z2) = ofNat K 3 * (e * z2) := by grind
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlow (ofNat_nonneg 3))
  · rw [div_le_iff hden_pos]
    have h3le : ofNat K 3 ≤ ofNat K 2 * (ofNat K 2 - η) := by
      have h := mul_le_mul_of_nonneg_left h2m_ge (le_of_lt h2pos)
      rwa [of_mul_div_cancel_left h2ne] at h
    have hmul := mul_le_mul_of_nonneg_right h3le hη_nn
    have heq : ofNat K 2 * (ofNat K 2 - η) * η = ofNat K 2 * η * (ofNat K 2 - η) := by grind
    rwa [heq] at hmul

/-- Off-pair imaginary weight bound in `d = 4`:
For `m = 1 - e` with `e ≥ 0`, `4 m e + 2 e² ≤ 4 e`. -/
theorem d4_off_pair_imag_bound {m e : K} (hm : m + e = (1 : K)) :
    ofNat K 4 * m * e + ofNat K 2 * (e * e) ≤ ofNat K 4 * e := by
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have hdiff : ofNat K 4 * e - (ofNat K 4 * m * e + ofNat K 2 * (e * e)) =
      ofNat K 2 * (e * e) := by
    have hm' : m = (1 : K) - e := by grind
    rw [hm', h4eq, h2eq]; grind
  exact (sub_nonneg).mp (by rw [hdiff]; exact of_mul_nonneg (ofNat_nonneg 2) (sq_nonneg e))

/-- **Lemma 1 (`d = 4` Hodge-isotropic simple-wedge overlap)**:
Let `δ ≥ 0`, `η = 4 δ`, `ov ≥ 0` be the best Hodge-isotropic simple-wedge overlap.
If whenever `η ≤ 1/4` we have `m = 1 - e`, `0 ≤ e ≤ 2 η`, `t ≥ 0`, `t² ≥ m² - η - 4 e`,
and `ov ≥ (m + t) / 2`, then in all cases `ov ≥ 1 - 11 η = 1 - 44 δ = 1 - C_4 δ`. -/
theorem d4_hodge_stability_bound {δ ov m e t : K}
    (hδ : (0 : K) ≤ δ) (hov_nn : (0 : K) ≤ ov)
    (hsmall : ofNat K 4 * δ ≤ (1 : K) / ofNat K 4 →
      m + e = (1 : K) ∧ (0 : K) ≤ e ∧ e ≤ ofNat K 2 * (ofNat K 4 * δ) ∧
      (0 : K) ≤ t ∧ m * m - ofNat K 4 * δ - ofNat K 4 * e ≤ t * t ∧
      (m + t) / ofNat K 2 ≤ ov) :
    (1 : K) - ofNat K (slaterConst 4) * δ ≤ ov := by
  let η : K := ofNat K 4 * δ
  have h44eq : ofNat K (slaterConst 4) * δ = ofNat K 11 * η := by
    show ofNat K 44 * δ = ofNat K 11 * (ofNat K 4 * δ)
    rw [← mul_assoc, ← ofNat_mul]
  rw [h44eq]
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  by_cases hη : η ≤ (1 : K) / ofNat K 4
  · obtain ⟨hme, he_nn, he_le, ht_nn, ht_sq, hov_ge⟩ := hsmall hη
    have hη_nn : (0 : K) ≤ η := of_mul_nonneg (ofNat_nonneg 4) hδ
    have he_half : e ≤ (1 : K) / ofNat K 2 := by
      have h2mul := mul_le_mul_of_nonneg_left hη (ofNat_nonneg 2)
      have h24 : ofNat K 2 * ((1 : K) / ofNat K 4) = (1 : K) / ofNat K 2 := by
        rw [mul_div_assoc, mul_one, div_eq_div_iff (ne_of_gt h4pos) h2ne, one_mul', ← ofNat_mul]
      rw [h24] at h2mul
      exact le_trans he_le h2mul
    have hm_ge : (1 : K) / ofNat K 2 ≤ m := by
      have hm' : m = (1 : K) - e := by grind
      rw [hm']
      have h := of_sub_le_sub_left (1 : K) he_half
      have h1h : (1 : K) - (1 : K) / ofNat K 2 = (1 : K) / ofNat K 2 := by
        apply of_mul_left_cancel h2ne
        rw [mul_sub, mul_one, of_mul_div_cancel_left h2ne]
        have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
        rw [h2]; grind
      rwa [h1h] at h
    have hm_pos : (0 : K) < m := lt_of_lt_of_le (div_pos zero_lt_one h2pos) hm_ge
    have hm_ne : m ≠ (0 : K) := ne_of_gt hm_pos
    have ht_ge : m - (η + ofNat K 4 * e) / m ≤ t := by
      by_cases hpos : (0 : K) ≤ m - (η + ofNat K 4 * e) / m
      · have hsq_le : (m - (η + ofNat K 4 * e) / m) * (m - (η + ofNat K 4 * e) / m) ≤ t * t := by
          have hgap : (m * m - η - ofNat K 4 * e) -
              (m - (η + ofNat K 4 * e) / m) * (m - (η + ofNat K 4 * e) / m) =
              (η + ofNat K 4 * e) * (m - (η + ofNat K 4 * e) / m) / m := by
            apply of_mul_left_cancel (mul_ne_zero hm_ne hm_ne)
            have hdiv1 : m * m * ((η + ofNat K 4 * e) * (m - (η + ofNat K 4 * e) / m) / m) =
                (η + ofNat K 4 * e) * (m * m - (η + ofNat K 4 * e)) := by
              have h1 : m * m * ((η + ofNat K 4 * e) * (m - (η + ofNat K 4 * e) / m) / m) =
                  (η + ofNat K 4 * e) * (m * (m - (η + ofNat K 4 * e) / m)) := by
                have : m * m * ((η + ofNat K 4 * e) * (m - (η + ofNat K 4 * e) / m) / m) =
                    m * (m * ((η + ofNat K 4 * e) * (m - (η + ofNat K 4 * e) / m) / m)) := by grind
                rw [this, of_mul_div_cancel_left hm_ne]; grind
              rw [h1, mul_sub, of_mul_div_cancel_left hm_ne]
            have hdiv2 : m * m * ((m - (η + ofNat K 4 * e) / m) * (m - (η + ofNat K 4 * e) / m)) =
                (m * m - (η + ofNat K 4 * e)) * (m * m - (η + ofNat K 4 * e)) := by
              have h1 : m * (m - (η + ofNat K 4 * e) / m) = m * m - (η + ofNat K 4 * e) := by
                rw [mul_sub, of_mul_div_cancel_left hm_ne]
              calc m * m * ((m - (η + ofNat K 4 * e) / m) * (m - (η + ofNat K 4 * e) / m))
                  = (m * (m - (η + ofNat K 4 * e) / m)) * (m * (m - (η + ofNat K 4 * e) / m)) := by grind
                _ = (m * m - (η + ofNat K 4 * e)) * (m * m - (η + ofNat K 4 * e)) := by rw [h1]
            rw [mul_sub, hdiv1, hdiv2]; grind
          have hgap_nn : (0 : K) ≤ (η + ofNat K 4 * e) * (m - (η + ofNat K 4 * e) / m) / m :=
            div_nonneg (of_mul_nonneg (of_add_nonneg hη_nn (of_mul_nonneg (ofNat_nonneg 4) he_nn)) hpos)
              hm_pos
          have hle1 : (m - (η + ofNat K 4 * e) / m) * (m - (η + ofNat K 4 * e) / m) ≤
              m * m - η - ofNat K 4 * e := (sub_nonneg).mp (by rw [hgap]; exact hgap_nn)
          exact le_trans hle1 ht_sq
        exact Classical.byContradiction fun hlt => by
          have hlt' : t < m - (η + ofNat K 4 * e) / m := lt_of_not_le hlt
          have hsq_lt : t * t < (m - (η + ofNat K 4 * e) / m) * (m - (η + ofNat K 4 * e) / m) := by
            have h1 := mul_lt_mul_of_pos_left hlt' (lt_of_le_of_lt ht_nn hlt')
            have h2 := mul_le_mul_of_nonneg_right (le_of_lt hlt') ht_nn
            exact lt_of_le_of_lt h2 h1
          exact not_le_of_lt hsq_lt hsq_le
      · exact le_trans (le_of_lt (lt_of_not_le hpos)) ht_nn
    have hstep2 : m - (η + ofNat K 4 * e) / (ofNat K 2 * m) ≤ (m + t) / ofNat K 2 := by
      have hadd := add_le_add_left m ht_ge
      have hdiv := div_le_div_of_nonneg_right hadd h2pos
      have heq : (m + (m - (η + ofNat K 4 * e) / m)) / ofNat K 2 =
          m - (η + ofNat K 4 * e) / (ofNat K 2 * m) := by
        apply of_mul_left_cancel (mul_ne_zero h2ne hm_ne)
        have h2m : ofNat K 2 * m * ((m + (m - (η + ofNat K 4 * e) / m)) / ofNat K 2) =
            m * (m + (m - (η + ofNat K 4 * e) / m)) := by
          have : ofNat K 2 * m * ((m + (m - (η + ofNat K 4 * e) / m)) / ofNat K 2) =
              m * (ofNat K 2 * ((m + (m - (η + ofNat K 4 * e) / m)) / ofNat K 2)) := by grind
          rw [this, of_mul_div_cancel_left h2ne]
        rw [h2m, mul_sub, of_mul_div_cancel_left (mul_ne_zero h2ne hm_ne),
            left_distrib, mul_sub, of_mul_div_cancel_left hm_ne]
        have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
        rw [h2]; grind
      rwa [heq] at hdiv
    have h2m_ge1 : (1 : K) ≤ ofNat K 2 * m := by
      have h := mul_le_mul_of_nonneg_left hm_ge (le_of_lt h2pos)
      rwa [of_mul_div_cancel_left h2ne] at h
    have hdiv_le : (η + ofNat K 4 * e) / (ofNat K 2 * m) ≤ η + ofNat K 4 * e := by
      rw [div_le_iff (mul_pos h2pos hm_pos)]
      have hnn := of_add_nonneg hη_nn (of_mul_nonneg (ofNat_nonneg 4) he_nn)
      have h := mul_le_mul_of_nonneg_left h2m_ge1 hnn
      rwa [mul_one] at h
    have hstep3 : (1 : K) - η - ofNat K 5 * e ≤ m - (η + ofNat K 4 * e) / (ofNat K 2 * m) := by
      have hm' : m = (1 : K) - e := by grind
      have h5 : ofNat K 5 = ofNat K 4 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      have hsub := of_sub_le_sub_left m hdiv_le
      have heq : m - (η + ofNat K 4 * e) = (1 : K) - η - ofNat K 5 * e := by
        rw [hm', h5]; grind
      rwa [heq] at hsub
    have hstep4 : (1 : K) - ofNat K 11 * η ≤ (1 : K) - η - ofNat K 5 * e := by
      have h5e : ofNat K 5 * e ≤ ofNat K 10 * η := by
        have h := mul_le_mul_of_nonneg_left he_le (ofNat_nonneg 5)
        rwa [← mul_assoc, ← ofNat_mul] at h
      have h11 : ofNat K 11 = (1 : K) + ofNat K 10 := by rw [← ofNat_one, ← ofNat_add]
      have hsub := of_sub_le_sub_left ((1 : K) - η) h5e
      have heq : (1 : K) - η - ofNat K 10 * η = (1 : K) - ofNat K 11 * η := by
        rw [h11]; grind
      rwa [heq] at hsub
    exact le_trans hstep4 (le_trans hstep3 (le_trans hstep2 hov_ge))
  · have hgt : (1 : K) / ofNat K 4 < η := lt_of_not_le hη
    have h11gt : ofNat K 11 / ofNat K 4 < ofNat K 11 * η := by
      have h := mul_lt_mul_of_pos_left hgt (ofNat_pos (by decide : 0 < 11))
      rwa [mul_div_assoc, mul_one] at h
    have h1lt : (1 : K) < ofNat K 11 / ofNat K 4 := by
      rw [lt_div_iff h4pos, one_mul']
      exact ofNat_lt_ofNat (by decide : 4 < 11)
    have hneg : (1 : K) - ofNat K 11 * η < (0 : K) := by
      have h := lt_trans h1lt h11gt
      have h1 := add_lt_add_right (-(ofNat K 11 * η)) h
      simpa [sub_eq_add_neg, add_neg_cancel'] using h1
    exact le_trans (le_of_lt hneg) hov_nn

/-! ### 4. Dimension 5: Haar Deficit Elimination & Stability (Lemma 1, `d = 5`) -/

/-- **Lemma 1 (`d = 5` Haar deficit elimination)**:
With `α_0 = 1/5`, `α_1 = 2/5`, `α_2 = 1/3`, `p_0 + p_1 + p_2 = 1`, `N > 0`, `H ≥ 0`,
`H ≥ 3 N α_0 p_0 - (3/2) α_0 s_0`, and
`H = N (α_0 p_0 + α_1 p_1 + α_2 p_2)/2 - α_1 F - (α_1 - α_0) s_0`,
eliminating `s_0` yields `δ ≥ (5/4) p_0 + (1/12) p_2` where `δ = 1/2 - F/N`,
and hence `6 (p_0 + p_2) ≤ 72 δ = C_5 δ`. -/
theorem d5_haar_deficit_elimination {N F H p0 p1 p2 s0 : K} (hN : (0 : K) < N)
    (hH_nn : (0 : K) ≤ H) (hp0 : (0 : K) ≤ p0)
    (hsum : p0 + p1 + p2 = (1 : K))
    (hH_low : ofNat K 3 * N * ((1 : K) / ofNat K 5) * p0 -
        (ofNat K 3 / ofNat K 2) * ((1 : K) / ofNat K 5) * s0 ≤ H)
    (hH_eq : H = N * (((1 : K) / ofNat K 5) * p0 + (ofNat K 2 / ofNat K 5) * p1 +
        ((1 : K) / ofNat K 3) * p2) / ofNat K 2 -
        (ofNat K 2 / ofNat K 5) * F -
        ((ofNat K 2 / ofNat K 5) - (1 : K) / ofNat K 5) * s0) :
    (ofNat K 5 / ofNat K 4) * p0 + ((1 : K) / ofNat K 12) * p2 ≤ (1 : K) / ofNat K 2 - F / N ∧
    ofNat K 6 * (p0 + p2) ≤ ofNat K (slaterConst 5) * ((1 : K) / ofNat K 2 - F / N) := by
  have hNne : N ≠ (0 : K) := ne_of_gt hN
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by decide : 0 < 5)
  have h10pos : (0 : K) < ofNat K 10 := ofNat_pos (by decide : 0 < 10)
  have h12pos : (0 : K) < ofNat K 12 := ofNat_pos (by decide : 0 < 12)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  have h4ne : ofNat K 4 ≠ (0 : K) := ne_of_gt h4pos
  have h5ne : ofNat K 5 ≠ (0 : K) := ne_of_gt h5pos
  have h10ne : ofNat K 10 ≠ (0 : K) := ne_of_gt h10pos
  have h12ne : ofNat K 12 ≠ (0 : K) := ne_of_gt h12pos
  have hlow10 : ofNat K 6 * N * p0 - ofNat K 3 * s0 ≤ ofNat K 10 * H := by
    have h := mul_le_mul_of_nonneg_left hH_low (le_of_lt h10pos)
    have h10_5 : ofNat K 10 * ((1 : K) / ofNat K 5) = ofNat K 2 := by
      rw [mul_div_assoc, mul_one]; exact (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul])
    have h10_32 : ofNat K 10 * ((ofNat K 3 / ofNat K 2) * ((1 : K) / ofNat K 5)) = ofNat K 3 := by
      rw [div_mul_div _ _ _ _ h2ne h5ne, mul_one, ← ofNat_mul, of_mul_div_cancel_left h10ne]
    have hlhs : ofNat K 10 * (ofNat K 3 * N * ((1 : K) / ofNat K 5) * p0 -
        (ofNat K 3 / ofNat K 2) * ((1 : K) / ofNat K 5) * s0) =
        ofNat K 6 * N * p0 - ofNat K 3 * s0 := by
      rw [mul_sub]
      have ha : ofNat K 10 * (ofNat K 3 * N * ((1 : K) / ofNat K 5) * p0) =
          ofNat K 6 * N * p0 := by
        have : ofNat K 10 * (ofNat K 3 * N * ((1 : K) / ofNat K 5) * p0) =
            (ofNat K 3 * (ofNat K 10 * ((1 : K) / ofNat K 5))) * N * p0 := by grind
        rw [this, h10_5, ← ofNat_mul]
      have hb : ofNat K 10 * ((ofNat K 3 / ofNat K 2) * ((1 : K) / ofNat K 5) * s0) =
          ofNat K 3 * s0 := by
        rw [← mul_assoc, h10_32]
      rw [ha, hb]
    rwa [hlhs] at h
  have heq30 : ofNat K 30 * H =
      ofNat K 3 * N * p0 + ofNat K 6 * N * p1 + ofNat K 5 * N * p2 -
      ofNat K 12 * F - ofNat K 6 * s0 := by
    have h := congrArg (ofNat K 30 * ·) hH_eq
    have h30_2 : ofNat K 30 / ofNat K 2 = ofNat K 15 := (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
    have h15_5 : ofNat K 15 * ((1 : K) / ofNat K 5) = ofNat K 3 := by
      rw [mul_div_assoc, mul_one]; exact (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul])
    have h15_25 : ofNat K 15 * (ofNat K 2 / ofNat K 5) = ofNat K 6 := by
      rw [mul_div_assoc]; exact (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
    have h15_3 : ofNat K 15 * ((1 : K) / ofNat K 3) = ofNat K 5 := by
      rw [mul_div_assoc, mul_one]; exact (of_div_eq_iff h3ne).mpr (by rw [← ofNat_mul])
    have h30_25 : ofNat K 30 * (ofNat K 2 / ofNat K 5) = ofNat K 12 := by
      rw [mul_div_assoc]; exact (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
    have h30_15 : ofNat K 30 * ((ofNat K 2 / ofNat K 5) - (1 : K) / ofNat K 5) = ofNat K 6 := by
      rw [← sub_div]
      have h21 : ofNat K 2 - (1 : K) = (1 : K) := by
        have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
        rw [h2]; grind
      rw [h21, mul_div_assoc, mul_one]
      exact (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul])
    have hrhs : ofNat K 30 * (N * (((1 : K) / ofNat K 5) * p0 + (ofNat K 2 / ofNat K 5) * p1 +
        ((1 : K) / ofNat K 3) * p2) / ofNat K 2 -
        (ofNat K 2 / ofNat K 5) * F -
        ((ofNat K 2 / ofNat K 5) - (1 : K) / ofNat K 5) * s0) =
        ofNat K 3 * N * p0 + ofNat K 6 * N * p1 + ofNat K 5 * N * p2 -
        ofNat K 12 * F - ofNat K 6 * s0 := by
      rw [mul_sub, mul_sub]
      have ha : ofNat K 30 * (N * (((1 : K) / ofNat K 5) * p0 + (ofNat K 2 / ofNat K 5) * p1 +
          ((1 : K) / ofNat K 3) * p2) / ofNat K 2) =
          ofNat K 3 * N * p0 + ofNat K 6 * N * p1 + ofNat K 5 * N * p2 := by
        have h1 : ofNat K 30 * (N * (((1 : K) / ofNat K 5) * p0 + (ofNat K 2 / ofNat K 5) * p1 +
            ((1 : K) / ofNat K 3) * p2) / ofNat K 2) =
            (ofNat K 30 / ofNat K 2) * (N * (((1 : K) / ofNat K 5) * p0 + (ofNat K 2 / ofNat K 5) * p1 +
            ((1 : K) / ofNat K 3) * p2)) := by
          rw [mul_div_assoc, ← div_mul_eq_mul_div]
        rw [h1, h30_2]
        have h2 : ofNat K 15 * (N * (((1 : K) / ofNat K 5) * p0 + (ofNat K 2 / ofNat K 5) * p1 +
            ((1 : K) / ofNat K 3) * p2)) =
            (ofNat K 15 * ((1 : K) / ofNat K 5)) * N * p0 +
            (ofNat K 15 * (ofNat K 2 / ofNat K 5)) * N * p1 +
            (ofNat K 15 * ((1 : K) / ofNat K 3)) * N * p2 := by grind
        rw [h2, h15_5, h15_25, h15_3]
      have hb : ofNat K 30 * ((ofNat K 2 / ofNat K 5) * F) = ofNat K 12 * F := by
        rw [← mul_assoc, h30_25]
      have hc : ofNat K 30 * (((ofNat K 2 / ofNat K 5) - (1 : K) / ofNat K 5) * s0) =
          ofNat K 6 * s0 := by
        rw [← mul_assoc, h30_15]
      rw [ha, hb, hc]
    rwa [hrhs] at h
  have h12N : ofNat K 15 * N * p0 + N * p2 ≤ ofNat K 12 * N * ((1 : K) / ofNat K 2 - F / N) := by
    have hlow20 := mul_le_mul_of_nonneg_left hlow10 (ofNat_nonneg 2)
    have hlow20' : ofNat K 12 * N * p0 - ofNat K 6 * s0 ≤ ofNat K 20 * H := by
      have hl : ofNat K 2 * (ofNat K 6 * N * p0 - ofNat K 3 * s0) =
          ofNat K 12 * N * p0 - ofNat K 6 * s0 := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, ← ofNat_mul, ← mul_assoc, ← ofNat_mul]
      have hr : ofNat K 2 * (ofNat K 10 * H) = ofNat K 20 * H := by
        rw [← mul_assoc, ← ofNat_mul]
      rwa [hl, hr] at hlow20
    have h12_6 : ofNat K 12 * N * ((1 : K) / ofNat K 2 - F / N) =
        ofNat K 6 * N - ofNat K 12 * F := by
      rw [mul_sub]
      have ha : ofNat K 12 * N * ((1 : K) / ofNat K 2) = ofNat K 6 * N := by
        have : ofNat K 12 * N * ((1 : K) / ofNat K 2) =
            (ofNat K 12 * ((1 : K) / ofNat K 2)) * N := by grind
        rw [this, mul_div_assoc, mul_one]
        have h122 : ofNat K 12 / ofNat K 2 = ofNat K 6 :=
          (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
        rw [h122]
      have hb : ofNat K 12 * N * (F / N) = ofNat K 12 * F := by
        have : ofNat K 12 * N * (F / N) = ofNat K 12 * (N * (F / N)) := by grind
        rw [this, of_mul_div_cancel_left hNne]
      rw [ha, hb]
    rw [h12_6]
    have hcomb : (ofNat K 6 * N - ofNat K 12 * F) - (ofNat K 15 * N * p0 + N * p2) =
        ofNat K 10 * H + (ofNat K 20 * H - (ofNat K 12 * N * p0 - ofNat K 6 * s0)) := by
      have hp1 : p1 = (1 : K) - p0 - p2 := by grind
      have h30 : ofNat K 30 = ofNat K 20 + ofNat K 10 := by rw [← ofNat_add]
      have h15 : ofNat K 15 = ofNat K 12 + ofNat K 3 := by rw [← ofNat_add]
      have h6_3 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
      have h6_5 : ofNat K 6 = ofNat K 5 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      -- Use a clean linear combination without feeding H's definition to grind
      have heq : ofNat K 20 * H + ofNat K 10 * H =
          ofNat K 3 * N * p0 + ofNat K 6 * N * ((1 : K) - p0 - p2) + ofNat K 5 * N * p2 -
          ofNat K 12 * F - ofNat K 6 * s0 := by
        have h := heq30
        rw [hp1, h30, right_distrib] at h
        exact h
      clear hH_eq hH_low hlow10 hlow20 heq30 hsum h12_6
      rw [h15]
      have hsub6 : ofNat K 6 * N * ((1 : K) - p0 - p2) =
          ofNat K 6 * N - ofNat K 6 * N * p0 - ofNat K 6 * N * p2 := by grind
      rw [hsub6] at heq
      have h3m6 : ofNat K 3 * N * p0 + (ofNat K 6 * N - ofNat K 6 * N * p0 - ofNat K 6 * N * p2) +
          ofNat K 5 * N * p2 =
          ofNat K 6 * N - ofNat K 3 * N * p0 - N * p2 := by
        have h1 : ofNat K 6 * N * p0 = ofNat K 3 * N * p0 + ofNat K 3 * N * p0 := by
          rw [h6_3]; grind
        have h2 : ofNat K 6 * N * p2 = ofNat K 5 * N * p2 + N * p2 := by
          rw [h6_5]; grind
        rw [h1, h2]; grind
      rw [h3m6] at heq
      grind
    exact (sub_nonneg).mp (by
      rw [hcomb]
      exact of_add_nonneg (of_mul_nonneg (ofNat_nonneg 10) hH_nn) (sub_nonneg.mpr hlow20'))
  have h1 : (ofNat K 5 / ofNat K 4) * p0 + ((1 : K) / ofNat K 12) * p2 ≤
      (1 : K) / ofNat K 2 - F / N := by
    apply of_le_of_mul_le_mul_left (mul_pos h12pos hN)
    have hlhs : ofNat K 12 * N * ((ofNat K 5 / ofNat K 4) * p0 + ((1 : K) / ofNat K 12) * p2) =
        ofNat K 15 * N * p0 + N * p2 := by
      rw [left_distrib]
      have ha : ofNat K 12 * N * ((ofNat K 5 / ofNat K 4) * p0) = ofNat K 15 * N * p0 := by
        have h12_54 : ofNat K 12 * (ofNat K 5 / ofNat K 4) = ofNat K 15 := by
          rw [mul_div_assoc]; exact (of_div_eq_iff h4ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
        have : ofNat K 12 * N * ((ofNat K 5 / ofNat K 4) * p0) =
            (ofNat K 12 * (ofNat K 5 / ofNat K 4)) * N * p0 := by grind
        rw [this, h12_54]
      have hb : ofNat K 12 * N * (((1 : K) / ofNat K 12) * p2) = N * p2 := by
        have : ofNat K 12 * N * (((1 : K) / ofNat K 12) * p2) =
            (ofNat K 12 * ((1 : K) / ofNat K 12)) * N * p2 := by grind
        rw [this, of_mul_div_cancel_left h12ne, one_mul']
      rw [ha, hb]
    rwa [hlhs]
  refine ⟨h1, ?_⟩
  show ofNat K 6 * (p0 + p2) ≤ ofNat K 72 * ((1 : K) / ofNat K 2 - F / N)
  have h72 := mul_le_mul_of_nonneg_left h1 (ofNat_nonneg 72)
  have h72_lhs : ofNat K 72 * ((ofNat K 5 / ofNat K 4) * p0 + ((1 : K) / ofNat K 12) * p2) =
      ofNat K 90 * p0 + ofNat K 6 * p2 := by
    rw [left_distrib]
    have ha : ofNat K 72 * ((ofNat K 5 / ofNat K 4) * p0) = ofNat K 90 * p0 := by
      rw [← mul_assoc, mul_div_assoc]
      have h72_54 : ofNat K 72 * ofNat K 5 / ofNat K 4 = ofNat K 90 :=
        (of_div_eq_iff h4ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
      rw [h72_54]
    have hb : ofNat K 72 * (((1 : K) / ofNat K 12) * p2) = ofNat K 6 * p2 := by
      rw [← mul_assoc, mul_div_assoc, mul_one]
      have h72_12 : ofNat K 72 / ofNat K 12 = ofNat K 6 :=
        (of_div_eq_iff h12ne).mpr (by rw [← ofNat_mul])
      rw [h72_12]
    rw [ha, hb]
  rw [h72_lhs] at h72
  have h90_ge : ofNat K 6 * (p0 + p2) ≤ ofNat K 90 * p0 + ofNat K 6 * p2 := by
    rw [left_distrib]
    have h90 : ofNat K 90 = ofNat K 6 + ofNat K 84 := by rw [← ofNat_add]
    rw [h90, right_distrib]
    have h := add_le_add_left (ofNat K 6 * p0) (of_mul_nonneg (ofNat_nonneg 84) hp0)
    rw [add_zero] at h
    exact add_le_add_right (ofNat K 6 * p2) h
  exact le_trans h90_ge h72

/-! ### 5. All Dimensions `d ≥ 6`: Transport Minimum & Symbolic Constant `6 R / c_d ≤ 8 d` -/

/-- The third branch of `c_d` in Lemma 1 (`d ≥ 6`): `3 R (5 - R_2) / (2 (R_2 + 15))`. -/
def transportC3 (d : Nat) : K :=
  ofNat K 3 * ratioR (K := K) d * (ofNat K 5 - ratioR2 (K := K) d) /
    (ofNat K 2 * (ratioR2 (K := K) d + ofNat K 15))

/-- Exact identity `(R_2 + 15) / (5 - R_2) = d` for all `d ≥ 6`. -/
theorem ratioR2_add_15_div_5_sub {d : Nat} (hd : 6 ≤ d) :
    (ratioR2 (K := K) d + ofNat K 15) / (ofNat K 5 - ratioR2 (K := K) d) = ofNat K d := by
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega : 0 < d + 1)
  have hdp1_ne : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt hdp1_pos
  have h5sub : ofNat K 5 - ratioR2 (K := K) d = ofNat K 20 / ofNat K (d + 1) :=
    five_sub_ratioR2 (by omega : 3 ≤ d)
  have h5sub_ne : ofNat K 5 - ratioR2 (K := K) d ≠ (0 : K) := by
    rw [h5sub]
    exact ne_of_gt (div_pos (ofNat_pos (by decide : 0 < 20)) hdp1_pos)
  rw [of_div_eq_iff h5sub_ne, h5sub]
  unfold ratioR2
  apply of_mul_left_cancel hdp1_ne
  rw [left_distrib, of_mul_div_cancel_left hdp1_ne]
  have hrhs : ofNat K (d + 1) * (ofNat K d * (ofNat K 20 / ofNat K (d + 1))) =
      ofNat K d * ofNat K 20 := by
    have : ofNat K (d + 1) * (ofNat K d * (ofNat K 20 / ofNat K (d + 1))) =
        ofNat K d * (ofNat K (d + 1) * (ofNat K 20 / ofNat K (d + 1))) := by grind
    rw [this, of_mul_div_cancel_left hdp1_ne]
  rw [hrhs]
  rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul]
  congr 1
  omega

/-- Positivity of all three branches of `c_d` for every `d ≥ 6`. -/
theorem transport_branches_pos {d : Nat} (hd : 6 ≤ d) :
    (0 : K) < (ratioR (K := K) d + ofNat K 5) / ofNat K 2 ∧
    (0 : K) < (ratioR (K := K) d - ratioR2 (K := K) d) / ofNat K 2 ∧
    (0 : K) < transportC3 (K := K) d := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hRpos : (0 : K) < ratioR (K := K) d := by
    unfold ratioR
    exact div_pos (mul_pos (mul_pos (ofNat_pos (by decide : 0 < 10))
      (ofNat_pos (by omega : 0 < d - 2))) (ofNat_pos (by omega : 0 < d - 3)))
      (mul_pos (ofNat_pos (by omega : 0 < d)) (ofNat_pos (by omega : 0 < d + 1)))
  have hR2pos : (0 : K) < ratioR2 (K := K) d := by
    unfold ratioR2
    exact div_pos (mul_pos (ofNat_pos (by decide : 0 < 5)) (ofNat_pos (by omega : 0 < d - 3)))
      (ofNat_pos (by omega : 0 < d + 1))
  have h5sub_pos : (0 : K) < ofNat K 5 - ratioR2 (K := K) d := by
    rw [five_sub_ratioR2 (by omega : 3 ≤ d)]
    exact div_pos (ofNat_pos (by decide : 0 < 20)) (ofNat_pos (by omega : 0 < d + 1))
  have hRsub_pos : (0 : K) < ratioR (K := K) d - ratioR2 (K := K) d :=
    sub_pos.mpr (ratioR2_lt_ratioR (by omega : 5 ≤ d))
  refine ⟨div_pos (of_add_pos hRpos (ofNat_pos (by decide : 0 < 5))) h2pos,
          div_pos hRsub_pos h2pos, ?_⟩
  unfold transportC3
  exact div_pos (mul_pos (mul_pos (ofNat_pos (by decide : 0 < 3)) hRpos) h5sub_pos)
    (mul_pos h2pos (of_add_pos hR2pos (ofNat_pos (by decide : 0 < 15))))

/-- **Lemma 1 (`d ≥ 6` piecewise fractional-linear transport lower bound)**:
For any `d ≥ 6`, `p0, p2 ≥ 0`, and any `c` bounded above by all three branches
`(R + 5)/2`, `(R - R_2)/2`, and `3 R (5 - R_2) / (2 (R_2 + 15))`, if
`R δ ≥ ((R + 5)/2) p0 + ((R - R_2)/2) p2 - (R - 5/2) · cap` with
`cap ≤ 2 p0` and `cap ≤ 2 R_2 p2 / 15`, then `c (p0 + p2) ≤ R δ`. -/
theorem d_ge_6_transport_lower {d : Nat} (hd : 6 ≤ d) {p0 p2 cap δ c : K}
    (hp0 : (0 : K) ≤ p0) (hp2 : (0 : K) ≤ p2)
    (hc1 : c ≤ (ratioR (K := K) d + ofNat K 5) / ofNat K 2)
    (hc2 : c ≤ (ratioR (K := K) d - ratioR2 (K := K) d) / ofNat K 2)
    (hc3 : c ≤ transportC3 (K := K) d)
    (hcap1 : cap ≤ ofNat K 2 * p0)
    (hcap2 : cap ≤ ofNat K 2 * ratioR2 (K := K) d * p2 / ofNat K 15)
    (htrans : ((ratioR (K := K) d + ofNat K 5) / ofNat K 2) * p0 +
        ((ratioR (K := K) d - ratioR2 (K := K) d) / ofNat K 2) * p2 -
        (ratioR (K := K) d - ofNat K 5 / ofNat K 2) * cap ≤ ratioR (K := K) d * δ) :
    c * (p0 + p2) ≤ ratioR (K := K) d * δ := by
  let R : K := ratioR (K := K) d
  let R2 : K := ratioR2 (K := K) d
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h15pos : (0 : K) < ofNat K 15 := ofNat_pos (by decide : 0 < 15)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h15ne : ofNat K 15 ≠ (0 : K) := ne_of_gt h15pos
  have hR2pos : (0 : K) < R2 := by
    change (0 : K) < ratioR2 (K := K) d
    unfold ratioR2
    exact div_pos (mul_pos (ofNat_pos (by decide : 0 < 5)) (ofNat_pos (by omega : 0 < d - 3)))
      (ofNat_pos (by omega : 0 < d + 1))
  have hR2ne : R2 ≠ (0 : K) := ne_of_gt hR2pos
  have hR2p15_pos : (0 : K) < R2 + ofNat K 15 := of_add_pos hR2pos h15pos
  have hR2p15_ne : R2 + ofNat K 15 ≠ (0 : K) := ne_of_gt hR2p15_pos
  have hRm52_nn : (0 : K) ≤ R - ofNat K 5 / ofNat K 2 :=
    le_of_lt (sub_pos.mpr (five_halves_lt_ratioR hd))
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h5eq : ofNat K 5 = ofNat K 3 + ofNat K 2 := by rw [← ofNat_add]
  have h15eq : ofNat K 15 = ofNat K 3 * ofNat K 5 := by rw [← ofNat_mul]
  by_cases hcase : ofNat K 15 * p0 ≤ R2 * p2
  · have hq_nn : (0 : K) ≤ p2 - (ofNat K 15 / R2) * p0 := by
      have h := (div_le_iff hR2pos).mpr (by rw [mul_comm p2 R2]; exact hcase)
      rw [← div_mul_eq_mul_div] at h
      exact sub_nonneg.mpr h
    let q : K := p2 - (ofNat K 15 / R2) * p0
    have hp2_eq : p2 = (ofNat K 15 / R2) * p0 + q := by grind
    have hlow_cap : ((R + ofNat K 5) / ofNat K 2) * p0 +
        ((R - R2) / ofNat K 2) * p2 -
        (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * p0) ≤ R * δ :=
      le_trans (of_sub_le_sub_left _ (mul_le_mul_of_nonneg_left hcap1 hRm52_nn)) htrans
    have halg : ((R + ofNat K 5) / ofNat K 2) * p0 +
        ((R - R2) / ofNat K 2) * ((ofNat K 15 / R2) * p0 + q) -
        (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * p0) =
        transportC3 (K := K) d * (((R2 + ofNat K 15) / R2) * p0) +
        ((R - R2) / ofNat K 2) * q := by
      unfold transportC3
      change ((R + ofNat K 5) / ofNat K 2) * p0 +
        ((R - R2) / ofNat K 2) * ((ofNat K 15 / R2) * p0 + q) -
        (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * p0) =
        (ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
          (((R2 + ofNat K 15) / R2) * p0) +
        ((R - R2) / ofNat K 2) * q
      apply of_mul_left_cancel (mul_ne_zero h2ne hR2ne)
      have hterm1 : ofNat K 2 * R2 *
          ((ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
            (((R2 + ofNat K 15) / R2) * p0)) =
          ofNat K 3 * R * (ofNat K 5 - R2) * p0 := by
        have h1 : (ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
            ((R2 + ofNat K 15) / R2) =
            ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * R2) := by
          rw [div_mul_div _ _ _ _ (mul_ne_zero h2ne hR2p15_ne) hR2ne]
          rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hR2p15_ne) hR2ne) (mul_ne_zero h2ne hR2ne)]
          grind
        have h2 : ofNat K 2 * R2 *
            ((ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
              (((R2 + ofNat K 15) / R2) * p0)) =
            (ofNat K 2 * R2 * ((ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
              ((R2 + ofNat K 15) / R2))) * p0 := by grind
        rw [h2, h1, of_mul_div_cancel_left (mul_ne_zero h2ne hR2ne)]
      have hl1 : ofNat K 2 * R2 * (((R + ofNat K 5) / ofNat K 2) * p0) =
          R2 * (R + ofNat K 5) * p0 := by
        have : ofNat K 2 * R2 * (((R + ofNat K 5) / ofNat K 2) * p0) =
            R2 * (ofNat K 2 * ((R + ofNat K 5) / ofNat K 2)) * p0 := by grind
        rw [this, of_mul_div_cancel_left h2ne]
      have hl2 : ofNat K 2 * R2 * (((R - R2) / ofNat K 2) * ((ofNat K 15 / R2) * p0 + q)) =
          (R - R2) * (ofNat K 15 * p0 + R2 * q) := by
        have h1 : ofNat K 2 * R2 * (((R - R2) / ofNat K 2) * ((ofNat K 15 / R2) * p0 + q)) =
            (ofNat K 2 * ((R - R2) / ofNat K 2)) * (R2 * ((ofNat K 15 / R2) * p0 + q)) := by grind
        rw [h1, of_mul_div_cancel_left h2ne, left_distrib, ← mul_assoc, of_mul_div_cancel_left hR2ne]
      have hl3 : ofNat K 2 * R2 * ((R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * p0)) =
          R2 * (ofNat K 2 * R - ofNat K 5) * (ofNat K 2 * p0) := by
        have h1 : ofNat K 2 * R2 * ((R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * p0)) =
            R2 * (ofNat K 2 * (R - ofNat K 5 / ofNat K 2)) * (ofNat K 2 * p0) := by grind
        rw [h1, mul_sub, of_mul_div_cancel_left h2ne]
      have hr2 : ofNat K 2 * R2 * (((R - R2) / ofNat K 2) * q) = R2 * (R - R2) * q := by
        have : ofNat K 2 * R2 * (((R - R2) / ofNat K 2) * q) =
            R2 * (ofNat K 2 * ((R - R2) / ofNat K 2)) * q := by grind
        rw [this, of_mul_div_cancel_left h2ne]
      rw [mul_sub (ofNat K 2 * R2), left_distrib (ofNat K 2 * R2), left_distrib (ofNat K 2 * R2), hterm1, hl1, hl2, hl3, hr2, h15eq, h5eq, h3eq, h2eq]
      grind
    rw [hp2_eq] at hlow_cap
    rw [halg] at hlow_cap
    have hcoeff_nn : (0 : K) ≤ ((R2 + ofNat K 15) / R2) * p0 :=
      of_mul_nonneg (div_nonneg (le_of_lt hR2p15_pos) hR2pos) hp0
    have hbound := add_le_add
      (mul_le_mul_of_nonneg_right hc3 hcoeff_nn)
      (mul_le_mul_of_nonneg_right hc2 hq_nn)
    have hsum_eq : p0 + p2 = ((R2 + ofNat K 15) / R2) * p0 + q := by
      rw [hp2_eq, add_div, div_self hR2ne, right_distrib, one_mul']
      grind
    rw [hsum_eq, left_distrib]
    exact le_trans hbound hlow_cap
  · have hle : R2 * p2 ≤ ofNat K 15 * p0 := le_of_lt (lt_of_not_le hcase)
    have hq_nn : (0 : K) ≤ p0 - (R2 / ofNat K 15) * p2 := by
      have h := (div_le_iff h15pos).mpr (by rw [mul_comm p0 (ofNat K 15)]; exact hle)
      rw [← div_mul_eq_mul_div] at h
      exact sub_nonneg.mpr h
    let q : K := p0 - (R2 / ofNat K 15) * p2
    have hp0_eq : p0 = (R2 / ofNat K 15) * p2 + q := by grind
    have hlow_cap : ((R + ofNat K 5) / ofNat K 2) * p0 +
        ((R - R2) / ofNat K 2) * p2 -
        (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * R2 * p2 / ofNat K 15) ≤ R * δ :=
      le_trans (of_sub_le_sub_left _ (mul_le_mul_of_nonneg_left hcap2 hRm52_nn)) htrans
    have halg : ((R + ofNat K 5) / ofNat K 2) * ((R2 / ofNat K 15) * p2 + q) +
        ((R - R2) / ofNat K 2) * p2 -
        (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * R2 * p2 / ofNat K 15) =
        transportC3 (K := K) d * (((R2 + ofNat K 15) / ofNat K 15) * p2) +
        ((R + ofNat K 5) / ofNat K 2) * q := by
      unfold transportC3
      change ((R + ofNat K 5) / ofNat K 2) * ((R2 / ofNat K 15) * p2 + q) +
        ((R - R2) / ofNat K 2) * p2 -
        (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * R2 * p2 / ofNat K 15) =
        (ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
          (((R2 + ofNat K 15) / ofNat K 15) * p2) +
        ((R + ofNat K 5) / ofNat K 2) * q
      apply of_mul_left_cancel (mul_ne_zero h2ne h15ne)
      have hterm1 : ofNat K 2 * ofNat K 15 *
          ((ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
            (((R2 + ofNat K 15) / ofNat K 15) * p2)) =
          ofNat K 3 * R * (ofNat K 5 - R2) * p2 := by
        have h1 : (ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
            ((R2 + ofNat K 15) / ofNat K 15) =
            ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * ofNat K 15) := by
          rw [div_mul_div _ _ _ _ (mul_ne_zero h2ne hR2p15_ne) h15ne]
          rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hR2p15_ne) h15ne) (mul_ne_zero h2ne h15ne)]
          grind
        have h2 : ofNat K 2 * ofNat K 15 *
            ((ofNat K 3 * R * (ofNat K 5 - R2) / (ofNat K 2 * (R2 + ofNat K 15))) *
              (((R2 + ofNat K 15) / ofNat K 15) * p2)) =
            (ofNat K 2 * ofNat K 15 * ((ofNat K 3 * R * (ofNat K 5 - R2) /
              (ofNat K 2 * (R2 + ofNat K 15))) * ((R2 + ofNat K 15) / ofNat K 15))) * p2 := by
          grind
        rw [h2, h1, of_mul_div_cancel_left (mul_ne_zero h2ne h15ne)]
      have hl1 : ofNat K 2 * ofNat K 15 * (((R + ofNat K 5) / ofNat K 2) * ((R2 / ofNat K 15) * p2 + q)) =
          (R + ofNat K 5) * (R2 * p2 + ofNat K 15 * q) := by
        have h1 : ofNat K 2 * ofNat K 15 * (((R + ofNat K 5) / ofNat K 2) * ((R2 / ofNat K 15) * p2 + q)) =
            (ofNat K 2 * ((R + ofNat K 5) / ofNat K 2)) * (ofNat K 15 * ((R2 / ofNat K 15) * p2 + q)) := by
          grind
        rw [h1, of_mul_div_cancel_left h2ne, left_distrib, ← mul_assoc, of_mul_div_cancel_left h15ne]
      have hl2 : ofNat K 2 * ofNat K 15 * (((R - R2) / ofNat K 2) * p2) =
          ofNat K 15 * (R - R2) * p2 := by
        have : ofNat K 2 * ofNat K 15 * (((R - R2) / ofNat K 2) * p2) =
            ofNat K 15 * (ofNat K 2 * ((R - R2) / ofNat K 2)) * p2 := by grind
        rw [this, of_mul_div_cancel_left h2ne]
      have hl3 : ofNat K 2 * ofNat K 15 *
          ((R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * R2 * p2 / ofNat K 15)) =
          (ofNat K 2 * R - ofNat K 5) * (ofNat K 2 * R2 * p2) := by
        have h1 : ofNat K 2 * ofNat K 15 *
            ((R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * R2 * p2 / ofNat K 15)) =
            (ofNat K 2 * (R - ofNat K 5 / ofNat K 2)) *
              (ofNat K 15 * (ofNat K 2 * R2 * p2 / ofNat K 15)) := by grind
        rw [h1, mul_sub, of_mul_div_cancel_left h2ne, of_mul_div_cancel_left h15ne]
      have hr2 : ofNat K 2 * ofNat K 15 * (((R + ofNat K 5) / ofNat K 2) * q) =
          ofNat K 15 * (R + ofNat K 5) * q := by
        have : ofNat K 2 * ofNat K 15 * (((R + ofNat K 5) / ofNat K 2) * q) =
            ofNat K 15 * (ofNat K 2 * ((R + ofNat K 5) / ofNat K 2)) * q := by grind
        rw [this, of_mul_div_cancel_left h2ne]
      rw [mul_sub (ofNat K 2 * ofNat K 15), left_distrib (ofNat K 2 * ofNat K 15), left_distrib (ofNat K 2 * ofNat K 15), hterm1, hl1, hl2, hl3, hr2, h15eq, h5eq, h3eq, h2eq]
      grind
    rw [hp0_eq] at hlow_cap
    rw [halg] at hlow_cap
    have hcoeff_nn : (0 : K) ≤ ((R2 + ofNat K 15) / ofNat K 15) * p2 :=
      of_mul_nonneg (div_nonneg (le_of_lt hR2p15_pos) h15pos) hp2
    have hbound := add_le_add
      (mul_le_mul_of_nonneg_right hc3 hcoeff_nn)
      (mul_le_mul_of_nonneg_right hc1 hq_nn)
    have hsum_eq : p0 + p2 = ((R2 + ofNat K 15) / ofNat K 15) * p2 + q := by
      rw [hp0_eq, add_div, div_self h15ne, right_distrib, one_mul']
      grind
    rw [hsum_eq, left_distrib]
    exact le_trans hbound hlow_cap

/-- **Lemma 1 (`d ≥ 6` symbolic constant bound `6 R / c_d ≤ 8 d`)**:
For EVERY `d ≥ 6`, each of the three branches of `c_d` satisfies `6 R ≤ 8 d · branch`,
so `6 (p_0 + p_2) ≤ 8 d · δ = C_d δ`. -/
theorem d_ge_6_constant_bound {d : Nat} (hd : 6 ≤ d) :
    ofNat K 6 * ratioR (K := K) d ≤ ofNat K (8 * d) * ((ratioR (K := K) d + ofNat K 5) / ofNat K 2) ∧
    ofNat K 6 * ratioR (K := K) d ≤ ofNat K (8 * d) * ((ratioR (K := K) d - ratioR2 (K := K) d) / ofNat K 2) ∧
    ofNat K 6 * ratioR (K := K) d ≤ ofNat K (8 * d) * transportC3 (K := K) d := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega : 0 < d)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega : 0 < d + 1)
  have hdm2_pos : (0 : K) < ofNat K (d - 2) := ofNat_pos (by omega : 0 < d - 2)
  have hdm3_pos : (0 : K) < ofNat K (d - 3) := ofNat_pos (by omega : 0 < d - 3)
  have hRpos : (0 : K) < ratioR (K := K) d := by
    unfold ratioR
    exact div_pos (mul_pos (mul_pos (ofNat_pos (by decide : 0 < 10)) hdm2_pos) hdm3_pos)
      (mul_pos hd_pos hdp1_pos)
  have h8div2 : ofNat K (8 * d) / ofNat K 2 = ofNat K (4 * d) :=
    (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul]; congr 1; omega)
  refine ⟨?_, ?_, ?_⟩
  · have h4d : ofNat K (8 * d) * ((ratioR (K := K) d + ofNat K 5) / ofNat K 2) =
        ofNat K (4 * d) * (ratioR (K := K) d + ofNat K 5) := by
      rw [mul_div_assoc, ← div_mul_eq_mul_div, h8div2]
    rw [h4d, left_distrib]
    have h6le : ofNat K 6 ≤ ofNat K (4 * d) := ofNat_le_ofNat (by omega : 6 ≤ 4 * d)
    have h1 := mul_le_mul_of_nonneg_right h6le (le_of_lt hRpos)
    have h2 := add_le_add_left (ofNat K (4 * d) * ratioR (K := K) d)
      (of_mul_nonneg (ofNat_nonneg (4 * d)) (ofNat_nonneg 5))
    rw [add_zero] at h2
    exact le_trans h1 h2
  · have h4d : ofNat K (8 * d) * ((ratioR (K := K) d - ratioR2 (K := K) d) / ofNat K 2) =
        ofNat K (4 * d) * (ratioR (K := K) d - ratioR2 (K := K) d) := by
      rw [mul_div_assoc, ← div_mul_eq_mul_div, h8div2]
    rw [h4d, ratioR_sub_ratioR2 (by omega : 4 ≤ d)]
    unfold ratioR
    have hden_pos : (0 : K) < ofNat K d * ofNat K (d + 1) := mul_pos hd_pos hdp1_pos
    rw [mul_div_assoc, mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hden_pos
    have hl : ofNat K 6 * (ofNat K 10 * ofNat K (d - 2) * ofNat K (d - 3)) =
        ofNat K (20 * (d - 3)) * ofNat K (3 * (d - 2)) := by
      simp only [← ofNat_mul]; congr 1; grind
    have hr : ofNat K (4 * d) * (ofNat K 5 * ofNat K (d - 3) * ofNat K (d - 4)) =
        ofNat K (20 * (d - 3)) * ofNat K (d * (d - 4)) := by
      simp only [← ofNat_mul]; congr 1; grind
    rw [hl, hr]
    apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg _)
    apply ofNat_le_ofNat
    have h1 : d = (d - 6) + 6 := by omega
    have h2 : d - 2 = (d - 6) + 4 := by omega
    have h3 : d - 4 = (d - 6) + 2 := by omega
    rw [h2, h3]
    calc 3 * ((d - 6) + 4) = 3 * (d - 6) + 12 := by omega
      _ ≤ ((d - 6) + 6) * ((d - 6) + 2) := by
        have : ((d - 6) + 6) * ((d - 6) + 2) = (d - 6) * (d - 6) + 8 * (d - 6) + 12 := by grind
        omega
      _ = d * ((d - 6) + 2) := by rw [← h1]
  · unfold transportC3
    have hratio : ofNat K (8 * d) *
        (ofNat K 3 * ratioR (K := K) d * (ofNat K 5 - ratioR2 (K := K) d) /
          (ofNat K 2 * (ratioR2 (K := K) d + ofNat K 15))) =
        ofNat K 12 * ratioR (K := K) d := by
      have h5sub_pos : (0 : K) < ofNat K 5 - ratioR2 (K := K) d := by
        rw [five_sub_ratioR2 (by omega : 3 ≤ d)]
        exact div_pos (ofNat_pos (by decide : 0 < 20)) hdp1_pos
      have hR2p15_pos : (0 : K) < ratioR2 (K := K) d + ofNat K 15 := by
        unfold ratioR2
        exact of_add_pos (div_pos (mul_pos (ofNat_pos (by decide : 0 < 5)) hdm3_pos) hdp1_pos)
          (ofNat_pos (by decide : 0 < 15))
      have hiden : ratioR2 (K := K) d + ofNat K 15 =
          ofNat K d * (ofNat K 5 - ratioR2 (K := K) d) :=
        (of_div_eq_iff (ne_of_gt h5sub_pos)).mp (ratioR2_add_15_div_5_sub (K := K) hd)
      rw [mul_div_assoc, of_div_eq_iff (ne_of_gt (mul_pos h2pos hR2p15_pos)), hiden]
      have h8d : ofNat K (8 * d) = ofNat K 8 * ofNat K d := by rw [ofNat_mul]
      have h24a : ofNat K 8 * ofNat K 3 = ofNat K 24 := by rw [← ofNat_mul]
      have h24b : ofNat K 12 * ofNat K 2 = ofNat K 24 := by rw [← ofNat_mul]
      rw [h8d]; grind
    rw [hratio]
    have h12 : ofNat K 12 = ofNat K 6 + ofNat K 6 := by rw [← ofNat_add]
    rw [h12, right_distrib]
    have h := add_le_add_left (ofNat K 6 * ratioR (K := K) d)
      (of_mul_nonneg (ofNat_nonneg 6) (le_of_lt hRpos))
    rwa [add_zero] at h

/-- **Universal `d ≥ 5` skew-SVD simple-wedge overlap assembly (Lemma 1, `d ≥ 5`)**:
From `λ ≥ 1 - 2 p_2`, `p_0 ≥ λ² p0_u` (with `p0_u ≥ 0`), `ov ≥ 0`, `ov ≥ λ (1 - 3 p0_u)`,
and `6 (p_0 + p_2) ≤ C δ`, we conclude `ov ≥ 1 - C δ`. -/
theorem skew_svd_simple_wedge_overlap {lam p0 p2 p0u ov C δ : K}
    (hp0 : (0 : K) ≤ p0) (hp2 : (0 : K) ≤ p2) (hp0u : (0 : K) ≤ p0u) (hov_nn : (0 : K) ≤ ov)
    (hlam : (1 : K) - ofNat K 2 * p2 ≤ lam)
    (hp0_ge : lam * lam * p0u ≤ p0)
    (hov_ge : lam * ((1 : K) - ofNat K 3 * p0u) ≤ ov)
    (hC : ofNat K 6 * (p0 + p2) ≤ C * δ) :
    (1 : K) - C * δ ≤ ov := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h1 : (1 : K) - ofNat K 6 * (p0 + p2) ≤ ov := by
    by_cases hhalf : (1 : K) / ofNat K 2 ≤ lam
    · have h2lam : (1 : K) ≤ ofNat K 2 * lam := by
        have h := mul_le_mul_of_nonneg_left hhalf (le_of_lt h2pos)
        rwa [of_mul_div_cancel_left h2ne] at h
      have hlam_nn : (0 : K) ≤ lam := le_trans (div_nonneg zero_le_one h2pos) hhalf
      have h3le6 : ofNat K 3 * lam * p0u ≤ ofNat K 6 * p0 := by
        have h1' : ofNat K 3 * lam * p0u ≤ ofNat K 3 * lam * p0u * (ofNat K 2 * lam) := by
          have h := mul_le_mul_of_nonneg_left h2lam
            (of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 3) hlam_nn) hp0u)
          rwa [mul_one] at h
        have h6eq : ofNat K 3 * ofNat K 2 = ofNat K 6 := by rw [← ofNat_mul]
        have heq : ofNat K 3 * lam * p0u * (ofNat K 2 * lam) =
            ofNat K 6 * (lam * lam * p0u) := by
          have : ofNat K 3 * lam * p0u * (ofNat K 2 * lam) =
              (ofNat K 3 * ofNat K 2) * (lam * lam * p0u) := by grind
          rw [this, h6eq]
        rw [heq] at h1'
        exact le_trans h1' (mul_le_mul_of_nonneg_left hp0_ge (ofNat_nonneg 6))
      have hexp : lam * ((1 : K) - ofNat K 3 * p0u) = lam - ofNat K 3 * lam * p0u := by grind
      rw [hexp] at hov_ge
      have h2le6 : ofNat K 2 * p2 ≤ ofNat K 6 * p2 :=
        mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by decide : 2 ≤ 6)) hp2
      have hchain : (1 : K) - ofNat K 6 * (p0 + p2) ≤ lam - ofNat K 3 * lam * p0u := by
        have hsub1 : (1 : K) - ofNat K 6 * p2 ≤ lam :=
          le_trans (of_sub_le_sub_left (1 : K) h2le6) hlam
        have hsub2 := of_sub_le_sub hsub1 h3le6
        have heq : (1 : K) - ofNat K 6 * p2 - ofNat K 6 * p0 = (1 : K) - ofNat K 6 * (p0 + p2) := by
          grind
        rwa [heq] at hsub2
      exact le_trans hchain hov_ge
    · have hlt : lam < (1 : K) / ofNat K 2 := lt_of_not_le hhalf
      have h12p2 : (1 : K) - ofNat K 2 * p2 < (1 : K) / ofNat K 2 := lt_of_le_of_lt hlam hlt
      have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
      have hp2_gt : (1 : K) / ofNat K 4 < p2 := by
        rw [div_lt_iff h4pos]
        have h2mul := mul_lt_mul_of_pos_left h12p2 h2pos
        rw [mul_sub, mul_one, of_mul_div_cancel_left h2ne] at h2mul
        have h4eq : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
        have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
        have h4p2 : ofNat K 2 * (ofNat K 2 * p2) = ofNat K 4 * p2 := by rw [← mul_assoc, h4eq]
        rw [h4p2] at h2mul
        have hgt1 : (1 : K) < ofNat K 4 * p2 := by
          rw [h2eq] at h2mul
          have hadd := add_lt_add_right (ofNat K 4 * p2) h2mul
          have hl : (1 : K) + (1 : K) - ofNat K 4 * p2 + ofNat K 4 * p2 = (1 : K) + (1 : K) := by
            grind
          rw [hl] at hadd
          have hsub := add_lt_add_left (-(1 : K)) hadd
          have hl2 : -(1 : K) + ((1 : K) + (1 : K)) = (1 : K) := by grind
          have hr2 : -(1 : K) + ((1 : K) + ofNat K 4 * p2) = ofNat K 4 * p2 := by grind
          rwa [hl2, hr2] at hsub
        rwa [mul_comm] at hgt1
      have h6p2 : ofNat K 6 / ofNat K 4 < ofNat K 6 * p2 := by
        have h := mul_lt_mul_of_pos_left hp2_gt (ofNat_pos (by decide : 0 < 6))
        rwa [mul_div_assoc, mul_one] at h
      have h1lt : (1 : K) < ofNat K 6 / ofNat K 4 := by
        rw [lt_div_iff h4pos, one_mul']
        exact ofNat_lt_ofNat (by decide : 4 < 6)
      have hneg : (1 : K) - ofNat K 6 * (p0 + p2) < (0 : K) := by
        have h6ge : ofNat K 6 * p2 ≤ ofNat K 6 * (p0 + p2) := by
          rw [left_distrib]
          have h := add_le_add_right (ofNat K 6 * p2) (of_mul_nonneg (ofNat_nonneg 6) hp0)
          rwa [zero_add'] at h
        have hlt1 := lt_of_lt_of_le (lt_trans h1lt h6p2) h6ge
        have h1 := add_lt_add_right (-(ofNat K 6 * (p0 + p2))) hlt1
        simpa [sub_eq_add_neg, add_neg_cancel'] using h1
      exact le_trans (le_of_lt hneg) hov_nn
  exact le_trans (of_sub_le_sub_left (1 : K) hC) h1

/-! ### 6. Section 3: Tilted Test Completing-the-Square & Quantitative Strong-Converse Bound -/

/-- **Tilted test completing-the-square inequality (§3)**:
For any `t, L, s_ε : K` (with `s_ε = √ε`), `-s_ε² + 2 t L s_ε ≤ t² L²`. -/
theorem tilted_test_complete_square (t L sEps : K) :
    -(sEps * sEps) + ofNat K 2 * t * L * sEps ≤ t * t * (L * L) := by
  have hsq : (0 : K) ≤ (sEps - t * L) * (sEps - t * L) := sq_nonneg _
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hdiff : t * t * (L * L) - (-(sEps * sEps) + ofNat K 2 * t * L * sEps) =
      (sEps - t * L) * (sEps - t * L) := by
    rw [h2eq]; grind
  exact (sub_nonneg).mp (by rw [hdiff]; exact hsq)

/-- **Theorem 1 quantitative cost-excess optimization (§3)**:
For `C > 0`, `L² ≤ 4 C`, and witness gap `D`, choosing the optimal tilt `t = D / (4 C)` yields
`2 t D - t² L² ≥ D² / (4 C)` (the exact numerator of `D(ρ)² / (4 C ln 2)`). -/
theorem quantitative_cost_excess_opt {C L2 D : K} (hC : (0 : K) < C)
    (hL2 : L2 ≤ ofNat K 4 * C) :
    D * D / (ofNat K 4 * C) ≤
      ofNat K 2 * (D / (ofNat K 4 * C)) * D -
      (D / (ofNat K 4 * C)) * (D / (ofNat K 4 * C)) * L2 := by
  let t : K := D / (ofNat K 4 * C)
  have h4C_pos : (0 : K) < ofNat K 4 * C := mul_pos (ofNat_pos (by decide : 0 < 4)) hC
  have h4C_ne : ofNat K 4 * C ≠ (0 : K) := ne_of_gt h4C_pos
  have hL : t * t * L2 ≤ t * t * (ofNat K 4 * C) := mul_le_mul_of_nonneg_left hL2 (sq_nonneg t)
  have hsub := of_sub_le_sub_left (ofNat K 2 * t * D) hL
  have heq : ofNat K 2 * t * D - t * t * (ofNat K 4 * C) = D * D / (ofNat K 4 * C) := by
    apply of_mul_left_cancel h4C_ne
    rw [mul_sub, of_mul_div_cancel_left h4C_ne]
    have ht : ofNat K 4 * C * t = D := of_mul_div_cancel_left h4C_ne
    have ha : ofNat K 4 * C * (ofNat K 2 * t * D) = ofNat K 2 * (D * D) := by
      have : ofNat K 4 * C * (ofNat K 2 * t * D) =
          ofNat K 2 * ((ofNat K 4 * C * t) * D) := by grind
      rw [this, ht]
    have hb : ofNat K 4 * C * (t * t * (ofNat K 4 * C)) = D * D := by
      have : ofNat K 4 * C * (t * t * (ofNat K 4 * C)) =
          (ofNat K 4 * C * t) * (ofNat K 4 * C * t) := by grind
      rw [this, ht]
    rw [ha, hb]
    have h2 : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    rw [h2]; grind
  rwa [heq] at hsub

/-- **Scope example (`d = 4` Hodge family `ρ_p = p |u⟩⟨u| + (1 - p) I / 6`)**:
1. At the exact threshold `p = 2/5`, the `u`-weight is `1/2`, each of the 5 orthogonal
   weights is `1/10`, and the witness `2 (u-weight) - 1` vanishes.
2. For every `p`, the witness `2 (p + (1 - p)/6) - 1` and the trace distance
   `‖ρ_p - ρ_{2/5}‖₁` (for `p ≥ 2/5`) both equal `(5 p - 2) / 3`. -/
theorem d4_hodge_scope_example (p : K) :
    ((ofNat K 2 / ofNat K 5 + ((1 : K) - ofNat K 2 / ofNat K 5) / ofNat K 6) = (1 : K) / ofNat K 2 ∧
     ((1 : K) - ofNat K 2 / ofNat K 5) / ofNat K 6 = (1 : K) / ofNat K 10) ∧
    (ofNat K 2 * (p + ((1 : K) - p) / ofNat K 6) - (1 : K) = (ofNat K 5 * p - ofNat K 2) / ofNat K 3 ∧
     ((p + ((1 : K) - p) / ofNat K 6) - (1 : K) / ofNat K 2) +
       ofNat K 5 * ((1 : K) / ofNat K 10 - ((1 : K) - p) / ofNat K 6) =
       (ofNat K 5 * p - ofNat K 2) / ofNat K 3) := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 3))
  have h5ne : ofNat K 5 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 5))
  have h6ne : ofNat K 6 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 6))
  have h10ne : ofNat K 10 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 10))
  have h30ne : ofNat K 30 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 30))
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h5eq : ofNat K 5 = ofNat K 3 + ofNat K 2 := by rw [← ofNat_add]
  have h6eq : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h10eq : ofNat K 10 = ofNat K 5 + ofNat K 5 := by rw [← ofNat_add]
  have h30eq : ofNat K 30 = ofNat K 5 * ofNat K 6 := by rw [← ofNat_mul]
  have h30_2 : ofNat K 30 / ofNat K 2 = ofNat K 15 := (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
  have h30_3 : ofNat K 30 / ofNat K 3 = ofNat K 10 := (of_div_eq_iff h3ne).mpr (by rw [← ofNat_mul])
  have h30_6 : ofNat K 30 / ofNat K 6 = ofNat K 5 := (of_div_eq_iff h6ne).mpr (by rw [← ofNat_mul])
  have h30_10 : ofNat K 30 / ofNat K 10 = ofNat K 3 := (of_div_eq_iff h10ne).mpr (by rw [← ofNat_mul])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply of_mul_left_cancel h30ne
    rw [left_distrib, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_one, h30_2]
    have h1 : ofNat K 30 * ofNat K 2 / ofNat K 5 = ofNat K 12 :=
      (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
    have h2 : ofNat K 30 * ((1 : K) - ofNat K 2 / ofNat K 5) / ofNat K 6 = ofNat K 3 := by
      rw [mul_sub, mul_one, mul_div_assoc, h1]
      have : ofNat K 30 - ofNat K 12 = ofNat K 18 := by
        have h : ofNat K 30 = ofNat K 18 + ofNat K 12 := by rw [← ofNat_add]
        rw [h]; grind
      rw [this]; exact (of_div_eq_iff h6ne).mpr (by rw [← ofNat_mul])
    rw [h1, h2, ← ofNat_add]
  · apply of_mul_left_cancel h30ne
    rw [mul_div_assoc, mul_div_assoc, mul_one, h30_10]
    have h1 : ofNat K 30 * ofNat K 2 / ofNat K 5 = ofNat K 12 :=
      (of_div_eq_iff h5ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
    rw [mul_sub, mul_one, mul_div_assoc, h1]
    have : ofNat K 30 - ofNat K 12 = ofNat K 18 := by
      have h : ofNat K 30 = ofNat K 18 + ofNat K 12 := by rw [← ofNat_add]
      rw [h]; grind
    rw [this]; exact (of_div_eq_iff h6ne).mpr (by rw [← ofNat_mul])
  · apply of_mul_left_cancel h6ne
    have h63 : ofNat K 6 / ofNat K 3 = ofNat K 2 := (of_div_eq_iff h3ne).mpr (by rw [← ofNat_mul])
    rw [mul_sub, mul_one, mul_div_assoc, ← div_mul_eq_mul_div, h63]
    have hl : ofNat K 6 * (ofNat K 2 * (p + ((1 : K) - p) / ofNat K 6)) =
        ofNat K 2 * (ofNat K 6 * p + ((1 : K) - p)) := by
      have : ofNat K 6 * (ofNat K 2 * (p + ((1 : K) - p) / ofNat K 6)) =
          ofNat K 2 * (ofNat K 6 * (p + ((1 : K) - p) / ofNat K 6)) := by grind
      rw [this, left_distrib, of_mul_div_cancel_left h6ne]
    rw [hl, h6eq, h5eq, h3eq, h2eq]; grind
  · apply of_mul_left_cancel h30ne
    have h1 : ofNat K 30 * (((1 : K) - p) / ofNat K 6) = ofNat K 5 * ((1 : K) - p) := by
      rw [mul_div_assoc, ← div_mul_eq_mul_div, h30_6]
    have h1b : ofNat K 30 * ((1 : K) / ofNat K 2) = ofNat K 15 := by
      rw [mul_div_assoc, mul_one, h30_2]
    have h2 : ofNat K 30 * (ofNat K 5 * ((1 : K) / ofNat K 10)) = ofNat K 15 := by
      rw [← mul_assoc, mul_div_assoc, mul_one]
      exact (of_div_eq_iff h10ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
    have h3 : ofNat K 30 * (ofNat K 5 * (((1 : K) - p) / ofNat K 6)) =
        ofNat K 25 * ((1 : K) - p) := by
      rw [← mul_assoc, mul_div_assoc, ← div_mul_eq_mul_div]
      have h150_6 : ofNat K 30 * ofNat K 5 / ofNat K 6 = ofNat K 25 :=
        (of_div_eq_iff h6ne).mpr (by rw [← ofNat_mul, ← ofNat_mul])
      rw [h150_6]
    have h4 : ofNat K 30 * ((ofNat K 5 * p - ofNat K 2) / ofNat K 3) =
        ofNat K 10 * (ofNat K 5 * p - ofNat K 2) := by
      rw [mul_div_assoc, ← div_mul_eq_mul_div, h30_3]
    rw [left_distrib (ofNat K 30), mul_sub (ofNat K 30), left_distrib (ofNat K 30),
        mul_sub (ofNat K 5), mul_sub (ofNat K 30), h1, h1b, h2, h3, h4]
    have h15eq : ofNat K 15 = ofNat K 10 + ofNat K 5 := by rw [← ofNat_add]
    have h25eq : ofNat K 25 = ofNat K 15 + ofNat K 10 := by rw [← ofNat_add]
    rw [h25eq, h15eq, h30eq, h10eq, h6eq, h5eq, h3eq, h2eq]
    grind

end OrderedFieldCore

end AntisymExactCost
