import AntisymExactCost.RatBasic
import AntisymExactCost.CoherentTypeCorrection

/-!
# Optimal One-Copy Qubit Extraction and Formation at the Isotropic and Werner Separability Thresholds (v1.8.0)

This module formalizes the core algebraic, compressed-branch, completeness, threshold-constant,
and fixed-copy leading-coefficient theorems of
*Optimal One-Copy Qubit Extraction and Formation at the Isotropic and Werner Separability Thresholds*
(`papers/antisymmetric-ququart-exact-cost/symmetry-threshold-cost/symmetry-threshold-cost.tex`,
v1.8.0):

1. **Optimal One-Copy Qubit Extraction (Theorem 1 / §1)**:
   - Isotropic compressed-branch raw concurrence `2 (b/d · t - a)_+ ≤ t p_* c_*` and
     normalized concurrence `2 (b/d · t - a)_+ / (4 a + 2 (b/d) t) ≤ c_*` for all `t ∈ [0, 1]`.
   - Werner determinant-balance lower bound `(a - b)² ≤ (a - b k²)(a - b l²)` for `k, l ∈ [0, 1]`,
     raw concurrence `2 (b t - z)_+ ≤ t p_* c_*`, and normalized concurrence
     `(b t - z)_+ / (a + z) ≤ (2 b - a)_+ / (2 a - b) = c_* / 2`.
   - Convexity chord inequality `W(c) ≤ (c / c_*) W(c_*)` for `0 ≤ c ≤ c_*`, branch value bound
     `p W(c) ≤ h t p_* W(c_*)`, completeness summation `≤ (d/2) p_* W(c_*)`, and exact
     one-way LOCC attainment across all `d (d - 1) / 2` coordinate two-planes.
2. **Sharp Isotropic Cost Order at the Separability Boundary (§2 & Eq. (1))**:
   - Exact threshold constants for all `d ≥ 2`: normalization `d² a + b = 1`, total success
     probability `(d/2) p_* = 3 / (d + 1)`, concurrence slope `d (d + 1) / (3 (d - 1))`,
     operational lower coefficient `d² (d + 1) / (12 (d - 1)²)`, one-copy upper coefficient
     `d² / (4 (d - 1))`, and exact ratio `(d + 1) / (3 (d - 1))`.
3. **Exact Fixed-Copy Leading Coefficient Before Regularization (Theorem 2 / §3)**:
   - Exact isotropic fixed-copy coefficient `d² / (4 (d - 1))` from `v² = n (d - 1) / d²` and `x = n ε`.
   - Exact Werner fixed-copy coefficient `1` from `v² = n` and `x = 2 n ε`.
   - Exact Werner seed antisymmetric-weight excess `√(u (1 - u))`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingSymmetryThresholdCost {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section SymmetryThresholdCore

variable {K : Type} [OrderedField K]

private theorem ofNat_two_eq'' : ofNat K 2 = (1 : K) + (1 : K) := by
  have : ofNat K (1 + 1) = ofNat K 1 + ofNat K 1 := ofNat_add 1 1
  rw [ofNat_one] at this; exact this

private theorem ofNat_three_eq : ofNat K 3 = (1 : K) + (1 : K) + (1 : K) := by
  have : ofNat K (2 + 1) = ofNat K 2 + ofNat K 1 := ofNat_add 2 1
  rw [ofNat_two_eq'', ofNat_one] at this; exact this

private theorem ofNat_four_eq'' : ofNat K 4 = (1 : K) + (1 : K) + (1 : K) + (1 : K) := by
  have : ofNat K (2 + 2) = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
  rw [ofNat_two_eq''] at this; grind

private theorem ofNat_twelve_eq : ofNat K 12 = ofNat K 4 * ofNat K 3 := by
  rw [← ofNat_mul]

/-- Positive part `x_+ = max(0, x)` in an arbitrary `OrderedField K`. -/
noncomputable def posPart (x : K) : K :=
  @ite K ((0 : K) ≤ x) (Classical.propDecidable _) x (0 : K)

theorem posPart_of_nonneg {x : K} (hx : (0 : K) ≤ x) : posPart x = x := by
  unfold posPart; exact if_pos hx

theorem posPart_of_nonpos {x : K} (hx : x ≤ (0 : K)) : posPart x = (0 : K) := by
  unfold posPart
  by_cases h : (0 : K) ≤ x
  · rw [if_pos h]; exact le_antisymm hx h
  · exact if_neg h

theorem posPart_nonneg (x : K) : (0 : K) ≤ posPart x := by
  unfold posPart
  by_cases h : (0 : K) ≤ x
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact le_refl _

theorem le_posPart (x : K) : x ≤ posPart x := by
  unfold posPart
  by_cases h : (0 : K) ≤ x
  · rw [if_pos h]; exact le_refl _
  · rw [if_neg h]
    cases le_total (0 : K) x with
    | inl h0 => exact absurd h0 h
    | inr h0 => exact h0

theorem posPart_mono {x y : K} (hxy : x ≤ y) : posPart x ≤ posPart y := by
  by_cases hx : (0 : K) ≤ x
  · rw [posPart_of_nonneg hx, posPart_of_nonneg (le_trans hx hxy)]; exact hxy
  · have hxle : x ≤ (0 : K) := by
      cases le_total (0 : K) x with
      | inl h0 => exact absurd h0 hx
      | inr h0 => exact h0
    rw [posPart_of_nonpos hxle]; exact posPart_nonneg y

/-! ### 1. Optimal One-Copy Qubit Extraction (Theorem 1 / §1) -/

/-- Isotropic compressed-branch raw concurrence bound (Theorem 1, §1; `verify_threshold.py`):
For `0 ≤ t ≤ 1`, `0 ≤ a`, and `bd = b / d`, `(bd * t - a)_+ ≤ t * (bd - a)_+`. -/
theorem iso_compressed_raw_concurrence {a bd t : K}
    (ha : (0 : K) ≤ a) (ht0 : (0 : K) ≤ t) (ht1 : t ≤ (1 : K)) :
    posPart (bd * t - a) ≤ t * posPart (bd - a) := by
  by_cases h : (0 : K) ≤ bd * t - a
  · rw [posPart_of_nonneg h]
    have h1mt : (0 : K) ≤ (1 : K) - t := by
      have := of_sub_le_sub_right t ht1
      have h0 : t - t = (0 : K) := by grind
      rw [h0] at this; exact this
    have ha_gap : (0 : K) ≤ a * ((1 : K) - t) := of_mul_nonneg ha h1mt
    have hstep : bd * t - a ≤ t * (bd - a) := by
      have := add_le_add_left (bd * t - a) ha_gap
      have hl : bd * t - a + (0 : K) = bd * t - a := by grind
      have hr : bd * t - a + a * ((1 : K) - t) = t * (bd - a) := by grind
      rw [hl, hr] at this; exact this
    exact le_trans hstep (mul_le_mul_of_nonneg_left (le_posPart (bd - a)) ht0)
  · have hle : bd * t - a ≤ (0 : K) := by
      cases le_total (0 : K) (bd * t - a) with
      | inl h0 => exact absurd h0 h
      | inr h0 => exact h0
    rw [posPart_of_nonpos hle]
    exact of_mul_nonneg ht0 (posPart_nonneg (bd - a))

/-- Isotropic compressed-branch normalized concurrence bound (Theorem 1, §1; `verify_threshold.py`):
For `0 ≤ t ≤ 1`, `0 ≤ a`, `0 ≤ bd`,
`(bd * t - a)_+ * (4 a + 2 bd) ≤ (bd - a)_+ * (4 a + 2 bd * t)`,
and hence when `0 < 4 a + 2 bd * t` and `0 < 4 a + 2 bd`,
`2 (bd * t - a)_+ / (4 a + 2 bd * t) ≤ 2 (bd - a)_+ / (4 a + 2 bd)`. -/
theorem iso_normalized_concurrence_le {a bd t : K}
    (ha : (0 : K) ≤ a) (hbd : (0 : K) ≤ bd) (ht0 : (0 : K) ≤ t) (ht1 : t ≤ (1 : K)) :
    posPart (bd * t - a) * (ofNat K 4 * a + ofNat K 2 * bd) ≤
      posPart (bd - a) * (ofNat K 4 * a + ofNat K 2 * bd * t) := by
  by_cases h : (0 : K) ≤ bd * t - a
  · rw [posPart_of_nonneg h]
    have h1mt : (0 : K) ≤ (1 : K) - t := by
      have := of_sub_le_sub_right t ht1
      have h0 : t - t = (0 : K) := by grind
      rw [h0] at this; exact this
    have hba_nn : (0 : K) ≤ bd - a := by
      have hsub : (0 : K) ≤ bd * ((1 : K) - t) := of_mul_nonneg hbd h1mt
      have := add_le_add h hsub
      have hl : (0 : K) + (0 : K) = (0 : K) := by grind
      have hr : (bd * t - a) + bd * ((1 : K) - t) = bd - a := by grind
      rw [hl, hr] at this; exact this
    rw [posPart_of_nonneg hba_nn]
    have hdiff_nn : (0 : K) ≤ (ofNat K 4 * a * bd + ofNat K 2 * a * bd) * ((1 : K) - t) := by
      have hcoeff : (0 : K) ≤ ofNat K 4 * a * bd + ofNat K 2 * a * bd :=
        of_add_nonneg
          (of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 4) ha) hbd)
          (of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 2) ha) hbd)
      exact of_mul_nonneg hcoeff h1mt
    have := add_le_add_left ((bd * t - a) * (ofNat K 4 * a + ofNat K 2 * bd)) hdiff_nn
    have hl : (bd * t - a) * (ofNat K 4 * a + ofNat K 2 * bd) + (0 : K) =
        (bd * t - a) * (ofNat K 4 * a + ofNat K 2 * bd) := by grind
    have hr : (bd * t - a) * (ofNat K 4 * a + ofNat K 2 * bd) +
        (ofNat K 4 * a * bd + ofNat K 2 * a * bd) * ((1 : K) - t) =
        (bd - a) * (ofNat K 4 * a + ofNat K 2 * bd * t) := by grind
    rw [hl, hr] at this; exact this
  · have hle : bd * t - a ≤ (0 : K) := by
      cases le_total (0 : K) (bd * t - a) with
      | inl h0 => exact absurd h0 h
      | inr h0 => exact h0
    rw [posPart_of_nonpos hle]
    have hl : (0 : K) * (ofNat K 4 * a + ofNat K 2 * bd) = (0 : K) := by grind
    rw [hl]
    have hden_nn : (0 : K) ≤ ofNat K 4 * a + ofNat K 2 * bd * t :=
      of_add_nonneg (of_mul_nonneg (ofNat_nonneg 4) ha)
        (of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 2) hbd) ht0)
    exact of_mul_nonneg (posPart_nonneg (bd - a)) hden_nn

/-- Werner determinant-balance lower bound (Theorem 1, §1; `verify_threshold.py`):
For `0 ≤ k, l ≤ 1` and `0 ≤ b ≤ a`, `(a - b)² ≤ (a - b k²) (a - b l²)`. -/
theorem werner_z_sq_lower {a b k l : K}
    (hb : (0 : K) ≤ b) (hba : b ≤ a)
    (hk0 : (0 : K) ≤ k) (hk1 : k ≤ (1 : K))
    (hl0 : (0 : K) ≤ l) (hl1 : l ≤ (1 : K)) :
    (a - b) * (a - b) ≤ (a - b * (k * k)) * (a - b * (l * l)) := by
  have hk2 : k * k ≤ (1 : K) := by
    have h1 := mul_le_mul_of_nonneg_left hk1 hk0
    have h2 : k * (1 : K) = k := by grind
    rw [h2] at h1; exact le_trans h1 hk1
  have hl2 : l * l ≤ (1 : K) := by
    have h1 := mul_le_mul_of_nonneg_left hl1 hl0
    have h2 : l * (1 : K) = l := by grind
    rw [h2] at h1; exact le_trans h1 hl1
  have h1 : a - b ≤ a - b * (k * k) := by
    have hbk : b * (k * k) ≤ b := by
      have := mul_le_mul_of_nonneg_left hk2 hb
      have h1' : b * (1 : K) = b := by grind
      rw [h1'] at this; exact this
    exact of_sub_le_sub_left a hbk
  have h2 : a - b ≤ a - b * (l * l) := by
    have hbl : b * (l * l) ≤ b := by
      have := mul_le_mul_of_nonneg_left hl2 hb
      have h1' : b * (1 : K) = b := by grind
      rw [h1'] at this; exact this
    exact of_sub_le_sub_left a hbl
  have hab_nn : (0 : K) ≤ a - b := by
    have := of_sub_le_sub_right b hba
    have h0 : b - b = (0 : K) := by grind
    rw [h0] at this; exact this
  have h1_nn : (0 : K) ≤ a - b * (k * k) := le_trans hab_nn h1
  exact le_trans (mul_le_mul_of_nonneg_right h1 hab_nn) (mul_le_mul_of_nonneg_left h2 h1_nn)

/-- Werner compressed-branch raw concurrence bound (Theorem 1, §1; `verify_threshold.py`):
For `0 ≤ t ≤ 1`, `0 ≤ b ≤ a`, and `a - b ≤ z`, `(b t - z)_+ ≤ t (2 b - a)_+`. -/
theorem werner_compressed_raw_concurrence {a b t z : K}
    (hba : b ≤ a) (ht0 : (0 : K) ≤ t) (ht1 : t ≤ (1 : K)) (hz : a - b ≤ z) :
    posPart (b * t - z) ≤ t * posPart (ofNat K 2 * b - a) := by
  have hmono : posPart (b * t - z) ≤ posPart (b * t - (a - b)) :=
    posPart_mono (of_sub_le_sub_left (b * t) hz)
  refine le_trans hmono ?_
  by_cases h : (0 : K) ≤ b * t - (a - b)
  · rw [posPart_of_nonneg h]
    have hab_nn : (0 : K) ≤ a - b := by
      have := of_sub_le_sub_right b hba
      have h0 : b - b = (0 : K) := by grind
      rw [h0] at this; exact this
    have h1mt : (0 : K) ≤ (1 : K) - t := by
      have := of_sub_le_sub_right t ht1
      have h0 : t - t = (0 : K) := by grind
      rw [h0] at this; exact this
    have hstep : b * t - (a - b) ≤ t * (ofNat K 2 * b - a) := by
      have hgap : (0 : K) ≤ (a - b) * ((1 : K) - t) := of_mul_nonneg hab_nn h1mt
      -- Wait: t(2b - a) - (bt - (a - b)) = bt - at + a - b = (a - b)(1 - t) >= 0!
      have := add_le_add_left (b * t - (a - b)) hgap
      have hl : b * t - (a - b) + (0 : K) = b * t - (a - b) := by grind
      have hr : b * t - (a - b) + (a - b) * ((1 : K) - t) = t * (ofNat K 2 * b - a) := by
        rw [ofNat_two_eq'']; grind
      rw [hl, hr] at this; exact this
    exact le_trans hstep (mul_le_mul_of_nonneg_left (le_posPart (ofNat K 2 * b - a)) ht0)
  · have hle : b * t - (a - b) ≤ (0 : K) := by
      cases le_total (0 : K) (b * t - (a - b)) with
      | inl h0 => exact absurd h0 h
      | inr h0 => exact h0
    rw [posPart_of_nonpos hle]
    exact of_mul_nonneg ht0 (posPart_nonneg (ofNat K 2 * b - a))

/-- Werner compressed-branch normalized concurrence bound (Theorem 1, §1; `verify_threshold.py`):
For `0 ≤ t ≤ 1`, `0 ≤ b ≤ a`, `a - b ≤ z`, and `0 < 2 a - b`,
`(b t - z)_+ / (a + z) ≤ (2 b - a)_+ / (2 a - b)`. -/
theorem werner_normalized_concurrence_le {a b t z : K}
    (hb : (0 : K) ≤ b) (ht1 : t ≤ (1 : K)) (hz : a - b ≤ z)
    (hden : (0 : K) < ofNat K 2 * a - b) :
    posPart (b * t - z) / (a + z) ≤ posPart (ofNat K 2 * b - a) / (ofNat K 2 * a - b) := by
  have haz_ge : ofNat K 2 * a - b ≤ a + z := by
    have := add_le_add_left a hz
    have hl : a + (a - b) = ofNat K 2 * a - b := by rw [ofNat_two_eq'']; grind
    rw [hl] at this; exact this
  have haz_pos : (0 : K) < a + z := lt_of_lt_of_le hden haz_ge
  have hnum : posPart (b * t - z) ≤ posPart (ofNat K 2 * b - a) := by
    apply posPart_mono
    have hbt : b * t ≤ b := by
      have := mul_le_mul_of_nonneg_left ht1 hb
      have h1 : b * (1 : K) = b := by grind
      rw [h1] at this; exact this
    have := add_le_add hbt (of_sub_le_sub_left (0 : K) hz)
    have hl : b * t + ((0 : K) - z) = b * t - z := by grind
    have hr : b + ((0 : K) - (a - b)) = ofNat K 2 * b - a := by rw [ofNat_two_eq'']; grind
    rw [hl, hr] at this; exact this
  rw [div_le_iff haz_pos]
  have hstep : posPart (b * t - z) * (ofNat K 2 * a - b) ≤
      posPart (ofNat K 2 * b - a) * (a + z) :=
    le_trans
      (mul_le_mul_of_nonneg_right hnum (le_of_lt hden))
      (mul_le_mul_of_nonneg_left haz_ge (posPart_nonneg (ofNat K 2 * b - a)))
  have hdiv := div_le_div_of_nonneg_right hstep hden
  have hL : posPart (b * t - z) * (ofNat K 2 * a - b) / (ofNat K 2 * a - b) = posPart (b * t - z) := by
    rw [of_div_eq_iff (ne_of_gt hden)]
  have hR : posPart (ofNat K 2 * b - a) * (a + z) / (ofNat K 2 * a - b) =
      posPart (ofNat K 2 * b - a) / (ofNat K 2 * a - b) * (a + z) := by
    rw [of_div_eq_iff (ne_of_gt hden)]
    have : posPart (ofNat K 2 * b - a) / (ofNat K 2 * a - b) * (a + z) * (ofNat K 2 * a - b) =
        (posPart (ofNat K 2 * b - a) / (ofNat K 2 * a - b) * (ofNat K 2 * a - b)) * (a + z) := by grind
    rw [this, div_mul_cancel (ne_of_gt hden)]
  rw [hL, hR] at hdiv; exact hdiv

/-- Convexity chord bound for any convex `W` with `W(0) = 0` (Theorem 1, §1):
If `0 ≤ c ≤ c_*`, `0 < c_*`, and `W` is convex on `[0, c_*]` with `W(0) = 0`, then
`W(c) ≤ (c / c_*) W(c_*)`. -/
theorem convex_zero_chord_bound (W : K → K) {c cs : K}
    (hW0 : W (0 : K) = (0 : K))
    (hc0 : (0 : K) ≤ c) (hccs : c ≤ cs) (hcs : (0 : K) < cs)
    (hconv : ∀ lam : K, (0 : K) ≤ lam → lam ≤ (1 : K) →
      W (((1 : K) - lam) * (0 : K) + lam * cs) ≤ ((1 : K) - lam) * W (0 : K) + lam * W cs) :
    W c ≤ (c / cs) * W cs := by
  have hlam0 : (0 : K) ≤ c / cs := by
    have h := div_le_div_of_nonneg_right hc0 hcs
    have h0 : (0 : K) / cs = (0 : K) := by rw [of_div_eq_iff (ne_of_gt hcs)]; grind
    rw [h0] at h; exact h
  have hlam1 : c / cs ≤ (1 : K) := by
    rw [div_le_iff hcs]
    have h1 : (1 : K) * cs = cs := by grind
    rw [h1]; exact hccs
  have h := hconv (c / cs) hlam0 hlam1
  have harg : ((1 : K) - c / cs) * (0 : K) + c / cs * cs = c := by
    have h0 : ((1 : K) - c / cs) * (0 : K) = (0 : K) := by grind
    rw [h0, zero_add', div_mul_cancel (ne_of_gt hcs)]
  have hrhs : ((1 : K) - c / cs) * W (0 : K) + c / cs * W cs = (c / cs) * W cs := by
    rw [hW0]; grind
  rw [harg, hrhs] at h; exact h

/-- Branch value bound & completeness summation (Theorem 1, §1):
If each branch satisfies `p_k W_k ≤ h_k t_k p_* W_*` and completeness gives
`∑ (2 h_k t_k / d) ≤ 1` (with `p_* W_* ≥ 0`, `d > 0`), then
`∑ p_k W_k ≤ (d / 2) p_* W_*`. -/
theorem extraction_completeness_sum {m d : Nat} (hd : 0 < d)
    {pW ht : Fin m → K} {psWs : K}
    (hpsWs : (0 : K) ≤ psWs)
    (hbranch : ∀ k, pW k ≤ ht k * psWs)
    (hcomp : fsum m (fun k => ofNat K 2 * ht k / ofNat K d) ≤ (1 : K)) :
    fsum m pW ≤ (ofNat K d / ofNat K 2) * psWs := by
  have hsum_le : fsum m pW ≤ fsum m (fun k => ht k * psWs) := fsum_le_fsum hbranch
  have hfactor : fsum m (fun k => ht k * psWs) = fsum m ht * psWs := by
    have hcomm : (fun k => ht k * psWs) = (fun k => psWs * ht k) := by funext k; grind
    rw [hcomm, fsum_mul_left]; grind
  rw [hfactor] at hsum_le
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos hd
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hd_ne : ofNat K d ≠ (0 : K) := ne_of_gt hd_pos
  have h2_ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2_pos
  have hcomp_factor : fsum m (fun k => ofNat K 2 * ht k / ofNat K d) =
      (ofNat K 2 / ofNat K d) * fsum m ht := by
    have hfun : (fun k => ofNat K 2 * ht k / ofNat K d) =
        (fun k => (ofNat K 2 / ofNat K d) * ht k) := by
      funext k
      rw [of_div_eq_iff hd_ne]
      have : ofNat K 2 / ofNat K d * ht k * ofNat K d =
          (ofNat K 2 / ofNat K d * ofNat K d) * ht k := by grind
      rw [this, div_mul_cancel hd_ne]
    rw [hfun, fsum_mul_left]
  rw [hcomp_factor] at hcomp
  have hht_le : fsum m ht ≤ ofNat K d / ofNat K 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcomp (le_of_lt (div_pos hd_pos h2_pos))
    have hL : ofNat K d / ofNat K 2 * (ofNat K 2 / ofNat K d * fsum m ht) = fsum m ht := by
      apply of_mul_left_cancel h2_ne
      apply of_mul_left_cancel hd_ne
      have : ofNat K d * (ofNat K 2 * (ofNat K d / ofNat K 2 * (ofNat K 2 / ofNat K d * fsum m ht))) =
          (ofNat K d / ofNat K 2 * ofNat K 2) * (ofNat K 2 / ofNat K d * ofNat K d) * fsum m ht := by grind
      rw [this, div_mul_cancel h2_ne, div_mul_cancel hd_ne]; grind
    have hR : ofNat K d / ofNat K 2 * (1 : K) = ofNat K d / ofNat K 2 := by grind
    rw [hL, hR] at hmul; exact hmul
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hht_le hpsWs)

/-- Exact one-way LOCC two-plane attainment identity (Theorem 1, §1):
For `d ≥ 2`, `d (d - 1) / 2` coordinate pairs each succeeding with probability `p_* / (d - 1)`
yield total success weight `(d / 2) p_*`. -/
theorem two_plane_attainment_weight (d : Nat) (hd : 2 ≤ d) (ps : K) :
    (ofNat K d * ofNat K (d - 1) / ofNat K 2) * (ps / ofNat K (d - 1)) =
      (ofNat K d / ofNat K 2) * ps := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have hdm1_ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  apply of_mul_left_cancel h2ne
  apply of_mul_left_cancel hdm1_ne
  have hL : ofNat K (d - 1) * (ofNat K 2 *
      (ofNat K d * ofNat K (d - 1) / ofNat K 2 * (ps / ofNat K (d - 1)))) =
      (ofNat K d * ofNat K (d - 1) / ofNat K 2 * ofNat K 2) *
      (ps / ofNat K (d - 1) * ofNat K (d - 1)) := by grind
  have hR : ofNat K (d - 1) * (ofNat K 2 * (ofNat K d / ofNat K 2 * ps)) =
      ofNat K (d - 1) * ((ofNat K d / ofNat K 2 * ofNat K 2) * ps) := by grind
  rw [hL, div_mul_cancel h2ne, div_mul_cancel hdm1_ne, hR, div_mul_cancel h2ne]; grind

/-! ### 2. Sharp Isotropic Cost Order at the Separability Boundary (§2 & Eq. (1)) -/

/-- Exact isotropic separability-threshold constants for ALL `d ≥ 2` (§2, Eq. (1); `verify_threshold.py`):
At `F = 1 / d` (`a = 1 / (d (d + 1))`, `b = 1 / (d + 1)`):
1. Normalization `d² a + b = 1`,
2. Total qubit-extraction probability `p_tot = (d / 2) (4 a + 2 b / d) = 3 / (d + 1)`,
3. Concurrence slope `c' = (2 / (d - 1)) / (4 a + 2 b / d) = d (d + 1) / (3 (d - 1))`,
4. Operational lower coefficient `p_tot * c'² / 4 = d² (d + 1) / (12 (d - 1)²)`,
5. Exact ratio to one-copy upper coefficient `d² / (4 (d - 1))` equals `(d + 1) / (3 (d - 1))`. -/
theorem iso_threshold_exact_constants (d : Nat) (hd : 2 ≤ d) :
    let a : K := (1 : K) / (ofNat K d * ofNat K (d + 1))
    let b : K := (1 : K) / ofNat K (d + 1)
    let pstar : K := ofNat K 4 * a + ofNat K 2 * b / ofNat K d
    let ptot : K := (ofNat K d / ofNat K 2) * pstar
    let cderiv : K := (ofNat K 2 / ofNat K (d - 1)) / pstar
    let low : K := ptot * (cderiv * cderiv) / ofNat K 4
    let up : K := (ofNat K d * ofNat K d) / (ofNat K 4 * ofNat K (d - 1))
    ofNat K d * ofNat K d * a + b = (1 : K) ∧
    ptot = ofNat K 3 / ofNat K (d + 1) ∧
    cderiv = ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) ∧
    low = (ofNat K d * ofNat K d * ofNat K (d + 1)) /
          (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) ∧
    low / up = ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) := by
  dsimp only
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h12_pos : (0 : K) < ofNat K 12 := ofNat_pos (by decide : 0 < 12)
  have hd_ne : ofNat K d ≠ (0 : K) := ne_of_gt hd_pos
  have hdp1_ne : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt hdp1_pos
  have hdm1_ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt hdm1_pos
  have h2_ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2_pos
  have h3_ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3_pos
  have h4_ne : ofNat K 4 ≠ (0 : K) := ne_of_gt h4_pos
  have h12_ne : ofNat K 12 ≠ (0 : K) := ne_of_gt h12_pos
  have hprod_ne : ofNat K d * ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (mul_pos hd_pos hdp1_pos)
  have hdp1_eq : ofNat K (d + 1) = ofNat K d + (1 : K) := by
    rw [ofNat_add, ofNat_one]
  -- 1. Normalization
  have hnorm : ofNat K d * ofNat K d * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
      (1 : K) / ofNat K (d + 1) = (1 : K) := by
    apply of_mul_left_cancel hprod_ne
    have hL : (ofNat K d * ofNat K (d + 1)) *
        (ofNat K d * ofNat K d * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
         (1 : K) / ofNat K (d + 1)) =
        ofNat K d * ofNat K d * ((1 : K) / (ofNat K d * ofNat K (d + 1)) * (ofNat K d * ofNat K (d + 1))) +
        ofNat K d * ((1 : K) / ofNat K (d + 1) * ofNat K (d + 1)) := by grind
    rw [hL, div_mul_cancel hprod_ne, div_mul_cancel hdp1_ne, hdp1_eq]; grind
  -- Helper: pstar = 6 / (d * (d + 1))
  have hpstar : ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
      ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d =
      ofNat K 6 / (ofNat K d * ofNat K (d + 1)) := by
    apply of_mul_left_cancel hprod_ne
    have hL : (ofNat K d * ofNat K (d + 1)) *
        (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
         ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d) =
        ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1)) * (ofNat K d * ofNat K (d + 1))) +
        ofNat K (d + 1) * (ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d * ofNat K d) := by grind
    rw [hL, div_mul_cancel hprod_ne, div_mul_cancel hd_ne]
    have hL2 : ofNat K (d + 1) * (ofNat K 2 * ((1 : K) / ofNat K (d + 1))) =
        ofNat K 2 * ((1 : K) / ofNat K (d + 1) * ofNat K (d + 1)) := by grind
    rw [hL2, div_mul_cancel hdp1_ne]
    have hR : (ofNat K d * ofNat K (d + 1)) * (ofNat K 6 / (ofNat K d * ofNat K (d + 1))) =
        ofNat K 6 / (ofNat K d * ofNat K (d + 1)) * (ofNat K d * ofNat K (d + 1)) := by grind
    rw [hR, div_mul_cancel hprod_ne]
    have h42 : ofNat K 4 + ofNat K 2 = ofNat K 6 := by rw [← ofNat_add]
    rw [← h42]; grind
  -- 2. Total success probability
  have hptot : (ofNat K d / ofNat K 2) *
      (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
       ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d) =
      ofNat K 3 / ofNat K (d + 1) := by
    rw [hpstar]
    apply of_mul_left_cancel h2_ne
    apply of_mul_left_cancel hprod_ne
    have hL : (ofNat K d * ofNat K (d + 1)) *
        (ofNat K 2 * (ofNat K d / ofNat K 2 * (ofNat K 6 / (ofNat K d * ofNat K (d + 1))))) =
        (ofNat K d / ofNat K 2 * ofNat K 2) *
        (ofNat K 6 / (ofNat K d * ofNat K (d + 1)) * (ofNat K d * ofNat K (d + 1))) := by grind
    have hR : (ofNat K d * ofNat K (d + 1)) * (ofNat K 2 * (ofNat K 3 / ofNat K (d + 1))) =
        ofNat K 2 * ofNat K d * (ofNat K 3 / ofNat K (d + 1) * ofNat K (d + 1)) := by grind
    rw [hL, div_mul_cancel h2_ne, div_mul_cancel hprod_ne, hR, div_mul_cancel hdp1_ne]
    have h23 : ofNat K 2 * ofNat K 3 = ofNat K 6 := by rw [← ofNat_mul]
    rw [← h23]; grind
  -- 3. Concurrence slope
  have hcderiv : (ofNat K 2 / ofNat K (d - 1)) /
      (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
       ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d) =
      ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) := by
    rw [hpstar]
    have h6_pos : (0 : K) < ofNat K 6 := ofNat_pos (by decide : 0 < 6)
    have hps_ne : ofNat K 6 / (ofNat K d * ofNat K (d + 1)) ≠ (0 : K) :=
      ne_of_gt (div_pos h6_pos (mul_pos hd_pos hdp1_pos))
    rw [of_div_eq_iff hps_ne]
    apply of_mul_left_cancel hdm1_ne
    apply of_mul_left_cancel h3_ne
    apply of_mul_left_cancel hprod_ne
    have hL : (ofNat K d * ofNat K (d + 1)) * (ofNat K 3 * (ofNat K (d - 1) * (ofNat K 2 / ofNat K (d - 1)))) =
        (ofNat K d * ofNat K (d + 1)) * ofNat K 3 * (ofNat K 2 / ofNat K (d - 1) * ofNat K (d - 1)) := by grind
    have hR : (ofNat K d * ofNat K (d + 1)) * (ofNat K 3 * (ofNat K (d - 1) *
        (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
         (ofNat K 6 / (ofNat K d * ofNat K (d + 1)))))) =
        (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) * (ofNat K 3 * ofNat K (d - 1))) *
        (ofNat K 6 / (ofNat K d * ofNat K (d + 1)) * (ofNat K d * ofNat K (d + 1))) := by grind
    have h3dm1_ne : ofNat K 3 * ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (mul_pos h3_pos hdm1_pos)
    rw [hL, div_mul_cancel hdm1_ne, hR, div_mul_cancel h3dm1_ne, div_mul_cancel hprod_ne]
    have h32 : ofNat K 3 * ofNat K 2 = ofNat K 6 := by rw [← ofNat_mul]
    rw [← h32]; grind
  -- 4. Operational lower coefficient
  have hlow : ((ofNat K d / ofNat K 2) *
      (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
       ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d)) *
      (((ofNat K 2 / ofNat K (d - 1)) /
        (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
         ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d)) *
       ((ofNat K 2 / ofNat K (d - 1)) /
        (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
         ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d))) / ofNat K 4 =
      (ofNat K d * ofNat K d * ofNat K (d + 1)) /
      (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) := by
    rw [hptot, hcderiv]
    have h3dm1_ne : ofNat K 3 * ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (mul_pos h3_pos hdm1_pos)
    have hden_ne : ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1)) ≠ (0 : K) :=
      ne_of_gt (mul_pos h12_pos (mul_pos hdm1_pos hdm1_pos))
    apply of_mul_left_cancel h4_ne
    apply of_mul_left_cancel hdp1_ne
    apply of_mul_left_cancel h3dm1_ne
    apply of_mul_left_cancel h3dm1_ne
    have hL : (ofNat K 3 * ofNat K (d - 1)) * ((ofNat K 3 * ofNat K (d - 1)) *
        (ofNat K (d + 1) * (ofNat K 4 *
          (ofNat K 3 / ofNat K (d + 1) *
           (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
            (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)))) / ofNat K 4)))) =
        (ofNat K 3 / ofNat K (d + 1) * ofNat K (d + 1)) *
        ((ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) * (ofNat K 3 * ofNat K (d - 1))) *
         (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) * (ofNat K 3 * ofNat K (d - 1)))) := by
      have hc : (ofNat K 3 / ofNat K (d + 1) *
          (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
           (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)))) / ofNat K 4) * ofNat K 4 =
          ofNat K 3 / ofNat K (d + 1) *
          (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
           (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)))) := div_mul_cancel h4_ne
      have hpull : ofNat K 4 *
          (ofNat K 3 / ofNat K (d + 1) *
           (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
            (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)))) / ofNat K 4) =
          ofNat K 3 / ofNat K (d + 1) *
          (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
           (ofNat K d * ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)))) := by
        rw [← hc]; grind
      rw [hpull]; grind
    have hR : (ofNat K 3 * ofNat K (d - 1)) * ((ofNat K 3 * ofNat K (d - 1)) *
        (ofNat K (d + 1) * (ofNat K 4 *
          ((ofNat K d * ofNat K d * ofNat K (d + 1)) /
           (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))))))) =
        ofNat K 3 * ofNat K (d + 1) *
        ((ofNat K d * ofNat K d * ofNat K (d + 1)) /
          (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) *
          (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1)))) := by
      rw [ofNat_twelve_eq]; grind
    rw [hL, div_mul_cancel hdp1_ne, div_mul_cancel h3dm1_ne, hR, div_mul_cancel hden_ne]; grind
  -- 5. Exact ratio low / up = (d + 1) / (3 (d - 1))
  have hratio : (((ofNat K d / ofNat K 2) *
      (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
       ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d)) *
      (((ofNat K 2 / ofNat K (d - 1)) /
        (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
         ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d)) *
       ((ofNat K 2 / ofNat K (d - 1)) /
        (ofNat K 4 * ((1 : K) / (ofNat K d * ofNat K (d + 1))) +
         ofNat K 2 * ((1 : K) / ofNat K (d + 1)) / ofNat K d))) / ofNat K 4) /
      ((ofNat K d * ofNat K d) / (ofNat K 4 * ofNat K (d - 1))) =
      ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) := by
    rw [hlow]
    have h4dm1_pos : (0 : K) < ofNat K 4 * ofNat K (d - 1) := mul_pos h4_pos hdm1_pos
    have hup_ne : (ofNat K d * ofNat K d) / (ofNat K 4 * ofNat K (d - 1)) ≠ (0 : K) :=
      ne_of_gt (div_pos (mul_pos hd_pos hd_pos) h4dm1_pos)
    rw [of_div_eq_iff hup_ne]
    have hden_ne : ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1)) ≠ (0 : K) :=
      ne_of_gt (mul_pos h12_pos (mul_pos hdm1_pos hdm1_pos))
    have h3dm1_ne : ofNat K 3 * ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (mul_pos h3_pos hdm1_pos)
    have h4dm1_ne : ofNat K 4 * ofNat K (d - 1) ≠ (0 : K) := ne_of_gt h4dm1_pos
    apply of_mul_left_cancel hden_ne
    have hL : (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) *
        ((ofNat K d * ofNat K d * ofNat K (d + 1)) /
         (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1)))) =
        (ofNat K d * ofNat K d * ofNat K (d + 1)) /
          (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) *
          (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) := by grind
    have hR : (ofNat K 12 * (ofNat K (d - 1) * ofNat K (d - 1))) *
        (ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) *
         ((ofNat K d * ofNat K d) / (ofNat K 4 * ofNat K (d - 1)))) =
        (ofNat K (d + 1) / (ofNat K 3 * ofNat K (d - 1)) * (ofNat K 3 * ofNat K (d - 1))) *
        ((ofNat K d * ofNat K d) / (ofNat K 4 * ofNat K (d - 1)) * (ofNat K 4 * ofNat K (d - 1))) := by
      rw [ofNat_twelve_eq]; grind
    rw [hL, div_mul_cancel hden_ne, hR, div_mul_cancel h3dm1_ne, div_mul_cancel h4dm1_ne]; grind
  exact ⟨hnorm, hptot, hcderiv, hlow, hratio⟩

/-! ### 3. Exact Fixed-Copy Leading Coefficient Before Regularization (Theorem 2 / §3) -/

/-- Exact fixed-copy isotropic leading coefficient (Theorem 2, §3):
With `v² = n (d - 1) / d²` and excess `x = n ε`, `(x² / (4 v²)) / n = (d² / (4 (d - 1))) ε²`. -/
theorem fixed_copy_isotropic_coeff (d n : Nat) (hd : 2 ≤ d) (hn : 0 < n) (ε : K) :
    let v2 : K := ofNat K n * ofNat K (d - 1) / (ofNat K d * ofNat K d)
    let x : K := ofNat K n * ε
    ((x * x) / (ofNat K 4 * v2)) / ofNat K n =
      (ofNat K d * ofNat K d / (ofNat K 4 * ofNat K (d - 1))) * (ε * ε) := by
  dsimp only
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have hd2_pos : (0 : K) < ofNat K d * ofNat K d := mul_pos hd_pos hd_pos
  have hv2_pos : (0 : K) < ofNat K n * ofNat K (d - 1) / (ofNat K d * ofNat K d) :=
    div_pos (mul_pos hn_pos hdm1_pos) hd2_pos
  have h4v2_ne : ofNat K 4 * (ofNat K n * ofNat K (d - 1) / (ofNat K d * ofNat K d)) ≠ (0 : K) :=
    ne_of_gt (mul_pos h4_pos hv2_pos)
  have hn_ne : ofNat K n ≠ (0 : K) := ne_of_gt hn_pos
  have hd2_ne : ofNat K d * ofNat K d ≠ (0 : K) := ne_of_gt hd2_pos
  have h4dm1_ne : ofNat K 4 * ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (mul_pos h4_pos hdm1_pos)
  rw [of_div_eq_iff hn_ne, of_div_eq_iff h4v2_ne]
  apply of_mul_left_cancel hd2_ne
  apply of_mul_left_cancel h4dm1_ne
  have hL : (ofNat K 4 * ofNat K (d - 1)) * ((ofNat K d * ofNat K d) *
      (ofNat K n * ε * (ofNat K n * ε))) =
      ofNat K 4 * ofNat K (d - 1) * (ofNat K d * ofNat K d) * (ofNat K n * ofNat K n) * (ε * ε) := by grind
  have hR : (ofNat K 4 * ofNat K (d - 1)) * ((ofNat K d * ofNat K d) *
      (ofNat K d * ofNat K d / (ofNat K 4 * ofNat K (d - 1)) * (ε * ε) * ofNat K n *
       (ofNat K 4 * (ofNat K n * ofNat K (d - 1) / (ofNat K d * ofNat K d))))) =
      ofNat K 4 * ofNat K n * (ε * ε) *
      (ofNat K d * ofNat K d / (ofNat K 4 * ofNat K (d - 1)) * (ofNat K 4 * ofNat K (d - 1))) *
      (ofNat K n * ofNat K (d - 1) / (ofNat K d * ofNat K d) * (ofNat K d * ofNat K d)) := by grind
  rw [hL, hR, div_mul_cancel h4dm1_ne, div_mul_cancel hd2_ne]; grind

/-- Exact fixed-copy Werner leading coefficient (Theorem 2, §3):
With `v² = n` and excess `x = 2 n ε`, `(x² / (4 v²)) / n = ε²`. -/
theorem fixed_copy_werner_coeff (n : Nat) (hn : 0 < n) (ε : K) :
    let x : K := ofNat K 2 * ofNat K n * ε
    ((x * x) / (ofNat K 4 * ofNat K n)) / ofNat K n = ε * ε := by
  dsimp only
  have hn_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have hn_ne : ofNat K n ≠ (0 : K) := ne_of_gt hn_pos
  have h4n_ne : ofNat K 4 * ofNat K n ≠ (0 : K) := ne_of_gt (mul_pos h4_pos hn_pos)
  rw [of_div_eq_iff hn_ne, of_div_eq_iff h4n_ne]
  rw [ofNat_two_eq'', ofNat_four_eq'']; grind

/-- Exact Werner one-site seed antisymmetric-weight excess (Theorem 2, §3):
For `ψ = s₀ |01⟩ - s₁ |10⟩` with `s₀² = 1 - u`, `s₁² = u`, the antisymmetric overlap
`((s₀ + s₁)² / 2) - 1/2` equals `s₀ s₁` identically (hence `√(u (1 - u))`). -/
theorem werner_seed_antisym_excess {u s0 s1 : K}
    (hs0 : s0 * s0 = (1 : K) - u) (hs1 : s1 * s1 = u) :
    ((s0 + s1) * (s0 + s1)) / ofNat K 2 - (1 : K) / ofNat K 2 = s0 * s1 := by
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  apply of_mul_left_cancel h2ne
  have hL : ofNat K 2 * ((s0 + s1) * (s0 + s1) / ofNat K 2 - (1 : K) / ofNat K 2) =
      (s0 + s1) * (s0 + s1) / ofNat K 2 * ofNat K 2 - (1 : K) / ofNat K 2 * ofNat K 2 := by grind
  rw [hL, div_mul_cancel h2ne, div_mul_cancel h2ne]
  have hexp : (s0 + s1) * (s0 + s1) = s0 * s0 + ofNat K 2 * (s0 * s1) + s1 * s1 := by
    rw [ofNat_two_eq'']; grind
  rw [hexp, hs0, hs1]; grind

end SymmetryThresholdCore

end AntisymExactCost
