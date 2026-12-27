import WHTensorNorm.SmallDimPurityAndGap15

/-!
# Exact Finite-Dimensional Antisymmetric Purity PPT Exponents (v1.39.0)

Standalone zero-Mathlib Lean 4 formalization over any `OrderedField K` covering
`mixed-purity-exponent/werner-purity-exponent.tex` and `verify_exponent.py` (v1.39.0):
- Exact exponential rate `r(d)` of the full two-copy swap-parity-preserving CSW PPT
  relaxation in every finite dimension: `1/2` (`d = 2, 3`), `(2d - 1)/(3d)` (`4 ≤ d ≤ 9`),
  and `3d(L_d + 2) / (2(2d⁴ - 3d³ + d² - 8d - 8))` (`d ≥ 10`).
- Matching two-sided row-cone upper certificates (`Lemma 1`) in both branches
  (`4 ≤ d ≤ 9` and `d ≥ 10`), including the all-`n` odd-parity tensor expansion identity.
- Parity-preserving 4-term tensor lower witness `q = ⊗s_i + ⊗v_i + ⊗h_i + ⊗h'_i`
  (`Section 3`), proving all-`d ≥ 4` polynomial positivity of `h` and `R_d h'`, exact
  mass/objective identities `ι·h = Bω₀ + Aω₁`, `t·s = r(d)(ι·h)`, heterogeneous sandwich
  `(1/4) ∏ r(d_i) ≤ M(d) ≤ ∏ r(d_i)`, and geometric saturation `1 - 3ρ^k` on repetitions.
- Exact table values (`11/18, 13/21, 5/8, 17/27, 5415/8506`), strict improvements
  `r(6) < 12/19`, `r_0(d) < r(d) < μ(d)` (`d ≥ 10`), and sharp limit `r(d) → 3/4`.
-/

namespace WHTensorNorm

open OrderedField

local instance instGrindCommRingExactExponent {K : Type} [OrderedField K] : Lean.Grind.CommRing K := orderedFieldGrindCommRing

section ExactPurityExponentV139

variable {K : Type} [OrderedField K]

/-- Denominator polynomial `H(d) = 2d⁴ - 3d³ + d² - 8d - 8`. -/
def cswExpH (d : K) : K :=
  ofNat K 2 * (d * d * d * d) - ofNat K 3 * (d * d * d) + d * d - ofNat K 8 * d - ofNat K 8

/-- Small-branch exact rate `r_0(d) = (2d - 1) / (3d)` (active for `4 ≤ d ≤ 9`). -/
def cswRateSmall (d : K) : K :=
  (ofNat K 2 * d - 1) / (ofNat K 3 * d)

/-- Large-branch exact rate `r(d) = 3d(L_d + 2) / (2 H(d))` (active for `d ≥ 10`). -/
def cswRateLarge (d : K) : K :=
  ofNat K 3 * d * (cswL d + ofNat K 2) / (ofNat K 2 * cswExpH d)

/-- Large-branch dual multiplier `c(d) = d(d - 1)(d² - 10d + 4) / (2 H(d))`. -/
def cswDualC (d : K) : K :=
  d * (d - 1) * (d * d - ofNat K 10 * d + ofNat K 4) / (ofNat K 2 * cswExpH d)

/-- All-one trace row `ι = (1, 1, 1)`. -/
def cswRowI : K × K × K := (1, 1, 1)

/-- Shifted trace row `ω(d) = ι - (2/d) Y_d`. -/
def cswOmega (d : K) : K × K × K :=
  add3 cswRowI (smul3 (-(ofNat K 2 / d)) (cswRowY d))

/-- Large-branch dual vector `u(d) = t + c(d) Z_d`. -/
def cswDualULarge (d : K) : K × K × K :=
  add3 cswObj (smul3 (cswDualC d) (cswRowZ d))

/-- Large-branch envelope `w(d) = r(d) ω(d)`. -/
def cswDualWLarge (d : K) : K × K × K :=
  smul3 (cswRateLarge d) (cswOmega d)

/-- Small-branch parameter `a(d) = 2(d + 1) / (d - 2)`. -/
def cswParamA (d : K) : K :=
  ofNat K 2 * (d + 1) / (d - ofNat K 2)

/-- Small-branch multiplier `β(d) = 1 / (2(a(d) + 1))`. -/
def cswBetaSmall (d : K) : K :=
  1 / (ofNat K 2 * (cswParamA d + 1))

/-- Small-branch envelope `w_0(d) = r_0(d) ι - β(d) Y_d`. -/
def cswDualWSmall (d : K) : K × K × K :=
  add3 (smul3 (cswRateSmall d) cswRowI) (smul3 (-cswBetaSmall d) (cswRowY d))

/-- Correction vector `g(d) = (-(2d - 5)/(6d), (d - 1)/(3d), 1/(2d))` with `R_d g = (0, 1, 0)`. -/
def cswCorrG (d : K) : K × K × K :=
  (-(ofNat K 2 * d - ofNat K 5) / (ofNat K 6 * d),
   (d - 1) / (ofNat K 3 * d),
   1 / (ofNat K 2 * d))

/-- Negative `Y`-overlap magnitude `m(d) = a(d) B(d) - A(d)`. -/
def cswM (d : K) : K :=
  cswParamA d * cswB d - cswA d

/-- Unnormalized signed witness `s_un(d) = (-B, A, 0)`. -/
def cswUnS (d : K) : K × K × K := (-cswB d, cswA d, 0)

/-- Unnormalized absolute witness `v_un(d) = (B, A, 0)`. -/
def cswUnV (d : K) : K × K × K := (cswB d, cswA d, 0)

/-- Corrected witness `h(d) = v_un(d) + 2 m(d) g(d)`. -/
def cswHVec (d : K) : K × K × K :=
  add3 (cswUnV d) (smul3 (ofNat K 2 * cswM d) (cswCorrG d))

/-- Copy-parity reflected witness `h'(d) = (h_0, h_1, -h_2)`. -/
def cswJVec (d : K) : K × K × K :=
  ((cswHVec d).1, (cswHVec d).2.1, -(cswHVec d).2.2)

/-- Positivity of `H(d) = 2d⁴ - 3d³ + d² - 8d - 8` for all `d ≥ 4`. -/
theorem cswExpH_pos {d : K} (hd : ofNat K 4 ≤ d) : 0 < cswExpH d := by
  let x : K := d - ofNat K 4
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 4 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
  have h29 : ofNat K 29 = ofNat K 4 * ofNat K 8 - ofNat K 3 := by
    rw [← ofNat_mul, ← ofNat_sub (by decide)]
  have h157 : ofNat K 157 = ofNat K 4 * ofNat K 4 * ofNat K 8 + ofNat K 29 := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add]
  have h368 : ofNat K 368 = ofNat K 157 + ofNat K 157 + ofNat K 29 + ofNat K 29 - ofNat K 4 := by
    rw [← ofNat_add, ← ofNat_add, ← ofNat_add, ← ofNat_sub (by decide)]
  have h296 : ofNat K 296 = ofNat K 157 + ofNat K 157 - ofNat K 8 - ofNat K 8 - ofNat K 2 := by
    rw [← ofNat_add, ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
  have hshift : cswExpH d =
      ofNat K 296 + ofNat K 368 * x + ofNat K 157 * (x * x) +
      ofNat K 29 * (x * x * x) + ofNat K 2 * (x * x * x * x) := by
    simp only [cswExpH]; grind
  rw [hshift]
  exact add_pos_nonneg'
    (add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 368) hx))
        (mul_nonneg (ofNat_nonneg 157) hx2))
      (mul_nonneg (ofNat_nonneg 29) hx3))
    (mul_nonneg (ofNat_nonneg 2) hx4)

/-- Small-branch two-sided row-cone upper certificate (`4 ≤ d ≤ 9`, v1.39.0 Section 2):
- `w_0(d) = r_0(d) ι - β(d) Y_d = (1, 1/2, w_2)` with `w_2 > 0` (so `w_0 ≥ |t|` entrywise),
- `0 < β(d) ≤ 2 r_0(d) / d` (equivalently `d² - 10d + 4 ≤ 0`), giving `r_0 ι ± w_0 ∈ C`. -/
theorem exact_rate_upper_small_branch {d : K} (hd4 : ofNat K 4 ≤ d) (hd9 : d ≤ ofNat K 9) :
    0 < cswBetaSmall d ∧
    cswBetaSmall d ≤ ofNat K 2 * cswRateSmall d / d ∧
    (cswDualWSmall d).1 = 1 ∧
    (cswDualWSmall d).2.1 = 1 / ofNat K 2 ∧
    0 < (cswDualWSmall d).2.2 := by
  have ⟨hd0, _, hd2, _⟩ := csw_d_ge4_aux hd4
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  have h3ne : (ofNat K 3 : K) ≠ 0 := ne_of_gt h3pos
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h9 : ofNat K 9 = ofNat K 6 + ofNat K 3 := by rw [← ofNat_add]
  have h10 : ofNat K 10 = ofNat K 9 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have ha1 : cswParamA d + 1 = ofNat K 3 * d / (d - ofNat K 2) := by
    simp only [cswParamA]
    symm; rw [div_eq_iff' hd2ne, right_distrib, one_mul', div_mul_cancel hd2ne]; grind
  have hbeta_eq : cswBetaSmall d = (d - ofNat K 2) / (ofNat K 6 * d) := by
    simp only [cswBetaSmall, ha1]
    rw [mul_div_assoc, div_eq_div_iff (div_ne_zero' (mul_ne_zero h2ne (mul_ne_zero h3ne hdne)) hd2ne)
      (mul_ne_zero (ofNat_ne_zero (by decide)) hdne)]
    rw [one_mul', mul_comm (d - ofNat K 2), div_mul_cancel hd2ne]; grind
  have hbeta_pos : 0 < cswBetaSmall d := by
    rw [hbeta_eq]; exact div_pos hd2 (mul_pos (ofNat_pos (by decide)) hd0)
  have hquad_nonpos : d * d - ofNat K 10 * d + ofNat K 4 ≤ 0 := by
    have h49 : (d - ofNat K 4) * (ofNat K 9 - d) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hd4) (sub_nonneg.mpr hd9)
    have h13 : ofNat K 13 = ofNat K 9 + ofNat K 4 := by rw [← ofNat_add]
    have h36 : ofNat K 36 = ofNat K 9 * ofNat K 4 := by rw [← ofNat_mul]
    have h32 : ofNat K 32 = ofNat K 36 - ofNat K 4 := by rw [← ofNat_sub (by decide)]
    have hid : -(d * d - ofNat K 10 * d + ofNat K 4) =
        (d - ofNat K 4) * (ofNat K 9 - d) + ofNat K 3 * (ofNat K 9 - d) + ofNat K 5 := by
      have h5 : ofNat K 5 = ofNat K 3 + ofNat K 2 := by rw [← ofNat_add]
      grind
    have hneg_pos : 0 ≤ -(d * d - ofNat K 10 * d + ofNat K 4) := by
      rw [hid]
      exact add_nonneg'
        (add_nonneg' h49 (mul_nonneg (ofNat_nonneg 3) (sub_nonneg.mpr hd9)))
        (ofNat_nonneg 5)
    have h := neg_le_neg hneg_pos; rwa [neg_neg, neg_zero] at h
  have hbeta_le : cswBetaSmall d ≤ ofNat K 2 * cswRateSmall d / d := by
    rw [hbeta_eq, cswRateSmall, mul_div_assoc, div_div _ _ _ (mul_ne_zero h3ne hdne) hdne]
    rw [div_le_iff (mul_pos (ofNat_pos (by decide)) hd0), div_mul_eq_mul_div,
      le_div_iff (mul_pos (mul_pos h3pos hd0) hd0)]
    apply sub_nonneg.mp
    have hid : ofNat K 2 * (ofNat K 2 * d - 1) * (ofNat K 6 * d) -
        (d - ofNat K 2) * (ofNat K 3 * d * d) =
        ofNat K 3 * d * (-(d * d - ofNat K 10 * d + ofNat K 4)) := by grind
    rw [hid]
    have hneg : 0 ≤ -(d * d - ofNat K 10 * d + ofNat K 4) := by
      have := neg_le_neg hquad_nonpos; rwa [neg_zero] at this
    exact mul_nonneg (mul_nonneg (le_of_lt h3pos) (le_of_lt hd0)) hneg
  have hw1 : (cswDualWSmall d).1 = 1 := by
    simp only [cswDualWSmall, add3, smul3, cswRateSmall, cswRowI, cswRowY, hbeta_eq]
    rw [mul_one, neg_mul, div_mul_div _ _ _ _ (mul_ne_zero (ofNat_ne_zero (by decide)) hdne) hd2ne,
      neg_div',
      div_add_div _ _ _ _ (mul_ne_zero h3ne hdne)
        (mul_ne_zero (mul_ne_zero (ofNat_ne_zero (by decide)) hdne) hd2ne),
      div_eq_iff' (mul_ne_zero (mul_ne_zero h3ne hdne)
        (mul_ne_zero (mul_ne_zero (ofNat_ne_zero (by decide)) hdne) hd2ne))]
    grind
  have hw2 : (cswDualWSmall d).2.1 = 1 / ofNat K 2 := by
    simp only [cswDualWSmall, add3, smul3, cswRateSmall, cswRowI, cswRowY, hbeta_eq]
    rw [mul_one, mul_one, neg_div',
      div_add_div _ _ _ _ (mul_ne_zero h3ne hdne) (mul_ne_zero (ofNat_ne_zero (by decide)) hdne),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h3ne hdne) (mul_ne_zero (ofNat_ne_zero (by decide)) hdne)) h2ne]
    grind
  have hw3 : 0 < (cswDualWSmall d).2.2 := by
    simp only [cswDualWSmall, add3, smul3, cswRateSmall, cswRowI, cswRowY, hbeta_eq]
    rw [mul_one, neg_mul, div_mul_div _ _ _ _ (mul_ne_zero (ofNat_ne_zero (by decide)) hdne) hd2ne]
    have hsub : ∀ p q : K, p + -q = p - q := fun p q => by grind
    rw [hsub, div_sub_div _ _ _ _ (mul_ne_zero h3ne hdne)
      (mul_ne_zero (mul_ne_zero (ofNat_ne_zero (by decide)) hdne) hd2ne)]
    have hnum : (ofNat K 2 * d - 1) * (ofNat K 6 * d * (d - ofNat K 2)) -
        (d - ofNat K 2) * ofNat K 2 * (ofNat K 3 * d) =
        ofNat K 12 * d * (d - ofNat K 2) * (d - 1) := by
      have h12 : ofNat K 12 = ofNat K 6 + ofNat K 6 := by rw [← ofNat_add]
      grind
    rw [hnum]
    exact div_pos
      (mul_pos (mul_pos (mul_pos (ofNat_pos (by decide)) hd0) hd2) (csw_d_ge4_aux hd4).2.1)
      (mul_pos (mul_pos h3pos hd0) (mul_pos (mul_pos (ofNat_pos (by decide)) hd0) hd2))
  exact ⟨hbeta_pos, hbeta_le, hw1, hw2, hw3⟩

/-- Large-branch two-sided row-cone upper certificate (`d ≥ 10`, v1.39.0 Section 2):
- `c(d) > 0` (so `u - t = c Z ∈ C`), `r(d) > 0`,
- `w_0 = -u_0 > 0`, `w_1 = u_1 > 0`, `u_2 > 0`, and `w_2 - u_2 = (d⁵ - d⁴ - 12d³ + 32d² - 32d - 8)/((d-2)H) > 0`
  (so `w ≥ |u|` entrywise),
- Two-sided row-cone identities: `r ι - w = (2r/d) Y` and `r ι + w = (4r/(d(d-1))) X + 2r Z`. -/
theorem exact_rate_upper_large_branch {d : K} (hd : ofNat K 10 ≤ d) :
    0 < cswDualC d ∧ 0 < cswRateLarge d ∧
    (cswDualWLarge d).1 = -(cswDualULarge d).1 ∧
    0 < (cswDualWLarge d).1 ∧
    (cswDualWLarge d).2.1 = (cswDualULarge d).2.1 ∧
    0 < (cswDualWLarge d).2.1 ∧
    0 < (cswDualULarge d).2.2 ∧
    (cswDualULarge d).2.2 < (cswDualWLarge d).2.2 := by
  have hd4 : ofNat K 4 ≤ d := le_trans (ofNat_le_ofNat (by decide)) hd
  have ⟨hd0, hd1, hd2, hL⟩ := csw_d_ge4_aux hd4
  have ⟨_, _, hC, _, _⟩ := cswABC_pos_and_order hd4
  have hH : 0 < cswExpH d := cswExpH_pos hd4
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have hLne : cswL d ≠ 0 := ne_of_gt hL
  have hHne : cswExpH d ≠ 0 := ne_of_gt hH
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  let x : K := d - ofNat K 10
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 10 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  have hx5 : 0 ≤ x * x * x * x * x := mul_nonneg hx4 hx
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
  have h10 : ofNat K 10 = ofNat K 8 + ofNat K 2 := by rw [← ofNat_add]
  have hquad_pos : 0 < d * d - ofNat K 10 * d + ofNat K 4 := by
    have hq : d * d - ofNat K 10 * d + ofNat K 4 = x * x + ofNat K 10 * x + ofNat K 4 := by grind
    rw [hq]
    exact add_nonneg_pos' (add_nonneg' hx2 (mul_nonneg (ofNat_nonneg 10) hx)) (ofNat_pos (by decide))
  have hc_pos : 0 < cswDualC d :=
    div_pos (mul_pos (mul_pos hd0 hd1) hquad_pos) (mul_pos h2pos hH)
  have hr_pos : 0 < cswRateLarge d :=
    div_pos (mul_pos (mul_pos (ofNat_pos (by decide)) hd0) (add_pos' hL h2pos)) (mul_pos h2pos hH)
  have hw0_eq : (cswDualWLarge d).1 = -(cswDualULarge d).1 := by
    simp only [cswDualWLarge, cswDualULarge, cswOmega, add3, smul3, cswRowI, cswRowY, cswObj, cswRowZ,
      cswRateLarge, cswDualC, cswA]
    have hlhs : 1 + -(ofNat K 2 / d) * (-(ofNat K 2 * (d + 1)) / (d - ofNat K 2)) =
        (d * (d - ofNat K 2) + ofNat K 2 * (ofNat K 2 * (d + 1))) / (d * (d - ofNat K 2)) := by
      rw [← neg_div', neg_mul_neg, div_mul_div _ _ _ _ hdne hd2ne, eq_comm,
        div_eq_iff' (mul_ne_zero hdne hd2ne), right_distrib, one_mul',
        div_mul_cancel (mul_ne_zero hdne hd2ne)]
    have hrhs : -(1 : K) + d * (d - 1) * (d * d - ofNat K 10 * d + ofNat K 4) / (ofNat K 2 * cswExpH d) *
        ((cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) / cswL d) =
        (-(ofNat K 2 * cswExpH d * cswL d) +
          d * (d - 1) * (d * d - ofNat K 10 * d + ofNat K 4) *
            (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2)) /
        (ofNat K 2 * cswExpH d * cswL d) := by
      rw [div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne) hLne, eq_comm,
        div_eq_iff' (mul_ne_zero (mul_ne_zero h2ne hHne) hLne), right_distrib, neg_mul, one_mul',
        div_mul_cancel (mul_ne_zero (mul_ne_zero h2ne hHne) hLne)]
    rw [hlhs, hrhs, neg_div', div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne) (mul_ne_zero hdne hd2ne),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hHne) (mul_ne_zero hdne hd2ne))
        (mul_ne_zero (mul_ne_zero h2ne hHne) hLne)]
    simp only [cswL, cswExpH]; grind
  have hw0_pos : 0 < (cswDualWLarge d).1 := by
    simp only [cswDualWLarge, cswOmega, add3, smul3, cswRowI, cswRowY]
    rw [← neg_div', neg_mul_neg]
    exact mul_pos hr_pos (add_pos' zero_lt_one
      (mul_pos (div_pos h2pos hd0) (div_pos (mul_pos h2pos (add_pos' hd0 zero_lt_one)) hd2)))
  have hw1_eq : (cswDualWLarge d).2.1 = (cswDualULarge d).2.1 := by
    simp only [cswDualWLarge, cswDualULarge, cswOmega, add3, smul3, cswRowI, cswRowY, cswObj, cswRowZ,
      cswRateLarge, cswDualC, cswB]
    have hlhs : 1 + -(ofNat K 2 / d) * 1 = (d - ofNat K 2) / d := by
      rw [mul_one, eq_comm, div_eq_iff' hdne, right_distrib, one_mul', neg_mul,
        div_mul_cancel hdne]; grind
    rw [hlhs, div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne) hdne,
      div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne) hLne,
      div_add_div _ _ _ _ h2ne (mul_ne_zero (mul_ne_zero h2ne hHne) hLne),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hHne) hdne)
        (mul_ne_zero h2ne (mul_ne_zero (mul_ne_zero h2ne hHne) hLne))]
    simp only [cswL, cswExpH]; grind
  have hw1_pos : 0 < (cswDualWLarge d).2.1 := by
    simp only [cswDualWLarge, cswOmega, add3, smul3, cswRowI, cswRowY]
    rw [mul_one, show (1 : K) + -(ofNat K 2 / d) = (d - ofNat K 2) / d by
      rw [show (1 : K) = d / d by rw [div_self hdne], neg_div', ← add_div]; congr 1; grind]
    exact mul_pos hr_pos (div_pos hd2 hd0)
  have hu2_pos : 0 < (cswDualULarge d).2.2 := by
    simp only [cswDualULarge, add3, smul3, cswObj, cswRowZ]
    rw [zero_add']; exact mul_pos hc_pos hC
  have hw2_gt_u2 : (cswDualULarge d).2.2 < (cswDualWLarge d).2.2 := by
    apply sub_pos.mp
    have hdiff : (cswDualWLarge d).2.2 - (cswDualULarge d).2.2 =
        (d * d * d * d * d - d * d * d * d - ofNat K 12 * (d * d * d) +
          ofNat K 32 * (d * d) - ofNat K 32 * d - ofNat K 8) / ((d - ofNat K 2) * cswExpH d) := by
      simp only [cswDualWLarge, cswDualULarge, cswOmega, add3, smul3, cswRowI, cswRowY, cswObj,
        cswRowZ, cswRateLarge, cswDualC, cswC]
      have hlhs : 1 + -(ofNat K 2 / d) * (ofNat K 2 / (d - ofNat K 2)) =
          (d * (d - ofNat K 2) - ofNat K 2 * ofNat K 2) / (d * (d - ofNat K 2)) := by
        rw [neg_mul, div_mul_div _ _ _ _ hdne hd2ne, eq_comm,
          div_eq_iff' (mul_ne_zero hdne hd2ne), right_distrib, one_mul', neg_mul,
          div_mul_cancel (mul_ne_zero hdne hd2ne)]; grind
      rw [zero_add', hlhs,
        div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne) (mul_ne_zero hdne hd2ne),
        div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne) hLne]
      have hhd1 : d - 1 ≠ 0 := ne_of_gt hd1
      have hcomm :
          ofNat K 3 * d * (cswL d + ofNat K 2) * (d * (d - ofNat K 2) - ofNat K 2 * ofNat K 2) /
            (ofNat K 2 * cswExpH d * (d * (d - ofNat K 2))) =
          ofNat K 3 * d * (cswL d + ofNat K 2) * (d * (d - ofNat K 2) - ofNat K 2 * ofNat K 2) * (d - 1) /
            (ofNat K 2 * cswExpH d * cswL d) := by
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hHne) (mul_ne_zero hdne hd2ne))
          (mul_ne_zero (mul_ne_zero h2ne hHne) hLne)]
        simp only [cswL]; grind
      rw [hcomm, ← sub_div,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hHne) hLne) (mul_ne_zero hd2ne hHne)]
      have h12 : ofNat K 12 = ofNat K 10 + ofNat K 2 := by rw [← ofNat_add]
      have h32 : ofNat K 32 = ofNat K 4 * ofNat K 8 := by rw [← ofNat_mul]
      have hnum_eq :
          (ofNat K 3 * d * (cswL d + ofNat K 2) * (d * (d - ofNat K 2) - ofNat K 2 * ofNat K 2) * (d - 1) -
            d * (d - 1) * (d * d - ofNat K 10 * d + ofNat K 4) * (cswL d - ofNat K 2)) * (d - ofNat K 2) =
          (d * d * d * d * d - d * d * d * d - ofNat K 12 * (d * d * d) +
            ofNat K 32 * (d * d) - ofNat K 32 * d - ofNat K 8) * (ofNat K 2 * cswL d) := by
        simp only [cswL]; grind
      calc
        (ofNat K 3 * d * (cswL d + ofNat K 2) * (d * (d - ofNat K 2) - ofNat K 2 * ofNat K 2) * (d - 1) -
            d * (d - 1) * (d * d - ofNat K 10 * d + ofNat K 4) * (cswL d - ofNat K 2)) *
          ((d - ofNat K 2) * cswExpH d)
            = ((ofNat K 3 * d * (cswL d + ofNat K 2) * (d * (d - ofNat K 2) - ofNat K 2 * ofNat K 2) * (d - 1) -
                d * (d - 1) * (d * d - ofNat K 10 * d + ofNat K 4) * (cswL d - ofNat K 2)) *
              (d - ofNat K 2)) * cswExpH d := by grind
        _ = ((d * d * d * d * d - d * d * d * d - ofNat K 12 * (d * d * d) +
              ofNat K 32 * (d * d) - ofNat K 32 * d - ofNat K 8) * (ofNat K 2 * cswL d)) * cswExpH d := by
            rw [hnum_eq]
        _ = (d * d * d * d * d - d * d * d * d - ofNat K 12 * (d * d * d) +
              ofNat K 32 * (d * d) - ofNat K 32 * d - ofNat K 8) *
            (ofNat K 2 * cswExpH d * cswL d) := by grind
    rw [hdiff]
    have hpoly : d * d * d * d * d - d * d * d * d - ofNat K 12 * (d * d * d) +
        ofNat K 32 * (d * d) - ofNat K 32 * d - ofNat K 8 =
        ofNat K 80872 + ofNat K 43008 * x + ofNat K 9072 * (x * x) +
        ofNat K 948 * (x * x * x) + ofNat K 49 * (x * x * x * x) + x * x * x * x * x := by
      rw [hdx]
      have c4 : ofNat K 49 = ofNat K 5 * ofNat K 10 - 1 := by
        rw [← ofNat_mul, ← ofNat_one, ← ofNat_sub (by decide)]
      have c3 : ofNat K 948 = ofNat K 10 * ofNat K 10 * ofNat K 10 - ofNat K 4 * ofNat K 10 - ofNat K 12 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
      have c2 : ofNat K 9072 = ofNat K 10 * ofNat K 10 * ofNat K 10 * ofNat K 10 -
          ofNat K 6 * ofNat K 10 * ofNat K 10 - ofNat K 36 * ofNat K 10 + ofNat K 32 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul,
          ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_add]
      have c1 : ofNat K 43008 = ofNat K 5 * ofNat K 10 * ofNat K 10 * ofNat K 10 * ofNat K 10 -
          ofNat K 4 * ofNat K 10 * ofNat K 10 * ofNat K 10 - ofNat K 36 * ofNat K 10 * ofNat K 10 +
          ofNat K 64 * ofNat K 10 - ofNat K 32 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul,
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul,
          ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_sub (by decide)]
      have c0 : ofNat K 80872 = ofNat K 10 * ofNat K 10 * ofNat K 10 * ofNat K 10 * ofNat K 10 -
          ofNat K 10 * ofNat K 10 * ofNat K 10 * ofNat K 10 -
          ofNat K 12 * ofNat K 10 * ofNat K 10 * ofNat K 10 +
          ofNat K 32 * ofNat K 10 * ofNat K 10 - ofNat K 32 * ofNat K 10 - ofNat K 8 := by
        simp only [← ofNat_mul]
        rw [← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_add,
          ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
      have h5 : ofNat K 5 = ofNat K 3 + ofNat K 2 := by rw [← ofNat_add]
      have h6 : ofNat K 6 = ofNat K 4 + ofNat K 2 := by rw [← ofNat_add]
      have h12 : ofNat K 12 = ofNat K 10 + ofNat K 2 := by rw [← ofNat_add]
      have h32 : ofNat K 32 = ofNat K 4 * ofNat K 8 := by rw [← ofNat_mul]
      have h36 : ofNat K 36 = ofNat K 32 + ofNat K 4 := by rw [← ofNat_add]
      have h64 : ofNat K 64 = ofNat K 32 + ofNat K 32 := by rw [← ofNat_add]
      rw [c4, c3, c2, c1, c0]; grind
    rw [hpoly]
    exact div_pos
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg'
              (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 43008) hx))
              (mul_nonneg (ofNat_nonneg 9072) hx2))
            (mul_nonneg (ofNat_nonneg 948) hx3))
          (mul_nonneg (ofNat_nonneg 49) hx4))
        hx5)
      (mul_pos hd2 hH)
  exact ⟨hc_pos, hr_pos, hw0_eq, hw0_pos, hw1_eq, hw1_pos, hu2_pos, hw2_gt_u2⟩

/-- Lemma 1 of v1.39.0:
1. Algebraic odd-parity induction identity: if `m = (a + b)/2` and `v = (a - b)/2`, then
   `a * A - b * B = m * (A - B) + v * (A + B)` and `a * A + b * B = m * (A + B) + v * (A - B)`,
   proving that `∏ r_i ι_i - ∏ w_i` expands as a nonnegative sum of tensor products of
   `m_i = (r_i ι_i + w_i)/2` and `v_i = (r_i ι_i - w_i)/2` (with an odd number of `v_i`'s).
2. Abstract multi-site row-cone upper bound: if `p ≥ 0`, `∑ p = 1`, `(u - t) · p ≥ 0`,
   `u_i ≤ w_i`, and `(R - w) · p ≥ 0`, then `t · p ≤ R`. -/
theorem lemma1_multisite_row_cone_upper {n : Nat} :
    (∀ a b A B : K,
      a * A - b * B = ((a + b) / ofNat K 2) * (A - B) + ((a - b) / ofNat K 2) * (A + B) ∧
      a * A + b * B = ((a + b) / ofNat K 2) * (A + B) + ((a - b) / ofNat K 2) * (A - B)) ∧
    (∀ (t u w p : Fin n → K) (R : K),
      (∀ i, 0 ≤ p i) → fsum n p = 1 →
      0 ≤ fsum n (fun i => (u i - t i) * p i) →
      (∀ i, u i ≤ w i) →
      0 ≤ fsum n (fun i => (R - w i) * p i) →
      fsum n (fun i => t i * p i) ≤ R) := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  constructor
  · intro a b A B
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_comm, div_eq_iff' h2ne]; grind
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_comm, div_eq_iff' h2ne]; grind
  · intro t u w p R hp hsum hut huw hRw
    have h1 : fsum n (fun i => t i * p i) ≤ fsum n (fun i => u i * p i) := by
      have hd : fsum n (fun i => u i * p i) - fsum n (fun i => t i * p i) =
          fsum n (fun i => (u i - t i) * p i) := by
        rw [← fsum_sub]; apply fsum_congr; intro i; grind
      exact sub_nonneg.mp (by rw [hd]; exact hut)
    have h2' : fsum n (fun i => u i * p i) ≤ fsum n (fun i => w i * p i) :=
      fsum_le_fsum (fun i => mul_le_mul_of_nonneg_right (huw i) (hp i))
    have h3 : fsum n (fun i => w i * p i) ≤ fsum n (fun i => R * p i) := by
      have hd : fsum n (fun i => R * p i) - fsum n (fun i => w i * p i) =
          fsum n (fun i => (R - w i) * p i) := by
        rw [← fsum_sub]; apply fsum_congr; intro i; grind
      exact sub_nonneg.mp (by rw [hd]; exact hRw)
    rw [fsum_mul_left, hsum, mul_one] at h3
    exact le_trans (le_trans h1 h2') h3

/-- Full Section 3 parity-preserving local lower witness for `d ≥ 4` (active for `d ≥ 10`, v1.39.0):
- `R_d g = (0, 1, 0)`, `Y · v = -m < 0`, `R_d h = (X · v, m, Z · v) = |R_d v|`,
- Entrywise strict positivity `h_0 > 0, h_1 > 0, h_2 = m/d > 0`,
- Reflected witness `h' = (h_0, h_1, -h_2)` satisfies `R_d h' > 0` strictly in all three rows,
- Exact mass & objective identities: `t · h' = t · h`, `ι · h = A + B + 2m/d`, `ι · h' = A + B`,
  `t · s = r(d) * (ι · h)`. -/
theorem parity_witness_large_branch_all_d {d : K} (hd : ofNat K 4 ≤ d) :
    0 < cswM d ∧
    dot3 cswRowX (cswCorrG d) = 0 ∧
    dot3 (cswRowY d) (cswCorrG d) = 1 ∧
    dot3 (cswRowZ d) (cswCorrG d) = 0 ∧
    dot3 (cswRowY d) (cswUnV d) = -cswM d ∧
    0 < (cswHVec d).1 ∧ 0 < (cswHVec d).2.1 ∧ (cswHVec d).2.2 = cswM d / d ∧
    0 < dot3 cswRowX (cswJVec d) ∧
    0 < dot3 (cswRowY d) (cswJVec d) ∧
    0 < dot3 (cswRowZ d) (cswJVec d) ∧
    dot3 cswObj (cswJVec d) = dot3 cswObj (cswHVec d) ∧
    dot3 cswRowI (cswHVec d) = cswA d + cswB d + ofNat K 2 * cswM d / d ∧
    dot3 cswRowI (cswJVec d) = cswA d + cswB d ∧
    dot3 cswObj (cswUnS d) = cswRateLarge d * dot3 cswRowI (cswHVec d) := by
  have ⟨hd0, hd1, hd2, hL⟩ := csw_d_ge4_aux hd
  have ⟨hB, hBA, _, _, hAB⟩ := cswABC_pos_and_order hd
  have hA : 0 < cswA d := lt_trans hB hBA
  have hH : 0 < cswExpH d := cswExpH_pos hd
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hd1ne : d - 1 ≠ 0 := ne_of_gt hd1
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have hLne : cswL d ≠ 0 := ne_of_gt hL
  have hHne : cswExpH d ≠ 0 := ne_of_gt hH
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h6pos : (0 : K) < ofNat K 6 := ofNat_pos (by decide)
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  have h3ne : (ofNat K 3 : K) ≠ 0 := ne_of_gt h3pos
  have h6ne : (ofNat K 6 : K) ≠ 0 := ne_of_gt h6pos
  let x : K := d - ofNat K 4
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 4 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  have hx5 : 0 ≤ x * x * x * x * x := mul_nonneg hx4 hx
  have hx6 : 0 ≤ x * x * x * x * x * x := mul_nonneg hx5 hx
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h5 : ofNat K 5 = ofNat K 4 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
  have hm_eq : cswM d =
      (ofNat K 40 + ofNat K 88 * x + ofNat K 56 * (x * x) +
        ofNat K 13 * (x * x * x) + x * x * x * x) / ((d - ofNat K 2) * cswL d) := by
    simp only [cswM, cswParamA, cswA, cswB]
    rw [div_mul_div _ _ _ _ hd2ne hLne, div_sub_div _ _ _ _ (mul_ne_zero hd2ne hLne) hLne,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd2ne hLne) hLne) (mul_ne_zero hd2ne hLne)]
    have h13 : ofNat K 13 = ofNat K 4 * ofNat K 3 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
    have h40 : ofNat K 40 = ofNat K 13 * ofNat K 3 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
    have h56 : ofNat K 56 = ofNat K 40 + ofNat K 13 + ofNat K 3 := by rw [← ofNat_add, ← ofNat_add]
    have h88 : ofNat K 88 = ofNat K 40 + ofNat K 40 + ofNat K 8 := by rw [← ofNat_add, ← ofNat_add]
    simp only [cswL]; grind
  have hm_pos : 0 < cswM d := by
    rw [hm_eq]
    exact div_pos
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 88) hx))
            (mul_nonneg (ofNat_nonneg 56) hx2))
          (mul_nonneg (ofNat_nonneg 13) hx3))
        hx4)
      (mul_pos hd2 hL)
  have hXg : dot3 cswRowX (cswCorrG d) = 0 := by
    simp only [dot3, cswRowX, cswCorrG]
    rw [one_mul', one_mul', neg_mul, one_mul', neg_div',
      div_add_div _ _ _ _ (mul_ne_zero h6ne hdne) (mul_ne_zero h3ne hdne),
      div_add_div _ _ _ _ (mul_ne_zero (mul_ne_zero h6ne hdne) (mul_ne_zero h3ne hdne))
        (mul_ne_zero h2ne hdne),
      div_eq_iff' (mul_ne_zero (mul_ne_zero (mul_ne_zero h6ne hdne) (mul_ne_zero h3ne hdne))
        (mul_ne_zero h2ne hdne))]
    grind
  have hYg : dot3 (cswRowY d) (cswCorrG d) = 1 := by
    simp only [dot3, cswRowY, cswCorrG]
    rw [one_mul', ← neg_div', ← neg_div', neg_mul_neg,
      div_mul_div _ _ _ _ hd2ne (mul_ne_zero h6ne hdne),
      div_mul_div _ _ _ _ hd2ne (mul_ne_zero h2ne hdne),
      div_add_div _ _ _ _ (mul_ne_zero hd2ne (mul_ne_zero h6ne hdne)) (mul_ne_zero h3ne hdne),
      div_add_div _ _ _ _
        (mul_ne_zero (mul_ne_zero hd2ne (mul_ne_zero h6ne hdne)) (mul_ne_zero h3ne hdne))
        (mul_ne_zero hd2ne (mul_ne_zero h2ne hdne)),
      div_eq_iff' (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hd2ne (mul_ne_zero h6ne hdne)) (mul_ne_zero h3ne hdne))
        (mul_ne_zero hd2ne (mul_ne_zero h2ne hdne)))]
    grind
  have hZg : dot3 (cswRowZ d) (cswCorrG d) = 0 := by
    simp only [dot3, cswRowZ, cswCorrG, cswA, cswB, cswC]
    rw [div_mul_div _ _ _ _ hLne (mul_ne_zero h6ne hdne),
      div_mul_div _ _ _ _ hLne (mul_ne_zero h3ne hdne),
      div_mul_div _ _ _ _ hLne (mul_ne_zero h2ne hdne),
      div_add_div _ _ _ _ (mul_ne_zero hLne (mul_ne_zero h6ne hdne))
        (mul_ne_zero hLne (mul_ne_zero h3ne hdne)),
      div_add_div _ _ _ _
        (mul_ne_zero (mul_ne_zero hLne (mul_ne_zero h6ne hdne)) (mul_ne_zero hLne (mul_ne_zero h3ne hdne)))
        (mul_ne_zero hLne (mul_ne_zero h2ne hdne)),
      div_eq_iff' (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hLne (mul_ne_zero h6ne hdne)) (mul_ne_zero hLne (mul_ne_zero h3ne hdne)))
        (mul_ne_zero hLne (mul_ne_zero h2ne hdne)))]
    simp only [cswL]; grind
  have hYv : dot3 (cswRowY d) (cswUnV d) = -cswM d := by
    simp only [dot3, cswRowY, cswUnV, cswM, cswParamA]
    rw [mul_zero, add_zero, one_mul', ← neg_div', neg_mul]; grind
  have hm_simple : cswM d = (d + 1) * (d * d - ofNat K 2 * d - ofNat K 4) / cswL d := by
    simp only [cswM, cswParamA, cswA, cswB]
    rw [div_mul_div _ _ _ _ hd2ne hLne, div_sub_div _ _ _ _ (mul_ne_zero hd2ne hLne) hLne,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hd2ne hLne) hLne) hLne]
    simp only [cswL]; grind
  have hh0_pos : 0 < (cswHVec d).1 := by
    have hh0_eq : (cswHVec d).1 =
        (ofNat K 108 + ofNat K 128 * x + ofNat K 52 * (x * x) +
          ofNat K 11 * (x * x * x) + x * x * x * x) /
        (ofNat K 3 * d * cswL d) := by
      simp only [cswHVec, add3, smul3, cswUnV, cswCorrG, hm_simple, cswB]
      rw [mul_div_assoc (ofNat K 2), div_mul_div _ _ _ _ hLne (mul_ne_zero h6ne hdne),
        div_add_div _ _ _ _ hLne (mul_ne_zero hLne (mul_ne_zero h6ne hdne)),
        div_eq_div_iff (mul_ne_zero hLne (mul_ne_zero hLne (mul_ne_zero h6ne hdne)))
          (mul_ne_zero (mul_ne_zero h3ne hdne) hLne)]
      have h11 : ofNat K 11 = ofNat K 8 + ofNat K 3 := by rw [← ofNat_add]
      have h52 : ofNat K 52 = ofNat K 4 * ofNat K 11 + ofNat K 8 := by rw [← ofNat_mul, ← ofNat_add]
      have h108 : ofNat K 108 = ofNat K 52 + ofNat K 52 + ofNat K 4 := by rw [← ofNat_add, ← ofNat_add]
      have h128 : ofNat K 128 = ofNat K 108 + ofNat K 11 + ofNat K 8 + 1 := by
        rw [← ofNat_add, ← ofNat_add, ← ofNat_one, ← ofNat_add]
      simp only [cswL]; grind
    rw [hh0_eq]
    exact div_pos
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 128) hx))
            (mul_nonneg (ofNat_nonneg 52) hx2))
          (mul_nonneg (ofNat_nonneg 11) hx3))
        hx4)
      (mul_pos (mul_pos h3pos hd0) hL)
  have hh1_pos : 0 < (cswHVec d).2.1 := by
    simp only [cswHVec, add3, smul3, cswUnV, cswCorrG]
    exact add_pos' hA (mul_pos (mul_pos h2pos hm_pos) (div_pos hd1 (mul_pos h3pos hd0)))
  have hh2_eq : (cswHVec d).2.2 = cswM d / d := by
    simp only [cswHVec, add3, smul3, cswUnV, cswCorrG]
    rw [zero_add', mul_div_assoc, mul_one, div_eq_div_iff (mul_ne_zero h2ne hdne) hdne]; grind
  have hh2_pos : 0 < (cswHVec d).2.2 := by rw [hh2_eq]; exact div_pos hm_pos hd0
  have hXh : dot3 cswRowX (cswHVec d) = cswA d + cswB d := by
    have hlin : dot3 cswRowX (cswHVec d) = dot3 cswRowX (cswUnV d) + ofNat K 2 * cswM d * dot3 cswRowX (cswCorrG d) := by
      simp only [dot3, cswHVec, add3, smul3]; grind
    rw [hlin, hXg, mul_zero, add_zero]
    simp only [dot3, cswRowX, cswUnV]; grind
  have hXj_pos : 0 < dot3 cswRowX (cswJVec d) := by
    have hdiff : dot3 cswRowX (cswJVec d) = dot3 cswRowX (cswHVec d) + ofNat K 2 * (cswHVec d).2.2 := by
      simp only [dot3, cswRowX, cswJVec]; grind
    rw [hdiff, hXh]
    exact add_pos' hAB (mul_pos h2pos hh2_pos)
  have hYh : dot3 (cswRowY d) (cswHVec d) = cswM d := by
    have hlin : dot3 (cswRowY d) (cswHVec d) =
        dot3 (cswRowY d) (cswUnV d) + ofNat K 2 * cswM d * dot3 (cswRowY d) (cswCorrG d) := by
      simp only [dot3, cswHVec, add3, smul3]; grind
    rw [hlin, hYv, hYg, mul_one]; grind
  have hYj_pos : 0 < dot3 (cswRowY d) (cswJVec d) := by
    have hdiff : dot3 (cswRowY d) (cswJVec d) =
        cswM d * ((d * d - ofNat K 2 * d - ofNat K 4) / (d * (d - ofNat K 2))) := by
      have hrel : dot3 (cswRowY d) (cswJVec d) =
          dot3 (cswRowY d) (cswHVec d) - ofNat K 2 * (ofNat K 2 / (d - ofNat K 2)) * (cswHVec d).2.2 := by
        simp only [dot3, cswRowY, cswJVec]; grind
      rw [hrel, hYh, hh2_eq, mul_div_assoc (ofNat K 2), div_mul_div _ _ _ _ hd2ne hdne]
      have hm1 : cswM d = cswM d * (d * (d - ofNat K 2)) / (d * (d - ofNat K 2)) := by
        symm; exact mul_div_cancel (mul_ne_zero hdne hd2ne)
      rw [mul_div_assoc (cswM d), hm1,
        div_sub_div _ _ _ _ (mul_ne_zero hdne hd2ne) (mul_ne_zero hd2ne hdne),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hdne hd2ne) (mul_ne_zero hd2ne hdne))
          (mul_ne_zero hdne hd2ne)]
      grind
    rw [hdiff]
    have hq_pos : 0 < d * d - ofNat K 2 * d - ofNat K 4 := by
      have hq : d * d - ofNat K 2 * d - ofNat K 4 = x * x + ofNat K 6 * x + ofNat K 4 := by grind
      rw [hq]
      exact add_nonneg_pos' (add_nonneg' hx2 (mul_nonneg (ofNat_nonneg 6) hx)) (ofNat_pos (by decide))
    exact mul_pos hm_pos (div_pos hq_pos (mul_pos hd0 hd2))
  have hZh : dot3 (cswRowZ d) (cswHVec d) = cswA d * cswB d + cswB d * cswA d := by
    have hlin : dot3 (cswRowZ d) (cswHVec d) =
        dot3 (cswRowZ d) (cswUnV d) + ofNat K 2 * cswM d * dot3 (cswRowZ d) (cswCorrG d) := by
      simp only [dot3, cswHVec, add3, smul3]; grind
    rw [hlin, hZg, mul_zero, add_zero]
    simp only [dot3, cswRowZ, cswUnV]; grind
  have hZj_pos : 0 < dot3 (cswRowZ d) (cswJVec d) := by
    have hrel : dot3 (cswRowZ d) (cswJVec d) =
        ofNat K 2 * (d + 1) *
          (ofNat K 472 + ofNat K 1000 * x + ofNat K 892 * (x * x) +
            ofNat K 432 * (x * x * x) + ofNat K 118 * (x * x * x * x) +
            ofNat K 17 * (x * x * x * x * x) + x * x * x * x * x * x) /
        (d * cswL d * cswL d) := by
      have h1 : dot3 (cswRowZ d) (cswJVec d) =
          dot3 (cswRowZ d) (cswHVec d) - ofNat K 2 * cswC d * (cswHVec d).2.2 := by
        simp only [dot3, cswRowZ, cswJVec]; grind
      rw [h1, hZh, hh2_eq, hm_simple]
      simp only [cswA, cswB, cswC]
      rw [div_mul_div _ _ _ _ hLne hLne, div_mul_div _ _ _ _ hLne hLne, ← add_div,
        div_div _ _ _ hLne hdne, mul_div_assoc (ofNat K 2),
        div_mul_div _ _ _ _ hLne (mul_ne_zero hLne hdne)]
      have hcomm1 :
          ((cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) * (cswL d - d * d + d + ofNat K 2) +
            (cswL d - d * d + d + ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2)) /
            (cswL d * cswL d) =
          (d * ((cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) * (cswL d - d * d + d + ofNat K 2) +
            (cswL d - d * d + d + ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2))) /
            (d * cswL d * cswL d) := by
        rw [div_eq_div_iff (mul_ne_zero hLne hLne) (mul_ne_zero (mul_ne_zero hdne hLne) hLne)]; grind
      have hcomm2 :
          ofNat K 2 * (cswL d - ofNat K 2) * ((d + 1) * (d * d - ofNat K 2 * d - ofNat K 4)) /
            (cswL d * (cswL d * d)) =
          ofNat K 2 * (cswL d - ofNat K 2) * ((d + 1) * (d * d - ofNat K 2 * d - ofNat K 4)) /
            (d * cswL d * cswL d) := by
        congr 1; grind
      rw [hcomm1, hcomm2, ← sub_div]
      congr 1
      have h17 : ofNat K 17 = ofNat K 8 + ofNat K 8 + 1 := by rw [← ofNat_add, ← ofNat_one, ← ofNat_add]
      have h118 : ofNat K 118 = ofNat K 6 * ofNat K 17 + ofNat K 8 + ofNat K 8 := by
        rw [← ofNat_mul, ← ofNat_add, ← ofNat_add]
      have h40 : ofNat K 40 = ofNat K 5 * ofNat K 8 := by rw [← ofNat_mul]
      have h432 : ofNat K 432 = ofNat K 4 * ofNat K 118 - ofNat K 40 := by
        rw [← ofNat_mul, ← ofNat_sub (by decide)]
      have h472 : ofNat K 472 = ofNat K 432 + ofNat K 40 := by rw [← ofNat_add]
      have h892 : ofNat K 892 = ofNat K 472 + ofNat K 432 - ofNat K 8 - ofNat K 4 := by
        rw [← ofNat_add, ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
      have h1000 : ofNat K 1000 = ofNat K 892 + ofNat K 118 - ofNat K 8 - ofNat K 2 := by
        rw [← ofNat_add, ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
      simp only [cswL]; grind
    rw [hrel]
    exact div_pos
      (mul_pos (mul_pos h2pos (add_pos' hd0 zero_lt_one))
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg'
              (add_pos_nonneg'
                (add_pos_nonneg'
                  (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 1000) hx))
                  (mul_nonneg (ofNat_nonneg 892) hx2))
                (mul_nonneg (ofNat_nonneg 432) hx3))
              (mul_nonneg (ofNat_nonneg 118) hx4))
            (mul_nonneg (ofNat_nonneg 17) hx5))
          hx6))
      (mul_pos (mul_pos hd0 hL) hL)
  have hth_eq : dot3 cswObj (cswJVec d) = dot3 cswObj (cswHVec d) := by
    simp only [dot3, cswObj, cswJVec]; grind
  have hIg : dot3 (cswRowI (K := K)) (cswCorrG d) = 1 / d := by
    simp only [dot3, cswRowI, cswCorrG]
    rw [one_mul', one_mul', one_mul',
      div_add_div _ _ _ _ (mul_ne_zero h6ne hdne) (mul_ne_zero h3ne hdne),
      div_add_div _ _ _ _ (mul_ne_zero (mul_ne_zero h6ne hdne) (mul_ne_zero h3ne hdne))
        (mul_ne_zero h2ne hdne),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h6ne hdne) (mul_ne_zero h3ne hdne))
        (mul_ne_zero h2ne hdne)) hdne]
    grind
  have hIh : dot3 cswRowI (cswHVec d) = cswA d + cswB d + ofNat K 2 * cswM d / d := by
    have hlin : dot3 cswRowI (cswHVec d) =
        dot3 cswRowI (cswUnV d) + ofNat K 2 * cswM d * dot3 cswRowI (cswCorrG d) := by
      simp only [dot3, cswHVec, add3, smul3]; grind
    rw [hlin, hIg, mul_div_assoc, mul_one]
    simp only [dot3, cswRowI, cswUnV]; grind
  have hIj : dot3 cswRowI (cswJVec d) = cswA d + cswB d := by
    have hrel : dot3 cswRowI (cswJVec d) = dot3 cswRowI (cswHVec d) - ofNat K 2 * (cswHVec d).2.2 := by
      simp only [dot3, cswRowI, cswJVec]; grind
    rw [hrel, hIh, hh2_eq, mul_div_assoc]; grind
  have hts_eq : dot3 cswObj (cswUnS d) = cswRateLarge d * dot3 cswRowI (cswHVec d) := by
    rw [hIh]
    simp only [dot3, cswObj, cswUnS, cswRateLarge, cswM, cswParamA, cswA, cswB]
    rw [zero_mul, add_zero, neg_mul, one_mul', neg_neg, div_mul_div _ _ _ _ h2ne hLne, one_mul']
    rw [div_add_div _ _ _ _ hLne (mul_ne_zero h2ne hLne)]
    rw [div_mul_div _ _ _ _ hd2ne hLne, div_sub_div _ _ _ _ (mul_ne_zero hd2ne hLne) hLne]
    rw [mul_div_assoc, div_div _ _ _ (mul_ne_zero (mul_ne_zero hd2ne hLne) hLne) hdne]
    rw [← add_div, div_add_div _ _ _ _ hLne (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2ne hLne) hLne) hdne)]
    rw [div_mul_div _ _ _ _ (mul_ne_zero h2ne hHne)
      (mul_ne_zero hLne (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2ne hLne) hLne) hdne))]
    rw [div_eq_div_iff (mul_ne_zero hLne (mul_ne_zero h2ne hLne))
      (mul_ne_zero (mul_ne_zero h2ne hHne)
        (mul_ne_zero hLne (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2ne hLne) hLne) hdne)))]
    simp only [cswL, cswExpH]; grind
  exact ⟨hm_pos, hXg, hYg, hZg, hYv, hh0_pos, hh1_pos, hh2_eq, hXj_pos, hYj_pos, hZj_pos,
    hth_eq, hIh, hIj, hts_eq⟩


private theorem fpow_nonneg {K : Type} [OrderedField K] {ρ : K} (hρ : 0 ≤ ρ) :
    ∀ k : Nat, 0 ≤ fpow ρ k
  | 0 => le_of_lt zero_lt_one
  | k + 1 => mul_nonneg (fpow_nonneg hρ k) hρ

/-- All-length heterogeneous 4-term tensor lower bound & geometric saturation on `k` repeats
(v1.39.0 Theorem 1 Eq. (2)):
1. If `s, v, h, h'` have total masses `0 ≤ Ms, Mv, Mj ≤ D` (`D > 0`), objective pairings
   `ts = R * D`, `th = tj ≥ |tv|` (`-th ≤ tv ∧ tv ≤ th`), then
   `(ts + tv + th + tj) / (Ms + Mv + D + Mj) ≥ R / 4`.
2. On `k` repeats with `0 ≤ ρ` and `Ms, Mv, Mj ≤ ρ^k * D`, the normalized objective
   is at least `R * (1 - 3 ρ^k)`. -/
theorem parity_witness_four_term_tensor_lower :
    (∀ (D Ms Mv Mj R ts tv th : K),
      0 < D → 0 ≤ Ms → Ms ≤ D → 0 ≤ Mv → Mv ≤ D → 0 ≤ Mj → Mj ≤ D →
      0 ≤ R → ts = R * D → -th ≤ tv → tv ≤ th →
      R / ofNat K 4 ≤ (ts + tv + th + th) / (Ms + Mv + D + Mj)) ∧
    (∀ (D Ms Mv Mj R ts tv th ρ : K) (k : Nat),
      0 < D → 0 ≤ ρ → 0 ≤ Ms → Ms ≤ fpow ρ k * D →
      0 ≤ Mv → Mv ≤ fpow ρ k * D → 0 ≤ Mj → Mj ≤ fpow ρ k * D →
      0 ≤ R → ts = R * D → -th ≤ tv → tv ≤ th →
      R * (1 - ofNat K 3 * fpow ρ k) ≤ (ts + tv + th + th) / (Ms + Mv + D + Mj)) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h4ne : (ofNat K 4 : K) ≠ 0 := ne_of_gt h4pos
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
  have hnum_aux : ∀ (D R ts tv th : K),
      ts = R * D → -th ≤ tv → tv ≤ th → R * D ≤ ts + tv + th + th := by
    intro D R ts tv th hts htv1 htv2
    have h1 : 0 ≤ tv + th := by
      have h := add_le_add_right th htv1
      rwa [neg_add_cancel] at h
    have h2th : 0 ≤ ofNat K 2 * th := by
      have h := add_le_add_right th (le_trans htv1 htv2)
      rw [neg_add_cancel] at h
      have heq : th + th = ofNat K 2 * th := by grind
      rwa [heq] at h
    have hth_nn : 0 ≤ th := by
      have hd := div_nonneg h2th h2pos
      have heq : ofNat K 2 * th / ofNat K 2 = th := by
        rw [mul_comm, mul_div_cancel h2ne]
      rwa [heq] at hd
    have hsum_nn : 0 ≤ tv + th + th := add_nonneg' h1 hth_nn
    rw [hts]
    have h := add_le_add_left (R * D) hsum_nn
    have hr : R * D + (tv + th + th) = R * D + tv + th + th := by grind
    rwa [add_zero, hr] at h
  constructor
  · intro D Ms Mv Mj R ts tv th hD hMs0 hMs hMv0 hMv hMj0 hMj hR hts htv1 htv2
    have hden_pos : 0 < Ms + Mv + D + Mj :=
      add_pos_nonneg' (add_nonneg_pos' (add_nonneg' hMs0 hMv0) hD) hMj0
    have hden_ne : Ms + Mv + D + Mj ≠ 0 := ne_of_gt hden_pos
    have hden_le : Ms + Mv + D + Mj ≤ ofNat K 4 * D := by
      have hsum := add_le_add (add_le_add (add_le_add hMs hMv) (le_refl D)) hMj
      have hr : D + D + D + D = ofNat K 4 * D := by grind
      rwa [hr] at hsum
    have hnum_ge : R * D ≤ ts + tv + th + th := hnum_aux D R ts tv th hts htv1 htv2
    have hcross : R * (Ms + Mv + D + Mj) ≤ (ts + tv + th + th) * ofNat K 4 := by
      have h1 := mul_le_mul_of_nonneg_left hden_le hR
      have h2' := mul_le_mul_of_nonneg_right hnum_ge (ofNat_nonneg 4)
      have heq : R * (ofNat K 4 * D) = R * D * ofNat K 4 := by grind
      rw [heq] at h1
      exact le_trans h1 h2'
    apply sub_nonneg.mp
    rw [div_sub_div _ _ _ _ hden_ne h4ne]
    exact div_nonneg (sub_nonneg.mpr hcross) (mul_pos hden_pos h4pos)
  · intro D Ms Mv Mj R ts tv th ρ k hD hρ hMs0 hMs hMv0 hMv hMj0 hMj hR hts htv1 htv2
    have hden_pos : 0 < Ms + Mv + D + Mj :=
      add_pos_nonneg' (add_nonneg_pos' (add_nonneg' hMs0 hMv0) hD) hMj0
    have hden_ne : Ms + Mv + D + Mj ≠ 0 := ne_of_gt hden_pos
    have hnum_ge : R * D ≤ ts + tv + th + th := hnum_aux D R ts tv th hts htv1 htv2
    have hnum_nn : 0 ≤ ts + tv + th + th := le_trans (mul_nonneg hR (le_of_lt hD)) hnum_ge
    have hpk_nn : 0 ≤ fpow ρ k := fpow_nonneg hρ k
    have hden_le : Ms + Mv + D + Mj ≤ (1 + ofNat K 3 * fpow ρ k) * D := by
      have hsum := add_le_add (add_le_add (add_le_add hMs hMv) (le_refl D)) hMj
      have hr : fpow ρ k * D + fpow ρ k * D + D + fpow ρ k * D =
          (1 + ofNat K 3 * fpow ρ k) * D := by grind
      rwa [hr] at hsum
    cases le_total (1 - ofNat K 3 * fpow ρ k) 0 with
    | inl hneg =>
      have hlhs : R * (1 - ofNat K 3 * fpow ρ k) ≤ 0 := by
        have h := mul_le_mul_of_nonneg_left hneg hR
        rwa [mul_zero] at h
      exact le_trans hlhs (div_nonneg hnum_nn hden_pos)
    | inr hpos =>
      have hfac_nn : 0 ≤ R * (1 - ofNat K 3 * fpow ρ k) := mul_nonneg hR hpos
      have h1 : R * (1 - ofNat K 3 * fpow ρ k) * (Ms + Mv + D + Mj) ≤
          R * (1 - ofNat K 3 * fpow ρ k) * ((1 + ofNat K 3 * fpow ρ k) * D) :=
        mul_le_mul_of_nonneg_left hden_le hfac_nn
      have h2' : R * (1 - ofNat K 3 * fpow ρ k) * ((1 + ofNat K 3 * fpow ρ k) * D) ≤ R * D := by
        apply sub_nonneg.mp
        have hdiff : R * D - R * (1 - ofNat K 3 * fpow ρ k) * ((1 + ofNat K 3 * fpow ρ k) * D) =
            R * D * (ofNat K 9 * (fpow ρ k * fpow ρ k)) := by grind
        rw [hdiff]
        exact mul_nonneg (mul_nonneg hR (le_of_lt hD))
          (mul_nonneg (ofNat_nonneg 9) (mul_nonneg hpk_nn hpk_nn))
      have hcross : R * (1 - ofNat K 3 * fpow ρ k) * (Ms + Mv + D + Mj) ≤ ts + tv + th + th :=
        le_trans (le_trans h1 h2') hnum_ge
      apply sub_nonneg.mp
      have hsub : (ts + tv + th + th) / (Ms + Mv + D + Mj) - R * (1 - ofNat K 3 * fpow ρ k) =
          ((ts + tv + th + th) - R * (1 - ofNat K 3 * fpow ρ k) * (Ms + Mv + D + Mj)) /
            (Ms + Mv + D + Mj) := by
        symm; rw [sub_div, mul_div_cancel hden_ne]
      rw [hsub]
      exact div_nonneg (sub_nonneg.mpr hcross) hden_pos

/-- Exact v1.39.0 evaluations at `d = 6, 7, 8, 9, 10` (`11/18 < 12/19`, `13/21`, `5/8`, `17/27`,
`5415/8506`) and all-dimension strict inequalities:
- `r_0(d) < μ(d)` for all `d ≥ 4`,
- `r_0(d) < r(d) < μ(d)` for all `d ≥ 10`, with exact closed-form differences,
- `0 < 3/4 - r(d) < 3/d` for all `d ≥ 10`. -/
theorem exact_rate_strict_improvements_and_values :
    (cswRateSmall (ofNat K 6) = ofNat K 11 / ofNat K 18 ∧
     ofNat K 11 / ofNat K 18 < ofNat K 12 / ofNat K 19 ∧
     cswRateSmall (ofNat K 7) = ofNat K 13 / ofNat K 21 ∧
     cswRateSmall (ofNat K 8) = ofNat K 5 / ofNat K 8 ∧
     cswRateSmall (ofNat K 9) = ofNat K 17 / ofNat K 27 ∧
     cswRateLarge (ofNat K 10) = ofNat K 5415 / ofNat K 8506) ∧
    (∀ d : K, ofNat K 4 ≤ d → 0 < cswMu d - cswRateSmall d) ∧
    (∀ d : K, ofNat K 10 ≤ d →
      cswRateLarge d - cswRateSmall d =
        (d + 1) * (d * d - ofNat K 10 * d + ofNat K 4) * (d * d - ofNat K 2 * d - ofNat K 4) /
          (ofNat K 6 * d * cswExpH d) ∧
      0 < cswRateLarge d - cswRateSmall d ∧
      cswMu d - cswRateLarge d =
        ofNat K 3 * (d + 1) * (d * d - ofNat K 2 * d - ofNat K 4) * (cswL d + ofNat K 2) /
          ((ofNat K 2 * cswL d + d * d - d + ofNat K 4) * cswExpH d) ∧
      0 < cswMu d - cswRateLarge d ∧
      0 < ofNat K 3 / ofNat K 4 - cswRateLarge d ∧
      ofNat K 3 / ofNat K 4 - cswRateLarge d < ofNat K 3 / d) := by
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
  have h10 : ofNat K 10 = ofNat K 6 + ofNat K 4 := by rw [← ofNat_add]
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide)
  have h6pos : (0 : K) < ofNat K 6 := ofNat_pos (by decide)
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  have h3ne : (ofNat K 3 : K) ≠ 0 := ne_of_gt h3pos
  have h4ne : (ofNat K 4 : K) ≠ 0 := ne_of_gt h4pos
  have h6ne : (ofNat K 6 : K) ≠ 0 := ne_of_gt h6pos
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cswRateSmall]
      rw [div_eq_div_iff (mul_ne_zero h3ne (ofNat_ne_zero (by decide))) (ofNat_ne_zero (by decide))]
      rw [← ofNat_one, ← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · apply sub_pos.mp
      rw [div_sub_div _ _ _ _ (ofNat_ne_zero (by decide)) (ofNat_ne_zero (by decide))]
      have hnum : ofNat K 12 * ofNat K 18 - ofNat K 11 * ofNat K 19 = ofNat K 7 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
      rw [hnum]
      exact div_pos (ofNat_pos (by decide)) (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide)))
    · simp only [cswRateSmall]
      rw [div_eq_div_iff (mul_ne_zero h3ne (ofNat_ne_zero (by decide))) (ofNat_ne_zero (by decide))]
      rw [← ofNat_one, ← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · simp only [cswRateSmall]
      rw [div_eq_div_iff (mul_ne_zero h3ne (ofNat_ne_zero (by decide))) (ofNat_ne_zero (by decide))]
      rw [← ofNat_one, ← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · simp only [cswRateSmall]
      rw [div_eq_div_iff (mul_ne_zero h3ne (ofNat_ne_zero (by decide))) (ofNat_ne_zero (by decide))]
      rw [← ofNat_one, ← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · simp only [cswRateLarge, cswExpH, cswL]
      have hH10 : ofNat K 2 * (ofNat K 10 * ofNat K 10 * ofNat K 10 * ofNat K 10) -
          ofNat K 3 * (ofNat K 10 * ofNat K 10 * ofNat K 10) + ofNat K 10 * ofNat K 10 -
          ofNat K 8 * ofNat K 10 - ofNat K 8 = ofNat K 17012 := by
        simp only [← ofNat_mul]
        rw [← ofNat_sub (by decide), ← ofNat_add, ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
      have hL10 : ofNat K 10 * (ofNat K 10 - 1) * (ofNat K 10 - ofNat K 2) = ofNat K 720 := by
        rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul]
      rw [hH10, hL10, div_eq_div_iff (mul_ne_zero h2ne (ofNat_ne_zero (by decide))) (ofNat_ne_zero (by decide))]
      simp only [← ofNat_add, ← ofNat_mul]
  · intro d hd4
    have ⟨hd0, hd1, hd2, hL⟩ := csw_d_ge4_aux hd4
    have hdne : d ≠ 0 := ne_of_gt hd0
    have hdenMu_pos : 0 < ofNat K 2 * cswL d + d * d - d + ofNat K 4 := by
      have hdd1 : 0 < d * d - d := by
        have h : d * d - d = d * (d - 1) := by grind
        rw [h]; exact mul_pos hd0 hd1
      have hrew : ofNat K 2 * cswL d + d * d - d + ofNat K 4 =
          (ofNat K 2 * cswL d + (d * d - d)) + ofNat K 4 := by grind
      rw [hrew]; exact add_pos' (add_pos' (mul_pos h2pos hL) hdd1) h4pos
    have hdenMu_ne : ofNat K 2 * cswL d + d * d - d + ofNat K 4 ≠ 0 := ne_of_gt hdenMu_pos
    let x : K := d - ofNat K 4
    have hx : 0 ≤ x := sub_nonneg.mpr hd4
    have hdx : d = x + ofNat K 4 := by grind
    have hx2 : 0 ≤ x * x := mul_nonneg hx hx
    have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
    have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
    have hdiff : cswMu d - cswRateSmall d =
        (ofNat K 40 + ofNat K 88 * x + ofNat K 56 * (x * x) +
          ofNat K 13 * (x * x * x) + x * x * x * x) /
        (ofNat K 6 * d * (ofNat K 2 * cswL d + d * d - d + ofNat K 4)) := by
      simp only [cswMu, cswRateSmall]
      rw [div_sub_div _ _ _ _ (mul_ne_zero h2ne hdenMu_ne) (mul_ne_zero h3ne hdne)]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hdenMu_ne) (mul_ne_zero h3ne hdne))
        (mul_ne_zero (mul_ne_zero h6ne hdne) hdenMu_ne)]
      have h13 : ofNat K 13 = ofNat K 4 * ofNat K 3 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
      have h40 : ofNat K 40 = ofNat K 13 * ofNat K 3 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
      have h56 : ofNat K 56 = ofNat K 40 + ofNat K 13 + ofNat K 3 := by rw [← ofNat_add, ← ofNat_add]
      have h88 : ofNat K 88 = ofNat K 40 + ofNat K 40 + ofNat K 8 := by rw [← ofNat_add, ← ofNat_add]
      simp only [cswL]; grind
    rw [hdiff]
    exact div_pos
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 88) hx))
            (mul_nonneg (ofNat_nonneg 56) hx2))
          (mul_nonneg (ofNat_nonneg 13) hx3))
        hx4)
      (mul_pos (mul_pos h6pos hd0) hdenMu_pos)
  · intro d hd10
    have hd4 : ofNat K 4 ≤ d := le_trans (ofNat_le_ofNat (by decide)) hd10
    have ⟨hd0, hd1, hd2, hL⟩ := csw_d_ge4_aux hd4
    have hH : 0 < cswExpH d := cswExpH_pos hd4
    have hdne : d ≠ 0 := ne_of_gt hd0
    have hHne : cswExpH d ≠ 0 := ne_of_gt hH
    have hdenMu_pos : 0 < ofNat K 2 * cswL d + d * d - d + ofNat K 4 := by
      have hdd1 : 0 < d * d - d := by
        have h : d * d - d = d * (d - 1) := by grind
        rw [h]; exact mul_pos hd0 hd1
      have hrew : ofNat K 2 * cswL d + d * d - d + ofNat K 4 =
          (ofNat K 2 * cswL d + (d * d - d)) + ofNat K 4 := by grind
      rw [hrew]; exact add_pos' (add_pos' (mul_pos h2pos hL) hdd1) h4pos
    have hdenMu_ne : ofNat K 2 * cswL d + d * d - d + ofNat K 4 ≠ 0 := ne_of_gt hdenMu_pos
    let x : K := d - ofNat K 10
    have hx : 0 ≤ x := sub_nonneg.mpr hd10
    have hdx : d = x + ofNat K 10 := by grind
    have hx2 : 0 ≤ x * x := mul_nonneg hx hx
    have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
    have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
    have hq1_pos : 0 < d * d - ofNat K 10 * d + ofNat K 4 := by
      have hq : d * d - ofNat K 10 * d + ofNat K 4 = x * x + ofNat K 10 * x + ofNat K 4 := by grind
      rw [hq]
      exact add_nonneg_pos' (add_nonneg' hx2 (mul_nonneg (ofNat_nonneg 10) hx)) h4pos
    have hq2_pos : 0 < d * d - ofNat K 2 * d - ofNat K 4 := by
      have h18 : ofNat K 18 = ofNat K 10 + ofNat K 8 := by rw [← ofNat_add]
      have h76 : ofNat K 76 = ofNat K 4 * ofNat K 18 + ofNat K 4 := by rw [← ofNat_mul, ← ofNat_add]
      have hq : d * d - ofNat K 2 * d - ofNat K 4 = x * x + ofNat K 18 * x + ofNat K 76 := by grind
      rw [hq]
      exact add_nonneg_pos' (add_nonneg' hx2 (mul_nonneg (ofNat_nonneg 18) hx)) (ofNat_pos (by decide))
    have hr_sub_r0 : cswRateLarge d - cswRateSmall d =
        (d + 1) * (d * d - ofNat K 10 * d + ofNat K 4) * (d * d - ofNat K 2 * d - ofNat K 4) /
          (ofNat K 6 * d * cswExpH d) := by
      simp only [cswRateLarge, cswRateSmall]
      rw [div_sub_div _ _ _ _ (mul_ne_zero h2ne hHne) (mul_ne_zero h3ne hdne)]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hHne) (mul_ne_zero h3ne hdne))
        (mul_ne_zero (mul_ne_zero h6ne hdne) hHne)]
      simp only [cswL, cswExpH]; grind
    have hr_gt_r0 : 0 < cswRateLarge d - cswRateSmall d := by
      rw [hr_sub_r0]
      exact div_pos (mul_pos (mul_pos (add_pos' hd0 zero_lt_one) hq1_pos) hq2_pos)
        (mul_pos (mul_pos h6pos hd0) hH)
    have hmu_sub_r : cswMu d - cswRateLarge d =
        ofNat K 3 * (d + 1) * (d * d - ofNat K 2 * d - ofNat K 4) * (cswL d + ofNat K 2) /
          ((ofNat K 2 * cswL d + d * d - d + ofNat K 4) * cswExpH d) := by
      simp only [cswMu, cswRateLarge]
      rw [div_sub_div _ _ _ _ (mul_ne_zero h2ne hdenMu_ne) (mul_ne_zero h2ne hHne)]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2ne hdenMu_ne) (mul_ne_zero h2ne hHne))
        (mul_ne_zero hdenMu_ne hHne)]
      simp only [cswL, cswExpH]; grind
    have hmu_gt_r : 0 < cswMu d - cswRateLarge d := by
      rw [hmu_sub_r]
      exact div_pos
        (mul_pos (mul_pos (mul_pos h3pos (add_pos' hd0 zero_lt_one)) hq2_pos) (add_pos' hL h2pos))
        (mul_pos hdenMu_pos hH)
    have hdef_pos : 0 < ofNat K 3 / ofNat K 4 - cswRateLarge d := by
      have heq : ofNat K 3 / ofNat K 4 - cswRateLarge d =
          (ofNat K 7716 + ofNat K 2484 * x + ofNat K 261 * (x * x) + ofNat K 9 * (x * x * x)) /
          (ofNat K 4 * cswExpH d) := by
        simp only [cswRateLarge]
        rw [div_sub_div _ _ _ _ h4ne (mul_ne_zero h2ne hHne)]
        rw [div_eq_div_iff (mul_ne_zero h4ne (mul_ne_zero h2ne hHne)) (mul_ne_zero h4ne hHne)]
        have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
        have h261 : ofNat K 261 = ofNat K 10 * ofNat K 10 * ofNat K 2 + ofNat K 6 * ofNat K 10 + 1 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_one, ← ofNat_add]
        have h2484 : ofNat K 2484 = ofNat K 9 * ofNat K 261 + ofNat K 10 * ofNat K 10 + ofNat K 3 * ofNat K 10 + ofNat K 4 + 1 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_add, ← ofNat_one, ← ofNat_add]
        have h7716 : ofNat K 7716 = ofNat K 3 * ofNat K 2484 + ofNat K 261 + ofNat K 3 := by
          rw [← ofNat_mul, ← ofNat_add, ← ofNat_add]
        simp only [cswL, cswExpH]; grind
      rw [heq]
      exact div_pos
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 2484) hx))
            (mul_nonneg (ofNat_nonneg 261) hx2))
          (mul_nonneg (ofNat_nonneg 9) hx3))
        (mul_pos h4pos hH)
    have hdef_lt : ofNat K 3 / ofNat K 4 - cswRateLarge d < ofNat K 3 / d := by
      apply sub_pos.mp
      have heq : ofNat K 3 / d - (ofNat K 3 / ofNat K 4 - cswRateLarge d) =
          (ofNat K 126984 + ofNat K 52788 * x + ofNat K 8238 * (x * x) +
            ofNat K 573 * (x * x * x) + ofNat K 15 * (x * x * x * x)) /
          (ofNat K 4 * d * cswExpH d) := by
        simp only [cswRateLarge]
        rw [div_sub_div _ _ _ _ h4ne (mul_ne_zero h2ne hHne)]
        rw [div_sub_div _ _ _ _ hdne (mul_ne_zero h4ne (mul_ne_zero h2ne hHne))]
        rw [div_eq_div_iff (mul_ne_zero hdne (mul_ne_zero h4ne (mul_ne_zero h2ne hHne)))
          (mul_ne_zero (mul_ne_zero h4ne hdne) hHne)]
        have h15 : ofNat K 15 = ofNat K 10 + ofNat K 4 + 1 := by rw [← ofNat_add, ← ofNat_one, ← ofNat_add]
        have h573 : ofNat K 573 = ofNat K 3 * ofNat K 15 * ofNat K 10 + ofNat K 10 * ofNat K 10 + ofNat K 15 + ofNat K 8 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_add]
        have h8238 : ofNat K 8238 = ofNat K 15 * ofNat K 573 - ofNat K 3 * ofNat K 10 * ofNat K 10 - ofNat K 3 * ofNat K 15 - ofNat K 10 - ofNat K 2 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide),
            ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
        have h52788 : ofNat K 52788 = ofNat K 6 * ofNat K 8238 + ofNat K 6 * ofNat K 573 - ofNat K 4 * ofNat K 15 - ofNat K 10 - ofNat K 8 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_sub (by decide),
            ← ofNat_sub (by decide), ← ofNat_sub (by decide)]
        have h126984 : ofNat K 126984 = ofNat K 2 * ofNat K 52788 + ofNat K 2 * ofNat K 8238 + ofNat K 8 * ofNat K 573 + ofNat K 3 * ofNat K 10 * ofNat K 10 + ofNat K 2 * ofNat K 15 + ofNat K 10 + ofNat K 8 := by
          simp only [← ofNat_mul, ← ofNat_add]
        simp only [cswL, cswExpH]; grind
      rw [heq]
      exact div_pos
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg'
              (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 52788) hx))
              (mul_nonneg (ofNat_nonneg 8238) hx2))
            (mul_nonneg (ofNat_nonneg 573) hx3))
          (mul_nonneg (ofNat_nonneg 15) hx4))
        (mul_pos (mul_pos h4pos hd0) hH)
    exact ⟨hr_sub_r0, hr_gt_r0, hmu_sub_r, hmu_gt_r, hdef_pos, hdef_lt⟩

end ExactPurityExponentV139

end WHTensorNorm
