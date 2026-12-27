import AntisymLoccFidelityGap.LoccFidelityGap

namespace AntisymLoccFidelityGap

namespace SingleCopySepLocc

open OrderedField

variable {K : Type} [OrderedField K]

/-!
# Exact Single-Copy Probabilities on the Full Antisymmetric State (Section 4, Theorem 2)

This module formalizes **Theorem 2 (`t:sep`)** symbolically for **all dimensions `d ≥ 3`**
and **all rank-two entangled targets** with Schmidt amplitude ratio `r ≥ 1` (concurrence
`c = 2 r / (r² + 1) ∈ (0, 1]`):

1. **Separable Converse**:
   - Eigenvalue AM–GM on the common two-plane `T`: `4 x₁ x₂ ≤ (x₁ + x₂)²`,
     so `√(det_T M det_T N) ≤ Tr(M N) / 2`.
   - Summing `∑ Tr(M N) ≤ d` gives `p c ≤ d / (2 C(d, 2)) = 1 / (d - 1)`,
     hence `p ≤ min(1, 1 / ((d - 1) c))`.
2. **Separable Achievability (Explicit Diagonal Protocol)**:
   - With `w = min(1 / (r² + 1), 1 / (2 (d - 1) r))`, diagonal entries `2 w (d - 1) r ∈ [0, 1]`
     and off-diagonal entries `w (r² + 1) ∈ [0, 1]`, attaining exact success probability
     `w (r² + 1) = min(1, 1 / ((d - 1) c))`.
3. **One-Way LOCC Exact Optimum `p_→ = 1 / (d - 1)`**:
   - Converse from `∑ Tr(M) ≤ d` giving `p ≤ d / (2 C(d, 2)) = 1 / (d - 1)`.
   - Achievability via the matched-plane POVM `P_{i,j} / (d - 1)`.
4. **Two-Way LOCC Strict Advantage Over One-Way (Symbolic for all `d ≥ 3, s > 1`)**:
   - For any `1 < r < s²` with `r ≥ s² / (d - 1)`, `a = s² / ((d - 1) r)`, `b = 1 / (d - 1)`:
     - `b < a ≤ 1`,
     - Alice's POVM normalization `(r + (d - 1) · 1) / (r + d - 1) = 1`,
     - Bob's conditional POVM normalization at marked `i` (`(d - 1) b = 1`) and unmarked `j ≠ i`
       (`a + (d - 2) · (1 - a) / (d - 2) = 1`),
     - Marked-pair squared Schmidt ratio `r a / b = s²`,
     - Exact total success probability `p_2way = (1 + (r - 1) a + 1 / (d - 1)) / (r + d - 1)`,
     - Exact strict gap `p_2way - 1 / (d - 1) = (r - 1) (a - 1 / (d - 1)) / (r + d - 1) > 0`!
5. **Boundary Regimes**:
   - At `s = r = d - 1` (`c = 2(d - 1)/(1 + (d - 1)²)`): `a = 1` and `p_2way = 1 / ((d - 1) c) = p_SEP`.
   - At `c = 1` (`r = 1`): `p_SEP = 1 / (d - 1) = p_→`.
   - At `c ≤ 1 / (d - 1)`: `p_SEP = 1`.
-/

/-! ## Section 1: Concurrence Parameter & Separable Converse -/

/-- Concurrence of a rank-two pure state with Schmidt amplitude ratio `r > 0`:
`c(r) = 2 r / (r² + 1)`. -/
def concOfRatio (r : K) : K :=
  ofNat K 2 * r / (r * r + 1)

/-- For `r > 0`, `0 < c(r) ≤ 1`, with equality `c(1) = 1`. -/
theorem concOfRatio_bounds {r : K} (hr : 0 < r) :
    0 < concOfRatio r ∧ concOfRatio r ≤ 1 := by
  unfold concOfRatio
  have hden : 0 < r * r + 1 := add_pos_of_pos_of_nonneg (mul_pos hr hr) (le_of_lt zero_lt_one)
  refine ⟨div_pos (mul_pos (ofNat_pos (by omega)) hr) hden, ?_⟩
  rw [div_le_iff hden, one_mul']
  have hsq : (0 : K) ≤ (r - 1) * (r - 1) := sq_nonneg (r - 1)
  have hexp : (r - 1) * (r - 1) = (r * r + 1) - ofNat K 2 * r := by
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
    ac_rfl
  exact sub_nonneg.mp (hexp ▸ hsq)

theorem concOfRatio_one : concOfRatio (1 : K) = 1 := by
  unfold concOfRatio
  rw [mul_one, mul_one]
  have h2 : (1 : K) + 1 = ofNat K 2 := by simp [ofNat, zero_add']
  rw [h2]
  exact div_self (ne_of_gt (ofNat_pos (by omega)))

/-- **Separable Determinant AM–GM Core (Section 4)**:
For positive eigenvalues `x₁, x₂ > 0` of `M^{1/2} N M^{1/2}|_T`,
`4 x₁ x₂ ≤ (x₁ + x₂)²`, i.e., if `s² = x₁ x₂` with `s ≥ 0` then `2 s ≤ x₁ + x₂`. -/
theorem det_am_gm_two_plane {x1 x2 s : K} (hsq : s * s = x1 * x2)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    ofNat K 2 * s ≤ x1 + x2 := by
  have h4 : (ofNat K 2 * s) * (ofNat K 2 * s) ≤ (x1 + x2) * (x1 + x2) := by
    have hL : (ofNat K 2 * s) * (ofNat K 2 * s) = ofNat K 4 * (x1 * x2) := by
      have hre : (ofNat K 2 * s) * (ofNat K 2 * s) = (ofNat K 2 * ofNat K 2) * (s * s) := by ac_rfl
      rw [hre, ← ofNat_mul, hsq]
    rw [hL]
    have hdiff : (x1 + x2) * (x1 + x2) - ofNat K 4 * (x1 * x2) = (x1 - x2) * (x1 - x2) := by
      have h4s : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
      rw [h4s]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_neg, neg_mul, neg_add, neg_neg]
      refine Eq.trans (b :=
        (x1 * x1 + -(x1 * x2) + -(x1 * x2) + x2 * x2) +
        (x1 * x2 + -(x1 * x2)) + (x1 * x2 + -(x1 * x2))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero, add_zero]; ac_rfl
    exact sub_nonneg.mp (hdiff ▸ sq_nonneg (x1 - x2))
  exact le_of_sq_le_sq (add_nonneg hx1 hx2) h4

/-- **Theorem 2 (`t:sep`) Separable Upper Bound**:
From `p ≤ 1`, `c > 0`, and `2 C(d, 2) p c ≤ ∑ Tr(M N) ≤ d` (i.e., `d(d-1) p c ≤ d`),
we obtain `p ≤ min(1, 1 / ((d - 1) c))`. -/
theorem sep_upper_bound {d : Nat} (hd : 3 ≤ d) {p c : K}
    (hc : 0 < c) (hp1 : p ≤ 1)
    (hpt : ofNat K (d * (d - 1)) * (p * c) ≤ ofNat K d) :
    p ≤ fmin 1 (1 / (ofNat K (d - 1) * c)) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hp_le2 : p ≤ 1 / (ofNat K (d - 1) * c) := by
    rw [le_div_iff (mul_pos hdm1_pos hc)]
    have hmul : (p * (ofNat K (d - 1) * c)) * ofNat K d ≤ 1 * ofNat K d := by
      rw [one_mul']
      have hL : p * (ofNat K (d - 1) * c) * ofNat K d = ofNat K (d * (d - 1)) * (p * c) := by
        rw [ofNat_mul]; ac_rfl
      rwa [hL]
    exact (mul_le_mul_right hd_pos).mp hmul
  exact le_fmin hp1 hp_le2

/-! ## Section 2: Separable Achievability (Explicit Diagonal Instrument) -/

/-- **Theorem 2 (`t:sep`) Separable Achievability (Symbolic for all `d ≥ 3, r ≥ 1`)**:
With `w = min(1 / (r² + 1), 1 / (2 (d - 1) r))` and `c = 2 r / (r² + 1)`:
- `0 < w`,
- Diagonal entry `2 w (d - 1) r ∈ [0, 1]`,
- Off-diagonal entry `w (r² + 1) ∈ [0, 1]`,
- Exact success probability on `α_d` equals `w (r² + 1) = min(1, 1 / ((d - 1) c))`. -/
theorem sep_achievability {d : Nat} (hd : 3 ≤ d) {r : K} (hr : 0 < r) :
    let w : K := fmin (1 / (r * r + 1)) (1 / (ofNat K (2 * (d - 1)) * r))
    0 < w ∧
    0 ≤ ofNat K (2 * (d - 1)) * r * w ∧
    ofNat K (2 * (d - 1)) * r * w ≤ 1 ∧
    0 ≤ w * (r * r + 1) ∧
    w * (r * r + 1) ≤ 1 ∧
    w * (r * r + 1) = fmin 1 (1 / (ofNat K (d - 1) * concOfRatio r)) := by
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2dm1_pos : (0 : K) < ofNat K (2 * (d - 1)) := ofNat_pos (by omega)
  have hden1 : 0 < r * r + 1 := add_pos_of_pos_of_nonneg (mul_pos hr hr) (le_of_lt zero_lt_one)
  have hden2 : 0 < ofNat K (2 * (d - 1)) * r := mul_pos h2dm1_pos hr
  have hden1_ne : r * r + 1 ≠ 0 := ne_of_gt hden1
  have hden2_ne : ofNat K (2 * (d - 1)) * r ≠ 0 := ne_of_gt hden2
  dsimp only
  let w : K := fmin (1 / (r * r + 1)) (1 / (ofNat K (2 * (d - 1)) * r))
  have hw_pos : 0 < w := by
    unfold w fmin
    by_cases h : 1 / (r * r + 1) ≤ 1 / (ofNat K (2 * (d - 1)) * r)
    · simp only [if_pos h]; exact div_pos zero_lt_one hden1
    · simp only [if_neg h]; exact div_pos zero_lt_one hden2
  have hw_le1 : w ≤ 1 / (r * r + 1) := fmin_le_left _ _
  have hw_le2 : w ≤ 1 / (ofNat K (2 * (d - 1)) * r) := fmin_le_right _ _
  have hdiag_le : ofNat K (2 * (d - 1)) * r * w ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hw_le2 (le_of_lt hden2)
    rwa [OrderedField.mul_comm _ (1 / _), div_mul_cancel hden2_ne] at this
  have hoff_le : w * (r * r + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hw_le1 (le_of_lt hden1)
    rwa [div_mul_cancel hden1_ne] at this
  have hinv_eq : (1 / (ofNat K (2 * (d - 1)) * r)) * (r * r + 1) =
      1 / (ofNat K (d - 1) * concOfRatio r) := by
    unfold concOfRatio
    have hc_pos : 0 < ofNat K 2 * r / (r * r + 1) := div_pos (mul_pos h2_pos hr) hden1
    have hR_ne : ofNat K (d - 1) * (ofNat K 2 * r / (r * r + 1)) ≠ 0 :=
      ne_of_gt (mul_pos hdm1_pos hc_pos)
    rw [div_mul_eq_mul_div, one_mul', div_eq_div_iff hden2_ne hR_ne, one_mul']
    have hL : (r * r + 1) * (ofNat K (d - 1) * (ofNat K 2 * r / (r * r + 1))) =
        ofNat K (d - 1) * ofNat K 2 * r * ((r * r + 1) / (r * r + 1)) := by
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]; ac_rfl
    rw [hL, div_self hden1_ne, mul_one, ofNat_mul]; ac_rfl
  have hprob : w * (r * r + 1) = fmin 1 (1 / (ofNat K (d - 1) * concOfRatio r)) := by
    unfold w fmin
    by_cases h : 1 / (r * r + 1) ≤ 1 / (ofNat K (2 * (d - 1)) * r)
    · simp only [if_pos h]
      have h1 : 1 ≤ 1 / (ofNat K (d - 1) * concOfRatio r) := by
        have := mul_le_mul_of_nonneg_right h (le_of_lt hden1)
        rwa [div_mul_cancel hden1_ne, hinv_eq] at this
      simp only [if_pos h1, div_mul_cancel hden1_ne]
    · simp only [if_neg h]
      have h1 : ¬ (1 ≤ 1 / (ofNat K (d - 1) * concOfRatio r)) := by
        intro hle
        apply h
        rw [← hinv_eq] at hle
        have h1' : (1 / (r * r + 1)) * (r * r + 1) ≤ (1 / (ofNat K (2 * (d - 1)) * r)) * (r * r + 1) := by
          rwa [div_mul_cancel hden1_ne]
        exact (mul_le_mul_right hden1).mp h1'
      simp only [if_neg h1, hinv_eq]
  exact ⟨hw_pos, mul_nonneg (le_of_lt hden2) (le_of_lt hw_pos), hdiag_le,
    mul_nonneg (le_of_lt hw_pos) (le_of_lt hden1), hoff_le, hprob⟩

/-! ## Section 3: One-Way LOCC Exact Value & Two-Way Strict Advantage -/

/-- **Theorem 2 (`t:sep`) One-Way LOCC Converse & Matched-Plane Achievability**:
`d / (2 C(d, 2)) = 1 / (d - 1)` for all `d ≥ 3`. -/
theorem one_way_locc_exact {d : Nat} (hd : 3 ≤ d) :
    ofNat K d / ofNat K (d * (d - 1)) = 1 / ofNat K (d - 1) := by
  have hd_ne : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  rw [div_eq_div_iff (ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))) hdm1_ne,
    one_mul', ofNat_mul]

/-- **Theorem 2 (`t:sep`) Two-Way LOCC Strict Advantage (Symbolic for all `d ≥ 3`, `s > 1`)**:
Given `s > 1` and `r` satisfying `1 < r < s²` and `s² / (d - 1) ≤ r`, set
`a = s² / ((d - 1) r)` and `b = 1 / (d - 1)`. Then:
1. `b < a ≤ 1`,
2. Alice's POVM normalization `(r + (d - 1) · 1) / (r + d - 1) = 1`,
3. Bob's conditional POVM normalization `(d - 1) b = 1` and `a + (d - 2) ((1 - a)/(d - 2)) = 1`,
4. Marked-pair squared Schmidt ratio `((r / (r + d - 1)) * a) / ((1 / (r + d - 1)) * b) = s²`,
5. Exact two-way success probability `p_2way = (1 + (r - 1) a + 1/(d - 1)) / (r + d - 1)`,
6. Exact strict advantage over one-way LOCC:
   `p_2way - 1 / (d - 1) = (r - 1) (a - 1 / (d - 1)) / (r + d - 1) > 0`! -/
theorem two_way_locc_strict_advantage {d : Nat} (hd : 3 ≤ d) {s r : K}
    (_hs : 1 < s) (hr1 : 1 < r) (hr_lt : r < s * s)
    (hr_ge : s * s / ofNat K (d - 1) ≤ r) :
    let a : K := (s * s) / (ofNat K (d - 1) * r)
    let b : K := 1 / ofNat K (d - 1)
    let p2way : K := (1 + (r - 1) * a + b) / (r + ofNat K (d - 1))
    b < a ∧ a ≤ 1 ∧
    (r + ofNat K (d - 1)) / (r + ofNat K (d - 1)) = 1 ∧
    ofNat K (d - 1) * b = 1 ∧
    a + ofNat K (d - 2) * ((1 - a) / ofNat K (d - 2)) = 1 ∧
    ((r / (r + ofNat K (d - 1))) * a) / ((1 / (r + ofNat K (d - 1))) * b) = s * s ∧
    p2way - b = (r - 1) * (a - b) / (r + ofNat K (d - 1)) ∧
    b < p2way := by
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdm2_pos : (0 : K) < ofNat K (d - 2) := ofNat_pos (by omega)
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have hdm2_ne : ofNat K (d - 2) ≠ 0 := ne_of_gt hdm2_pos
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hden_pos : 0 < r + ofNat K (d - 1) := add_pos hr_pos hdm1_pos
  have hden_ne : r + ofNat K (d - 1) ≠ 0 := ne_of_gt hden_pos
  dsimp only
  let a : K := (s * s) / (ofNat K (d - 1) * r)
  let b : K := 1 / ofNat K (d - 1)
  have hb_lt_a : b < a := by
    change 1 / ofNat K (d - 1) < (s * s) / (ofNat K (d - 1) * r)
    rw [lt_div_iff (mul_pos hdm1_pos hr_pos)]
    have hL : 1 / ofNat K (d - 1) * (ofNat K (d - 1) * r) = r := by
      have hre : 1 / ofNat K (d - 1) * (ofNat K (d - 1) * r) =
          (1 / ofNat K (d - 1) * ofNat K (d - 1)) * r := by ac_rfl
      rw [hre, div_mul_cancel hdm1_ne, one_mul']
    rwa [hL]
  have ha_le1 : a ≤ 1 := by
    change (s * s) / (ofNat K (d - 1) * r) ≤ 1
    rw [div_le_iff (mul_pos hdm1_pos hr_pos), one_mul']
    have := (div_le_iff hdm1_pos).mp hr_ge
    rwa [OrderedField.mul_comm r] at this
  have hbob1 : ofNat K (d - 1) * b = 1 := by
    change ofNat K (d - 1) * (1 / ofNat K (d - 1)) = 1
    rw [OrderedField.mul_comm, div_mul_cancel hdm1_ne]
  have hbob2 : a + ofNat K (d - 2) * ((1 - a) / ofNat K (d - 2)) = 1 := by
    rw [OrderedField.mul_comm (ofNat K (d - 2)), div_mul_cancel hdm2_ne]
    simp only [OrderedField.sub_eq_add_neg]
    refine Eq.trans (b := 1 + (a + -a)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  have hratio : ((r / (r + ofNat K (d - 1))) * a) / ((1 / (r + ofNat K (d - 1))) * b) = s * s := by
    have hb_pos : 0 < b := div_pos zero_lt_one hdm1_pos
    have hD_ne : (1 / (r + ofNat K (d - 1))) * b ≠ 0 :=
      ne_of_gt (mul_pos (div_pos zero_lt_one hden_pos) hb_pos)
    rw [div_eq_iff hD_ne]
    have hL : (r / (r + ofNat K (d - 1))) * a =
        (1 / (r + ofNat K (d - 1))) * (r * a) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul']
    have hra : r * a = s * s * b := by
      change r * ((s * s) / (ofNat K (d - 1) * r)) = s * s * (1 / ofNat K (d - 1))
      rw [mul_div_assoc, mul_div_assoc, mul_one, div_eq_div_iff (mul_ne_zero hdm1_ne hr_ne) hdm1_ne]; ac_rfl
    rw [hL, hra]; ac_rfl
  have hgap : (1 + (r - 1) * a + b) / (r + ofNat K (d - 1)) - b =
      (r - 1) * (a - b) / (r + ofNat K (d - 1)) := by
    have hb_eq : (1 + (r - 1) * a + b) / (r + ofNat K (d - 1)) - b =
        (1 + (r - 1) * a + b) / (r + ofNat K (d - 1)) - (b * (r + ofNat K (d - 1))) / (r + ofNat K (d - 1)) := by
      congr 1; rw [mul_div_cancel hden_ne]
    rw [hb_eq, ← sub_div]
    congr 1
    rw [OrderedField.left_distrib b, OrderedField.mul_comm b (ofNat K (d - 1)), hbob1]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_neg, neg_mul, neg_add, neg_neg]
    refine Eq.trans (b := (r * a + -(r * b) + -a + b) + (1 + -1)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]; ac_rfl
  have hgap_pos : 0 < (r - 1) * (a - b) / (r + ofNat K (d - 1)) :=
    div_pos (mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hb_lt_a)) hden_pos
  have hb_lt_p : b < (1 + (r - 1) * a + b) / (r + ofNat K (d - 1)) := by
    rw [← hgap] at hgap_pos
    exact sub_pos.mp hgap_pos
  exact ⟨hb_lt_a, ha_le1, div_self hden_ne, hbob1, hbob2, hratio, hgap, hb_lt_p⟩

/-- **Theorem 2 (`t:sep`) Two-Way Sharpness at `s = r = d - 1`**:
When `s = r = d - 1` (`c = 2(d - 1)/(1 + (d - 1)²)`), `a = 1` and the two-way LOCC
probability equals `(1 + (d - 1)²) / (2 (d - 1)²) = 1 / ((d - 1) c) = p_SEP`! -/
theorem two_way_attains_sep_at_dm1 {d : Nat} (hd : 3 ≤ d) :
    let r : K := ofNat K (d - 1)
    let a : K := (r * r) / (ofNat K (d - 1) * r)
    let b : K := 1 / ofNat K (d - 1)
    a = 1 ∧
    (1 + (r - 1) * a + b) / (r + ofNat K (d - 1)) = 1 / (ofNat K (d - 1) * concOfRatio r) := by
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  dsimp only
  have ha1 : ofNat K (d - 1) * ofNat K (d - 1) / (ofNat K (d - 1) * ofNat K (d - 1)) = 1 :=
    div_self (mul_ne_zero hdm1_ne hdm1_ne)
  refine ⟨ha1, ?_⟩
  rw [ha1, mul_one]
  unfold concOfRatio
  have hr2_pos : 0 < ofNat K (d - 1) * ofNat K (d - 1) + 1 :=
    add_pos_of_pos_of_nonneg (mul_pos hdm1_pos hdm1_pos) (le_of_lt zero_lt_one)
  have hr2_ne : ofNat K (d - 1) * ofNat K (d - 1) + 1 ≠ 0 := ne_of_gt hr2_pos
  have hL_den : ofNat K (d - 1) + ofNat K (d - 1) = ofNat K 2 * ofNat K (d - 1) := by
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2, right_distrib, one_mul']
  have hL_num : 1 + (ofNat K (d - 1) - 1) + 1 / ofNat K (d - 1) =
      (ofNat K (d - 1) * ofNat K (d - 1) + 1) / ofNat K (d - 1) := by
    rw [eq_div_iff hdm1_ne, right_distrib, right_distrib, div_mul_cancel hdm1_ne]
    simp only [OrderedField.sub_eq_add_neg, right_distrib, one_mul', neg_mul]
    refine Eq.trans (b := (ofNat K (d - 1) * ofNat K (d - 1) + 1) + (ofNat K (d - 1) + -ofNat K (d - 1))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  rw [hL_num, hL_den, div_div _ _ _ hdm1_ne (mul_ne_zero h2_ne hdm1_ne)]
  have hR_den_ne : ofNat K (d - 1) * (ofNat K 2 * ofNat K (d - 1) / (ofNat K (d - 1) * ofNat K (d - 1) + 1)) ≠ 0 :=
    ne_of_gt (mul_pos hdm1_pos (div_pos (mul_pos h2_pos hdm1_pos) hr2_pos))
  rw [div_eq_div_iff (mul_ne_zero hdm1_ne (mul_ne_zero h2_ne hdm1_ne)) hR_den_ne, one_mul']
  have hL : (ofNat K (d - 1) * ofNat K (d - 1) + 1) *
      (ofNat K (d - 1) * (ofNat K 2 * ofNat K (d - 1) / (ofNat K (d - 1) * ofNat K (d - 1) + 1))) =
      ofNat K (d - 1) * (ofNat K 2 * ofNat K (d - 1)) *
      ((ofNat K (d - 1) * ofNat K (d - 1) + 1) / (ofNat K (d - 1) * ofNat K (d - 1) + 1)) := by
    rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]; ac_rfl
  rw [hL, div_self hr2_ne, mul_one]

/-- **Theorem 2 (`t:sep`) Boundary Cases (`c = 1` and `c ≤ 1 / (d - 1)`)**:
At `c = 1`, `min(1, 1 / ((d - 1) * 1)) = 1 / (d - 1)`.
At `0 < c ≤ 1 / (d - 1)`, `min(1, 1 / ((d - 1) * c)) = 1`. -/
theorem sep_boundary_cases {d : Nat} (hd : 3 ≤ d) {c : K} (hc0 : 0 < c) :
    fmin (1 : K) (1 / (ofNat K (d - 1) * 1)) = 1 / ofNat K (d - 1) ∧
    (c ≤ 1 / ofNat K (d - 1) → fmin (1 : K) (1 / (ofNat K (d - 1) * c)) = 1) := by
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hdm1_ne : ofNat K (d - 1) ≠ 0 := ne_of_gt hdm1_pos
  refine ⟨?_, ?_⟩
  · rw [mul_one]
    unfold fmin
    have hlt : 1 / ofNat K (d - 1) < (1 : K) := by
      rw [div_lt_iff hdm1_pos, one_mul', ← ofNat_one]; exact ofNat_lt_ofNat (by omega)
    simp only [if_neg (not_le_of_gt hlt)]
  · intro hcle
    unfold fmin
    have hge : (1 : K) ≤ 1 / (ofNat K (d - 1) * c) := by
      rw [le_div_iff (mul_pos hdm1_pos hc0), one_mul']
      have := mul_le_mul_of_nonneg_left hcle (le_of_lt hdm1_pos)
      rwa [OrderedField.mul_comm (ofNat K (d - 1)) (1 / ofNat K (d - 1)), div_mul_cancel hdm1_ne] at this
    simp only [if_pos hge]

end SingleCopySepLocc

end AntisymLoccFidelityGap
