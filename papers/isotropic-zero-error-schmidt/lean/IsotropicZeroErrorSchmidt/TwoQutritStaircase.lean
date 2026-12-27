import IsotropicZeroErrorSchmidt.RatBasic

/-!
# The Two-Qutrit Schmidt-Number Staircase (Section 6)

Formalizes the Section 6 results of `isotropic-zero-error-schmidt`:
1. General 2-site reduction lemmas:
   - Pairwise rearrangement inequality for sorting rows/columns of a nonnegative array.
   - Cauchy–Schwarz monotonicity of the top-`k` variational reduction for `u + v + w q`.
2. Sharp two-qutrit rank-5 boundary (`thm:rankfive`) in `ℚ(√2)`:
   - Quadratic relation `2t² + 4t - 7 = 0` for `t = 3√2/2 - 1`.
   - Exact eigenvector `(t, 1)` of `R + C + w J` on the `(3,1,1)` cross with `λ = 9 + 6√2`.
   - Exact moment identity `u² = q` for the normalized cross, saturating `F₅ = (t+4)/(3√(t²+4))`.
   - Strict separation `F₅ < √5 / 3` via `5(t²+4) - (t+4)² = 4(t-1)² > 0`.
   - Positive-definiteness of `λI - M_{(3,2)}` via exact Sylvester minors `(8+14√2)/3`,
     `(85+40√2)/3`, `4√2` and 3×3 completing-the-square.
3. Complete two-qutrit staircase (`k = 1..8`):
   - Rank-7 `(3,3,1)` Perron eigenvector `(1, φ/2, φ-1)` of `R + C` with eigenvalue
     `3 + √5 = 2φ²`, norm² `5`, sum `1 + 3φ = √5 φ²`, and mixture moments `u = v = φ²`, `q = φ⁴`
     at `F₇ = (3 + √5)/6`.
   - Strict monotonicity of all eight thresholds `f₁ < f₂ < f₃ < f₄ < f₅ < f₆ < f₇ < f₈`.
-/

namespace IsotropicZeroErrorSchmidt

section OrderedFieldResults

open OrderedField

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

/-! ### Local OrderedField helpers -/

private theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_left a hb
  rw [add_zero] at h
  exact lt_trans ha h

private theorem add_lt_add_of_le_of_lt' {a b c d : K} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right c hab) (add_lt_add_left b hcd)

private theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

private theorem inv_mul' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv (a * b) = OrderedField.inv b * OrderedField.inv a := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (OrderedField.inv b * OrderedField.inv a) = 1 := by
    calc (a * b) * (OrderedField.inv b * OrderedField.inv a)
        = a * (b * OrderedField.inv b) * OrderedField.inv a := by grind
      _ = a * 1 * OrderedField.inv a := by rw [mul_inv_cancel' hb]
      _ = a * OrderedField.inv a := by rw [mul_one]
      _ = 1 := mul_inv_cancel' ha
  calc OrderedField.inv (a * b)
      = OrderedField.inv (a * b) * 1 := (mul_one _).symm
    _ = OrderedField.inv (a * b) * ((a * b) * (OrderedField.inv b * OrderedField.inv a)) := by rw [h1]
    _ = (OrderedField.inv (a * b) * (a * b)) * (OrderedField.inv b * OrderedField.inv a) := by grind
    _ = 1 * (OrderedField.inv b * OrderedField.inv a) := by rw [inv_mul_cancel hab]
    _ = OrderedField.inv b * OrderedField.inv a := one_mul' _

private theorem eq_div_iff' {a b c : K} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h; rw [h, div_mul_cancel hc]
  · intro h
    calc a = (a * c) / c := (mul_div_cancel hc).symm
      _ = b / c := by rw [h]

private theorem neg_pos_of_neg' {a : K} (ha : a < 0) : 0 < -a := by
  have h := add_lt_add_right (-a) ha
  rwa [add_neg_cancel', zero_add'] at h

private theorem neg_lt_neg' {a b : K} (h : a < b) : -b < -a := by
  have h1 : 0 < b - a := sub_pos.mpr h
  have h2 : (-a) - (-b) = b - a := by grind
  exact sub_pos.mp (h2.symm ▸ h1)

private theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases le_total b a with hba | hab
  · exact hba
  · rw [lt_iff_le_not_le] at h
    exact Classical.byContradiction fun hnot => h ⟨hab, hnot⟩

private theorem not_lt_of_le' {a b : K} (h : b ≤ a) : ¬ a < b :=
  fun hlt => not_le_of_lt hlt h

private theorem sq_pos_of_ne_zero' {a : K} (ha : a ≠ 0) : 0 < a * a := by
  rcases le_total a 0 with hle | hge
  · have hlt : a < 0 := lt_iff_le_not_le a 0 |>.mpr ⟨hle, fun h0 => ha (le_antisymm hle h0)⟩
    have hn : 0 < -a := neg_pos_of_neg' hlt
    have hp := mul_pos hn hn
    rwa [neg_mul_neg] at hp
  · have hlt : 0 < a := lt_iff_le_not_le 0 a |>.mpr ⟨hge, fun h0 => ha (le_antisymm h0 hge)⟩
    exact mul_pos hlt hlt

private theorem mul_div_cancel_left' {a b : K} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [mul_comm]; exact div_mul_cancel ha

/-! ## 1. General Two-Site Rearrangement & Top-`k` Reduction -/

/-- Pairwise rearrangement identity: replacing `(a₁, a₂)` with `(a₂, a₁)` when `a₁ ≤ a₂`
    and `b₂ ≤ b₁` increases `(a₁ + b₁)² + (a₂ + b₂)²` by `2 (a₂ - a₁)(b₁ - b₂) ≥ 0`. -/
theorem rearrangement_pairwise_gain (a1 a2 b1 b2 : K)
    (ha : a1 ≤ a2) (hb : b2 ≤ b1) :
    (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) ≤
      (a2 + b1) * (a2 + b1) + (a1 + b2) * (a1 + b2) := by
  have ha0 : 0 ≤ a2 - a1 := sub_nonneg.mpr ha
  have hb0 : 0 ≤ b1 - b2 := sub_nonneg.mpr hb
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h2_pos : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
  have hprod : 0 ≤ ofNat K 2 * (a2 - a1) * (b1 - b2) :=
    mul_nonneg (mul_nonneg h2_pos ha0) hb0
  have hid : ((a2 + b1) * (a2 + b1) + (a1 + b2) * (a1 + b2)) -
      ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) =
      ofNat K 2 * (a2 - a1) * (b1 - b2) := by
    rw [h2]; grind
  rw [← hid] at hprod
  have hadd := add_le_add_right ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) hprod
  rw [zero_add', sub_add_cancel] at hadd
  exact hadd

/-- Core Cauchy–Schwarz monotonicity step of the top-`k` reduction:
    if `0 < objM` and `objM ≤ cross` and `cross * cross ≤ objM * objM'`, then `objM ≤ objM'`. -/
theorem top_k_objective_monotone (objM objM' cross : K)
    (hpos : 0 < objM) (hle : objM ≤ cross)
    (hcs : cross * cross ≤ objM * objM') :
    objM ≤ objM' := by
  have hsq : objM * objM ≤ cross * cross := by
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    have h2 := mul_le_mul_of_nonneg_right hle (le_of_lt (lt_of_lt_of_le hpos hle))
    exact le_trans h1 h2
  have hmul : objM * objM ≤ objM * objM' := le_trans hsq hcs
  have hinv : 0 < OrderedField.inv objM := inv_pos hpos
  have hres := mul_le_mul_of_nonneg_left hmul (le_of_lt hinv)
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hpos), one_mul',
    ← mul_assoc, inv_mul_cancel (ne_of_gt hpos), one_mul'] at hres
  exact hres

/-! ## 2. Sharp Two-Qutrit Rank-5 Boundary (`thm:rankfive`) -/

section RankFive

/-- Quadratic equation `2t² + 4t - 7 = 0` for `t = 3√2/2 - 1`. -/
theorem cross_t_quad_eq (s2 : K) (hs2 : s2 * s2 = ofNat K 2) :
    let t := ofNat K 3 * s2 / ofNat K 2 - 1
    ofNat K 2 * t * t + ofNat K 4 * t - ofNat K 7 = 0 := by
  intro t
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by
    have : (4 : Nat) = 2 * 2 := rfl; rw [this, ofNat_mul]
  have h7 : ofNat K 7 = ofNat K 4 + ofNat K 3 := by
    have : (7 : Nat) = 4 + 3 := rfl; rw [this, ofNat_add]
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have ht : ofNat K 2 * t = ofNat K 3 * s2 - ofNat K 2 := by
    dsimp only [t]
    rw [mul_sub, mul_div_cancel_left' h2_ne, mul_one]
  have hscale : ofNat K 2 * (ofNat K 2 * t * t + ofNat K 4 * t - ofNat K 7) = 0 := by
    have hmul : ofNat K 2 * (ofNat K 2 * t * t + ofNat K 4 * t - ofNat K 7) =
        (ofNat K 2 * t) * (ofNat K 2 * t) + ofNat K 4 * (ofNat K 2 * t) -
          ofNat K 2 * ofNat K 7 := by grind
    rw [hmul, ht, h7, h4, h3, h2]
    have hsq2 : s2 * s2 = 1 + 1 := by rw [hs2, h2]
    have hpoly : ((1 + 1 + 1) * s2 - (1 + 1)) * ((1 + 1 + 1) * s2 - (1 + 1)) +
        (1 + 1) * (1 + 1) * ((1 + 1 + 1) * s2 - (1 + 1)) -
        (1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1 + 1)) =
        (1 + 1 + 1) * (1 + 1 + 1) * (s2 * s2) + (1 + 1) * (1 + 1) -
        (1 + 1) * (1 + 1) * (1 + 1) - (1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1 + 1)) := by grind
    rw [hpoly, hsq2]; grind
  have hinv := congrArg (fun x => OrderedField.inv (ofNat K 2) * x) hscale
  rw [← mul_assoc, inv_mul_cancel h2_ne, one_mul', mul_zero] at hinv
  exact hinv

/-- Exact eigenvector of `R + C + w J` on the `(3,1,1)` cross:
    with `t = 3√2/2 - 1`, `w = (5 + 2√2)/3`, `λ = 9 + 6√2`,
    both the center equation `(2t + 4) + w(t + 4) = λ t` and the arm equation
    `(t + 3) + w(t + 4) = λ` hold identically. -/
theorem cross_311_eigenvector (s2 : K) (hs2 : s2 * s2 = ofNat K 2) :
    let t := ofNat K 3 * s2 / ofNat K 2 - 1
    let w := (ofNat K 5 + ofNat K 2 * s2) / ofNat K 3
    let lam := ofNat K 9 + ofNat K 6 * s2
    (ofNat K 2 * t + ofNat K 4 + w * (t + ofNat K 4) = lam * t) ∧
    (t + ofNat K 3 + w * (t + ofNat K 4) = lam) := by
  intro t w lam
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h6_ne : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  have ht2 : ofNat K 2 * t = ofNat K 3 * s2 - ofNat K 2 := by
    dsimp only [t]; rw [mul_sub, mul_div_cancel_left' h2_ne, mul_one]
  have hw3 : ofNat K 3 * w = ofNat K 5 + ofNat K 2 * s2 := by
    dsimp only [w]; exact mul_div_cancel_left' h3_ne
  have h6eq : ofNat K 6 = ofNat K 2 * ofNat K 3 := by
    have : (6 : Nat) = 2 * 3 := rfl; rw [this, ofNat_mul]
  constructor
  · have hscaled : ofNat K 6 * (ofNat K 2 * t + ofNat K 4 + w * (t + ofNat K 4)) =
        ofNat K 6 * (lam * t) := by
      have hL : ofNat K 6 * (ofNat K 2 * t + ofNat K 4 + w * (t + ofNat K 4)) =
          ofNat K 6 * (ofNat K 2 * t) + ofNat K 6 * ofNat K 4 +
            (ofNat K 3 * w) * (ofNat K 2 * t + ofNat K 2 * ofNat K 4) := by
        rw [h6eq]; grind
      have hR : ofNat K 6 * (lam * t) = ofNat K 3 * lam * (ofNat K 2 * t) := by
        rw [h6eq]; grind
      rw [hL, hR, ht2, hw3]
      dsimp only [lam]
      have hpoly : ofNat K 6 * (ofNat K 3 * s2 - ofNat K 2) + ofNat K 6 * ofNat K 4 +
            (ofNat K 5 + ofNat K 2 * s2) * (ofNat K 3 * s2 - ofNat K 2 + ofNat K 2 * ofNat K 4) -
            ofNat K 3 * (ofNat K 9 + ofNat K 6 * s2) * (ofNat K 3 * s2 - ofNat K 2) =
          (ofNat K 6 - ofNat K 54) * (s2 * s2) +
            (ofNat K 6 * ofNat K 3 + ofNat K 5 * ofNat K 3 - ofNat K 2 * ofNat K 2 +
              ofNat K 2 * ofNat K 2 * ofNat K 4 - ofNat K 3 * ofNat K 9 * ofNat K 3 +
              ofNat K 3 * ofNat K 6 * ofNat K 2) * s2 +
            (ofNat K 6 * ofNat K 4 - ofNat K 6 * ofNat K 2 - ofNat K 5 * ofNat K 2 +
              ofNat K 5 * ofNat K 2 * ofNat K 4 + ofNat K 3 * ofNat K 9 * ofNat K 2) := by
        have h54 : ofNat K 54 = ofNat K 3 * ofNat K 6 * ofNat K 3 := by
          have : (54 : Nat) = 3 * 6 * 3 := rfl; rw [this, ofNat_mul, ofNat_mul]
        rw [h54]; grind
      have hzero : (ofNat K 6 - ofNat K 54) * (s2 * s2) +
            (ofNat K 6 * ofNat K 3 + ofNat K 5 * ofNat K 3 - ofNat K 2 * ofNat K 2 +
              ofNat K 2 * ofNat K 2 * ofNat K 4 - ofNat K 3 * ofNat K 9 * ofNat K 3 +
              ofNat K 3 * ofNat K 6 * ofNat K 2) * s2 +
            (ofNat K 6 * ofNat K 4 - ofNat K 6 * ofNat K 2 - ofNat K 5 * ofNat K 2 +
              ofNat K 5 * ofNat K 2 * ofNat K 4 + ofNat K 3 * ofNat K 9 * ofNat K 2) = 0 := by
        rw [hs2]
        have h1 : ofNat K 6 * ofNat K 2 + ofNat K 6 * ofNat K 4 - ofNat K 6 * ofNat K 2 -
            ofNat K 5 * ofNat K 2 + ofNat K 5 * ofNat K 2 * ofNat K 4 +
            ofNat K 3 * ofNat K 9 * ofNat K 2 = ofNat K 54 * ofNat K 2 := by
          simp only [← ofNat_mul]
          rw [← ofNat_add, ← ofNat_sub (by omega), ← ofNat_sub (by omega),
              ← ofNat_add, ← ofNat_add]
        have h2c : ofNat K 6 * ofNat K 3 + ofNat K 5 * ofNat K 3 - ofNat K 2 * ofNat K 2 +
            ofNat K 2 * ofNat K 2 * ofNat K 4 - ofNat K 3 * ofNat K 9 * ofNat K 3 +
            ofNat K 3 * ofNat K 6 * ofNat K 2 = 0 := by
          have hpos : ofNat K 6 * ofNat K 3 + ofNat K 5 * ofNat K 3 +
              ofNat K 2 * ofNat K 2 * ofNat K 4 + ofNat K 3 * ofNat K 6 * ofNat K 2 =
              ofNat K 2 * ofNat K 2 + ofNat K 3 * ofNat K 9 * ofNat K 3 := by
            simp only [← ofNat_mul, ← ofNat_add]
          clear h2_ne h3_ne h6_ne ht2 hw3 h6eq hL hR hpoly h1 hs2
          grind
        rw [h2c, zero_mul, add_zero]
        have h3c : (ofNat K 6 - ofNat K 54) * ofNat K 2 +
            (ofNat K 6 * ofNat K 4 - ofNat K 6 * ofNat K 2 - ofNat K 5 * ofNat K 2 +
              ofNat K 5 * ofNat K 2 * ofNat K 4 + ofNat K 3 * ofNat K 9 * ofNat K 2) = 0 := by
          clear h2_ne h3_ne h6_ne ht2 hw3 h6eq hL hR hpoly h2c hs2
          grind
        exact h3c
      have hsub := hpoly.trans hzero
      have hadd := congrArg (fun x => x + ofNat K 3 * (ofNat K 9 + ofNat K 6 * s2) * (ofNat K 3 * s2 - ofNat K 2)) hsub
      rwa [sub_add_cancel, zero_add'] at hadd
    have hinv := congrArg (fun x => OrderedField.inv (ofNat K 6) * x) hscaled
    rw [← mul_assoc, inv_mul_cancel h6_ne, one_mul',
      ← mul_assoc, inv_mul_cancel h6_ne, one_mul'] at hinv
    exact hinv
  · have hscaled : ofNat K 6 * (t + ofNat K 3 + w * (t + ofNat K 4)) = ofNat K 6 * lam := by
      have hL : ofNat K 6 * (t + ofNat K 3 + w * (t + ofNat K 4)) =
          ofNat K 3 * (ofNat K 2 * t) + ofNat K 6 * ofNat K 3 +
            (ofNat K 3 * w) * (ofNat K 2 * t + ofNat K 2 * ofNat K 4) := by
        rw [h6eq]; grind
      rw [hL, ht2, hw3]
      dsimp only [lam]
      have hpoly : ofNat K 3 * (ofNat K 3 * s2 - ofNat K 2) + ofNat K 6 * ofNat K 3 +
            (ofNat K 5 + ofNat K 2 * s2) * (ofNat K 3 * s2 - ofNat K 2 + ofNat K 2 * ofNat K 4) -
            ofNat K 6 * (ofNat K 9 + ofNat K 6 * s2) =
          ofNat K 6 * (s2 * s2) +
            (ofNat K 3 * ofNat K 3 + ofNat K 5 * ofNat K 3 - ofNat K 2 * ofNat K 2 +
              ofNat K 2 * ofNat K 2 * ofNat K 4 - ofNat K 6 * ofNat K 6) * s2 +
            (ofNat K 6 * ofNat K 3 - ofNat K 3 * ofNat K 2 - ofNat K 5 * ofNat K 2 +
              ofNat K 5 * ofNat K 2 * ofNat K 4 - ofNat K 6 * ofNat K 9) := by grind
      have hzero : ofNat K 6 * (s2 * s2) +
            (ofNat K 3 * ofNat K 3 + ofNat K 5 * ofNat K 3 - ofNat K 2 * ofNat K 2 +
              ofNat K 2 * ofNat K 2 * ofNat K 4 - ofNat K 6 * ofNat K 6) * s2 +
            (ofNat K 6 * ofNat K 3 - ofNat K 3 * ofNat K 2 - ofNat K 5 * ofNat K 2 +
              ofNat K 5 * ofNat K 2 * ofNat K 4 - ofNat K 6 * ofNat K 9) = 0 := by
        rw [hs2]
        have hc1 : ofNat K 3 * ofNat K 3 + ofNat K 5 * ofNat K 3 - ofNat K 2 * ofNat K 2 +
            ofNat K 2 * ofNat K 2 * ofNat K 4 - ofNat K 6 * ofNat K 6 = 0 := by
          simp only [← ofNat_mul]
          rw [← ofNat_add, ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_sub (by decide)]
          exact ofNat_zero
        have hc0 : ofNat K 6 * ofNat K 2 + (ofNat K 6 * ofNat K 3 - ofNat K 3 * ofNat K 2 -
            ofNat K 5 * ofNat K 2 + ofNat K 5 * ofNat K 2 * ofNat K 4 -
            ofNat K 6 * ofNat K 9) = 0 := by
          have hpos : ofNat K 6 * ofNat K 2 + ofNat K 6 * ofNat K 3 +
              ofNat K 5 * ofNat K 2 * ofNat K 4 =
              ofNat K 3 * ofNat K 2 + ofNat K 5 * ofNat K 2 + ofNat K 6 * ofNat K 9 := by
            simp only [← ofNat_mul, ← ofNat_add]
          clear h2_ne h3_ne h6_ne ht2 hw3 h6eq hL hpoly hc1 hs2
          grind
        rw [hc1, zero_mul, add_zero]
        exact hc0
      have hsub := hpoly.trans hzero
      have hadd := congrArg (fun x => x + ofNat K 6 * (ofNat K 9 + ofNat K 6 * s2)) hsub
      rwa [sub_add_cancel, zero_add'] at hadd
    have hinv := congrArg (fun x => OrderedField.inv (ofNat K 6) * x) hscaled
    rw [← mul_assoc, inv_mul_cancel h6_ne, one_mul',
      ← mul_assoc, inv_mul_cancel h6_ne, one_mul'] at hinv
    exact hinv

/-- Normalized `(3,1,1)` cross moment identity `u² = q`:
    for `u = (t² + 4t + 6) / (t² + 4)` and `q = (t + 4)² / (t² + 4)`,
    `2t² + 4t - 7 = 0` implies `u * u = q`. -/
theorem cross_moments_u_sq_eq_q (t : K)
    (ht : ofNat K 2 * t * t + ofNat K 4 * t - ofNat K 7 = 0) :
    let denom := t * t + ofNat K 4
    let u := (t * t + ofNat K 4 * t + ofNat K 6) / denom
    let q := ((t + ofNat K 4) * (t + ofNat K 4)) / denom
    u * u = q := by
  intro denom u q
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := by
    have : (4 : Nat) = 3 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h6 : ofNat K 6 = ofNat K 4 + ofNat K 2 := by
    have : (6 : Nat) = 4 + 2 := rfl; rw [this, ofNat_add]
  have h7 : ofNat K 7 = ofNat K 6 + 1 := by
    have : (7 : Nat) = 6 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hdenom_pos : 0 < denom := by
    have h := add_lt_add_of_le_of_lt' (sq_nonneg t) h4_pos
    rwa [zero_add'] at h
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  have hpoly : (t * t + ofNat K 4 * t + ofNat K 6) * (t * t + ofNat K 4 * t + ofNat K 6) -
      ((t + ofNat K 4) * (t + ofNat K 4)) * (t * t + ofNat K 4) =
      ofNat K 4 * (ofNat K 2 * t * t + ofNat K 4 * t - ofNat K 7) := by
    rw [h7, h6, h4, h3, h2]; grind
  rw [ht, mul_zero] at hpoly
  have hnum : (t * t + ofNat K 4 * t + ofNat K 6) * (t * t + ofNat K 4 * t + ofNat K 6) =
      ((t + ofNat K 4) * (t + ofNat K 4)) * denom := by
    have h := congrArg (fun x => x + ((t + ofNat K 4) * (t + ofNat K 4)) * denom) hpoly
    grind
  dsimp only [u, q]
  rw [div_mul_div _ _ _ _ hdenom_ne hdenom_ne, hnum]
  rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv, inv_mul' hdenom_ne hdenom_ne]
  calc ((t + ofNat K 4) * (t + ofNat K 4)) * denom *
        (OrderedField.inv denom * OrderedField.inv denom)
      = ((t + ofNat K 4) * (t + ofNat K 4)) * (denom * OrderedField.inv denom) *
          OrderedField.inv denom := by grind
    _ = ((t + ofNat K 4) * (t + ofNat K 4)) * 1 * OrderedField.inv denom := by
        rw [mul_inv_cancel' hdenom_ne]
    _ = ((t + ofNat K 4) * (t + ofNat K 4)) * OrderedField.inv denom := by rw [mul_one]

/-- Strict separation `F₅ < √5 / 3` via squared threshold comparison:
    `(t + 4)² / (9 (t² + 4)) < 5 / 9` because `5(t² + 4) - (t + 4)² = 4(t - 1)² > 0`
    when `t ≠ 1` (which holds since `3√2/2 - 1 = 1` would imply `9 · 2 = 16`). -/
theorem rankfive_strictly_below_sqrt5_third (s2 : K) (hs2 : s2 * s2 = ofNat K 2) :
    let t := ofNat K 3 * s2 / ofNat K 2 - 1
    (t + ofNat K 4) * (t + ofNat K 4) / (ofNat K 9 * (t * t + ofNat K 4)) <
      ofNat K 5 / ofNat K 9 := by
  intro t
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := by
    have : (4 : Nat) = 3 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h5 : ofNat K 5 = ofNat K 4 + 1 := by
    have : (5 : Nat) = 4 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := by
    have : (9 : Nat) = 3 * 3 := rfl; rw [this, ofNat_mul]
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h9_pos : (0 : K) < ofNat K 9 := ofNat_pos (by omega)
  have hdenom_pos : 0 < t * t + ofNat K 4 := by
    have h := add_lt_add_of_le_of_lt' (sq_nonneg t) h4_pos
    rwa [zero_add'] at h
  have ht_ne_1 : t - 1 ≠ 0 := by
    intro h0
    have ht1 : t = 1 := by grind
    have hs : ofNat K 3 * s2 / ofNat K 2 = ofNat K 2 := by
      dsimp only [t] at ht1; rw [h2]; grind
    have h3s2 : ofNat K 3 * s2 = ofNat K 4 := by
      have hmul := congrArg (fun x => x * ofNat K 2) hs
      rw [div_mul_cancel (ne_of_gt h2_pos)] at hmul
      have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [h4, h3, h2]; grind
      rw [h22] at hmul; exact hmul
    have hsq : (ofNat K 3 * s2) * (ofNat K 3 * s2) = ofNat K 4 * ofNat K 4 := by rw [h3s2]
    have h18 : (ofNat K 3 * s2) * (ofNat K 3 * s2) = ofNat K 9 * ofNat K 2 := by
      rw [h9]; calc (ofNat K 3 * s2) * (ofNat K 3 * s2) = (ofNat K 3 * ofNat K 3) * (s2 * s2) := by grind
        _ = (ofNat K 3 * ofNat K 3) * ofNat K 2 := by rw [hs2]
    rw [h18] at hsq
    have hdiff : ofNat K 9 * ofNat K 2 - ofNat K 4 * ofNat K 4 = ofNat K 2 := by
      rw [h9, h4, h3, h2]; grind
    rw [hsq, sub_self] at hdiff
    exact ne_of_gt h2_pos hdiff.symm
  have h4_sq_pos : 0 < ofNat K 4 * ((t - 1) * (t - 1)) :=
    mul_pos h4_pos (sq_pos_of_ne_zero' ht_ne_1)
  have hpoly : ofNat K 5 * (t * t + ofNat K 4) - (t + ofNat K 4) * (t + ofNat K 4) =
      ofNat K 4 * ((t - 1) * (t - 1)) := by
    rw [h5, h4, h3, h2]; grind
  rw [← hpoly] at h4_sq_pos
  have hlt : (t + ofNat K 4) * (t + ofNat K 4) < ofNat K 5 * (t * t + ofNat K 4) := by
    have h := add_lt_add_right ((t + ofNat K 4) * (t + ofNat K 4)) h4_sq_pos
    rwa [zero_add', sub_add_cancel] at h
  rw [div_lt_iff (mul_pos h9_pos hdenom_pos)]
  calc (t + ofNat K 4) * (t + ofNat K 4)
      < ofNat K 5 * (t * t + ofNat K 4) := hlt
    _ = (ofNat K 5 / ofNat K 9) * (ofNat K 9 * (t * t + ofNat K 4)) := by
        rw [OrderedField.div_eq_mul_inv]
        calc ofNat K 5 * (t * t + ofNat K 4)
            = ofNat K 5 * (ofNat K 9 * OrderedField.inv (ofNat K 9)) * (t * t + ofNat K 4) := by
                rw [mul_inv_cancel' (ne_of_gt h9_pos), mul_one]
          _ = ofNat K 5 * OrderedField.inv (ofNat K 9) * (ofNat K 9 * (t * t + ofNat K 4)) := by
                grind

/-- Sylvester's criterion for 3×3 symmetric matrices:
    if `a00 > 0`, `Δ2 = a00*a11 - a01² > 0`, and `Δ3 = det(A) > 0`, then
    the quadratic form `x^T A x ≥ 0` for all `x₀, x₁, x₂ : K`. -/
theorem symm3_psd_of_sylvester (a00 a01 a02 a11 a12 a22 : K)
    (h1 : 0 < a00)
    (h2 : 0 < a00 * a11 - a01 * a01)
    (h3 : 0 < a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
              a02 * (a01 * a12 - a11 * a02))
    (x0 x1 x2 : K) :
    0 ≤ a00 * x0 * x0 + a11 * x1 * x1 + a22 * x2 * x2 +
      ofNat K 2 * (a01 * x0 * x1 + a02 * x0 * x2 + a12 * x1 * x2) := by
  let d2 := a00 * a11 - a01 * a01
  let d3 := a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
    a02 * (a01 * a12 - a11 * a02)
  let c1 := a00 * x0 + a01 * x1 + a02 * x2
  let c2 := d2 * x1 + (a00 * a12 - a01 * a02) * x2
  have h2_eq : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hd_pos : 0 < a00 * d2 := mul_pos h1 h2
  have hid : a00 * d2 * (a00 * x0 * x0 + a11 * x1 * x1 + a22 * x2 * x2 +
      ofNat K 2 * (a01 * x0 * x1 + a02 * x0 * x2 + a12 * x1 * x2)) =
      d2 * (c1 * c1) + c2 * c2 + a00 * (d3 * (x2 * x2)) := by
    dsimp only [d2, d3, c1, c2]
    clear h1 h2 h3 hd_pos
    rw [h2_eq]
    grind
  have hrhs : 0 ≤ d2 * (c1 * c1) + c2 * c2 + a00 * (d3 * (x2 * x2)) :=
    add_nonneg' (add_nonneg' (mul_nonneg (le_of_lt h2) (sq_nonneg c1)) (sq_nonneg c2))
      (mul_nonneg (le_of_lt h1) (mul_nonneg (le_of_lt h3) (sq_nonneg x2)))
  rw [← hid] at hrhs
  have hinv := mul_le_mul_of_nonneg_left hrhs (le_of_lt (inv_pos hd_pos))
  rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hd_pos), one_mul'] at hinv
  exact hinv

/-- Exact Sylvester leading principal minors of `λI - M_{(3,2)}` at `λ = 9 + 6√2`,
    `w = (5 + 2√2)/3`:
    `Δ₁ = (8 + 14√2)/3 > 0`, `Δ₂ = (85 + 40√2)/3 > 0`, `Δ₃ = 4√2 > 0`. -/
theorem orbit_32_sylvester_minors (s2 : K) (hs2_pos : 0 < s2) (hs2 : s2 * s2 = ofNat K 2) :
    let w := (ofNat K 5 + ofNat K 2 * s2) / ofNat K 3
    let lam := ofNat K 9 + ofNat K 6 * s2
    let a00 := lam - (ofNat K 3 + ofNat K 2 * w)
    let a01 := -(1 + ofNat K 2 * w)
    let a02 := -(s2 + w * s2)
    let a11 := lam - (ofNat K 3 + ofNat K 2 * w)
    let a12 := -(w * s2)
    let a22 := lam - (ofNat K 2 + w)
    (a00 = (ofNat K 8 + ofNat K 14 * s2) / ofNat K 3) ∧
    (a00 * a11 - a01 * a01 = (ofNat K 85 + ofNat K 40 * s2) / ofNat K 3) ∧
    (a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
      a02 * (a01 * a12 - a11 * a02) = ofNat K 4 * s2) ∧
    (0 < a00) ∧ (0 < a00 * a11 - a01 * a01) ∧
    (0 < a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
      a02 * (a01 * a12 - a11 * a02)) := by
  intro w lam a00 a01 a02 a11 a12 a22
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h9_ne : ofNat K 9 ≠ 0 := ofNat_ne_zero (by omega)
  have h27_ne : ofNat K 27 ≠ 0 := ofNat_ne_zero (by omega)
  have hw3 : ofNat K 3 * w = ofNat K 5 + ofNat K 2 * s2 := by
    dsimp only [w]; exact mul_div_cancel_left' h3_ne
  have hd1 : a00 = (ofNat K 8 + ofNat K 14 * s2) / ofNat K 3 := by
    rw [eq_div_iff' h3_ne]
    dsimp only [a00, lam]
    have hmul : (ofNat K 9 + ofNat K 6 * s2 - (ofNat K 3 + ofNat K 2 * w)) * ofNat K 3 =
        ofNat K 3 * ofNat K 9 + ofNat K 3 * ofNat K 6 * s2 - ofNat K 3 * ofNat K 3 -
          ofNat K 2 * (ofNat K 3 * w) := by grind
    rw [hmul, hw3]
    have hc0 : ofNat K 3 * ofNat K 9 - ofNat K 3 * ofNat K 3 - ofNat K 2 * ofNat K 5 = ofNat K 8 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega), ← ofNat_sub (by omega)]
    have hc1 : ofNat K 3 * ofNat K 6 - ofNat K 2 * ofNat K 2 = ofNat K 14 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega)]
    calc ofNat K 3 * ofNat K 9 + ofNat K 3 * ofNat K 6 * s2 - ofNat K 3 * ofNat K 3 -
          ofNat K 2 * (ofNat K 5 + ofNat K 2 * s2)
        = (ofNat K 3 * ofNat K 9 - ofNat K 3 * ofNat K 3 - ofNat K 2 * ofNat K 5) +
          (ofNat K 3 * ofNat K 6 - ofNat K 2 * ofNat K 2) * s2 := by
            clear hw3 h3_pos h3_ne h9_ne h27_ne
            grind
      _ = ofNat K 8 + ofNat K 14 * s2 := by rw [hc0, hc1]
  have ha00_3 : ofNat K 3 * a00 = ofNat K 8 + ofNat K 14 * s2 := by
    rw [hd1, mul_div_cancel_left' h3_ne]
  have ha01_3 : ofNat K 3 * a01 = -(ofNat K 13 + ofNat K 4 * s2) := by
    dsimp only [a01]
    have hmul : ofNat K 3 * -(1 + ofNat K 2 * w) =
        -(ofNat K 3 + ofNat K 2 * (ofNat K 3 * w)) := by grind
    rw [hmul, hw3]
    have hc0 : ofNat K 3 + ofNat K 2 * ofNat K 5 = ofNat K 13 := by
      rw [← ofNat_mul, ← ofNat_add]
    have hc1 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
    rw [left_distrib, ← add_assoc, hc0, ← mul_assoc, hc1]
  have hd2 : a00 * a11 - a01 * a01 = (ofNat K 85 + ofNat K 40 * s2) / ofNat K 3 := by
    rw [eq_div_iff' h3_ne]
    have ha11 : a11 = a00 := rfl
    rw [ha11]
    have hscaled : ofNat K 9 * ((a00 * a00 - a01 * a01) * ofNat K 3) =
        ofNat K 9 * (ofNat K 85 + ofNat K 40 * s2) := by
      have h9eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by
        have : (9 : Nat) = 3 * 3 := rfl; rw [this, ofNat_mul]
      have hL : ofNat K 9 * ((a00 * a00 - a01 * a01) * ofNat K 3) =
          ofNat K 3 * ((ofNat K 3 * a00) * (ofNat K 3 * a00) -
            (ofNat K 3 * a01) * (ofNat K 3 * a01)) := by
        rw [h9eq]; grind
      rw [hL, ha00_3, ha01_3]
      have hexp : (ofNat K 8 + ofNat K 14 * s2) * (ofNat K 8 + ofNat K 14 * s2) -
          -(ofNat K 13 + ofNat K 4 * s2) * -(ofNat K 13 + ofNat K 4 * s2) =
          (ofNat K 14 * ofNat K 14 - ofNat K 4 * ofNat K 4) * (s2 * s2) +
            (ofNat K 2 * ofNat K 8 * ofNat K 14 - ofNat K 2 * ofNat K 13 * ofNat K 4) * s2 +
            (ofNat K 8 * ofNat K 8 - ofNat K 13 * ofNat K 13) := by
        have h2eq : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [h2eq]; grind
      rw [hexp, hs2]
      have hc0 : (ofNat K 14 * ofNat K 14 - ofNat K 4 * ofNat K 4) * ofNat K 2 +
          ofNat K 8 * ofNat K 8 - ofNat K 13 * ofNat K 13 = ofNat K 255 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega), ← ofNat_mul,
            ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_sub (by omega)]
      have hc1 : ofNat K 2 * ofNat K 8 * ofNat K 14 - ofNat K 2 * ofNat K 13 * ofNat K 4 =
          ofNat K 120 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega)]
      have h255 : ofNat K 255 = ofNat K 3 * ofNat K 85 := by
        have : (255 : Nat) = 3 * 85 := rfl; rw [this, ofNat_mul]
      have h120 : ofNat K 120 = ofNat K 3 * ofNat K 40 := by
        have : (120 : Nat) = 3 * 40 := rfl; rw [this, ofNat_mul]
      rw [h9eq]
      calc ofNat K 3 * ((ofNat K 14 * ofNat K 14 - ofNat K 4 * ofNat K 4) * ofNat K 2 +
            (ofNat K 2 * ofNat K 8 * ofNat K 14 - ofNat K 2 * ofNat K 13 * ofNat K 4) * s2 +
            (ofNat K 8 * ofNat K 8 - ofNat K 13 * ofNat K 13))
          = ofNat K 3 * ((ofNat K 14 * ofNat K 14 - ofNat K 4 * ofNat K 4) * ofNat K 2 +
            ofNat K 8 * ofNat K 8 - ofNat K 13 * ofNat K 13 +
            (ofNat K 2 * ofNat K 8 * ofNat K 14 - ofNat K 2 * ofNat K 13 * ofNat K 4) * s2) := by
              grind
        _ = ofNat K 3 * (ofNat K 255 + ofNat K 120 * s2) := by rw [hc0, hc1]
        _ = (ofNat K 3 * ofNat K 3) * (ofNat K 85 + ofNat K 40 * s2) := by
            rw [h255, h120]; grind
    have hinv := congrArg (fun x => OrderedField.inv (ofNat K 9) * x) hscaled
    rw [← mul_assoc, inv_mul_cancel h9_ne, one_mul',
      ← mul_assoc, inv_mul_cancel h9_ne, one_mul'] at hinv
    exact hinv
  have hd3 : a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
      a02 * (a01 * a12 - a11 * a02) = ofNat K 4 * s2 := by
    have ha11_3 : ofNat K 3 * a11 = ofNat K 8 + ofNat K 14 * s2 := ha00_3
    have ha02_3 : ofNat K 3 * a02 = -(ofNat K 8 * s2 + ofNat K 4) := by
      dsimp only [a02]
      have hmul : ofNat K 3 * -(s2 + w * s2) = -(ofNat K 3 * s2 + (ofNat K 3 * w) * s2) := by grind
      rw [hmul, hw3]
      have hc1 : ofNat K 3 + ofNat K 5 = ofNat K 8 := by rw [← ofNat_add]
      have hc0 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
      calc -(ofNat K 3 * s2 + (ofNat K 5 + ofNat K 2 * s2) * s2)
          = -((ofNat K 3 + ofNat K 5) * s2 + ofNat K 2 * (s2 * s2)) := by grind
        _ = -(ofNat K 8 * s2 + ofNat K 4) := by rw [hc1, hs2, hc0]
    have ha12_3 : ofNat K 3 * a12 = -(ofNat K 5 * s2 + ofNat K 4) := by
      dsimp only [a12]
      have hmul : ofNat K 3 * -(w * s2) = -((ofNat K 3 * w) * s2) := by grind
      rw [hmul, hw3]
      have hc0 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
      calc -((ofNat K 5 + ofNat K 2 * s2) * s2)
          = -(ofNat K 5 * s2 + ofNat K 2 * (s2 * s2)) := by grind
        _ = -(ofNat K 5 * s2 + ofNat K 4) := by rw [hs2, hc0]
    have ha22_3 : ofNat K 3 * a22 = ofNat K 16 + ofNat K 16 * s2 := by
      dsimp only [a22, lam]
      have hmul : ofNat K 3 * (ofNat K 9 + ofNat K 6 * s2 - (ofNat K 2 + w)) =
          ofNat K 3 * ofNat K 9 + ofNat K 3 * ofNat K 6 * s2 - ofNat K 3 * ofNat K 2 -
            ofNat K 3 * w := by grind
      rw [hmul, hw3]
      have hc0 : ofNat K 3 * ofNat K 9 - ofNat K 3 * ofNat K 2 - ofNat K 5 = ofNat K 16 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega), ← ofNat_sub (by omega)]
      have hc1 : ofNat K 3 * ofNat K 6 - ofNat K 2 = ofNat K 16 := by
        rw [← ofNat_mul, ← ofNat_sub (by omega)]
      have hreorder : ofNat K 3 * ofNat K 9 + ofNat K 3 * ofNat K 6 * s2 -
          ofNat K 3 * ofNat K 2 - (ofNat K 5 + ofNat K 2 * s2) =
          (ofNat K 3 * ofNat K 9 - ofNat K 3 * ofNat K 2 - ofNat K 5) +
          (ofNat K 3 * ofNat K 6 - ofNat K 2) * s2 := by
        clear hd1 ha00_3 ha01_3 hd2 ha11_3 ha02_3 ha12_3 hw3
        grind
      rw [hreorder, hc0, hc1]
    have hscaled : ofNat K 27 * (a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
        a02 * (a01 * a12 - a11 * a02)) = ofNat K 27 * (ofNat K 4 * s2) := by
      have h27eq : ofNat K 27 = ofNat K 3 * ofNat K 3 * ofNat K 3 := by
        have : (27 : Nat) = 3 * 3 * 3 := rfl; rw [this, ofNat_mul, ofNat_mul]
      have hL : ofNat K 27 * (a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
          a02 * (a01 * a12 - a11 * a02)) =
          (ofNat K 3 * a00) * ((ofNat K 3 * a11) * (ofNat K 3 * a22) -
            (ofNat K 3 * a12) * (ofNat K 3 * a12)) -
          (ofNat K 3 * a01) * ((ofNat K 3 * a01) * (ofNat K 3 * a22) -
            (ofNat K 3 * a12) * (ofNat K 3 * a02)) +
          (ofNat K 3 * a02) * ((ofNat K 3 * a01) * (ofNat K 3 * a12) -
            (ofNat K 3 * a11) * (ofNat K 3 * a02)) := by
        rw [h27eq]; grind
      rw [hL, ha00_3, ha01_3, ha02_3, ha12_3, ha22_3]
      have hm0 : (ofNat K 8 + ofNat K 14 * s2) * (ofNat K 16 + ofNat K 16 * s2) -
          (-(ofNat K 5 * s2 + ofNat K 4)) * (-(ofNat K 5 * s2 + ofNat K 4)) =
          ofNat K 510 + ofNat K 312 * s2 := by
        have hstep : (ofNat K 8 + ofNat K 14 * s2) * (ofNat K 16 + ofNat K 16 * s2) -
            (-(ofNat K 5 * s2 + ofNat K 4)) * (-(ofNat K 5 * s2 + ofNat K 4)) =
            (ofNat K 14 * ofNat K 16 - ofNat K 5 * ofNat K 5) * (s2 * s2) +
              (ofNat K 8 * ofNat K 16 + ofNat K 14 * ofNat K 16 -
                ofNat K 2 * ofNat K 5 * ofNat K 4) * s2 +
              (ofNat K 8 * ofNat K 16 - ofNat K 4 * ofNat K 4) := by
          have h2eq : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [h2eq]; grind
        rw [hstep, hs2]
        have hc0 : (ofNat K 14 * ofNat K 16 - ofNat K 5 * ofNat K 5) * ofNat K 2 +
            ofNat K 8 * ofNat K 16 - ofNat K 4 * ofNat K 4 = ofNat K 510 := by
          simp only [← ofNat_mul]
          rw [← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_add, ← ofNat_sub (by decide)]
        have hc1 : ofNat K 8 * ofNat K 16 + ofNat K 14 * ofNat K 16 -
            ofNat K 2 * ofNat K 5 * ofNat K 4 = ofNat K 312 := by
          simp only [← ofNat_mul]
          rw [← ofNat_add, ← ofNat_sub (by decide)]
        calc (ofNat K 14 * ofNat K 16 - ofNat K 5 * ofNat K 5) * ofNat K 2 +
              (ofNat K 8 * ofNat K 16 + ofNat K 14 * ofNat K 16 -
                ofNat K 2 * ofNat K 5 * ofNat K 4) * s2 +
              (ofNat K 8 * ofNat K 16 - ofNat K 4 * ofNat K 4)
            = ((ofNat K 14 * ofNat K 16 - ofNat K 5 * ofNat K 5) * ofNat K 2 +
                ofNat K 8 * ofNat K 16 - ofNat K 4 * ofNat K 4) +
              (ofNat K 8 * ofNat K 16 + ofNat K 14 * ofNat K 16 -
                ofNat K 2 * ofNat K 5 * ofNat K 4) * s2 := by
              clear hd1 ha00_3 ha01_3 hd2 ha11_3 hw3 h3_pos h3_ne h9_ne h27_ne hc0 hc1 hs2 hs2_pos
              grind
          _ = ofNat K 510 + ofNat K 312 * s2 := by rw [hc0, hc1]
      have ht1 : (ofNat K 8 + ofNat K 14 * s2) * (ofNat K 510 + ofNat K 312 * s2) =
          ofNat K 12816 + ofNat K 9636 * s2 := by
        have hstep : (ofNat K 8 + ofNat K 14 * s2) * (ofNat K 510 + ofNat K 312 * s2) =
            ofNat K 14 * ofNat K 312 * (s2 * s2) +
              (ofNat K 8 * ofNat K 312 + ofNat K 14 * ofNat K 510) * s2 +
              ofNat K 8 * ofNat K 510 := by grind
        rw [hstep, hs2]
        have hc0 : ofNat K 14 * ofNat K 312 * ofNat K 2 + ofNat K 8 * ofNat K 510 =
            ofNat K 12816 := by
          simp only [← ofNat_mul]; rw [← ofNat_add]
        have hc1 : ofNat K 8 * ofNat K 312 + ofNat K 14 * ofNat K 510 = ofNat K 9636 := by
          simp only [← ofNat_mul]; rw [← ofNat_add]
        rw [add_assoc, add_comm (_ * s2), ← add_assoc, hc0, hc1]
      have hm1 : (-(ofNat K 13 + ofNat K 4 * s2)) * (ofNat K 16 + ofNat K 16 * s2) -
          (-(ofNat K 5 * s2 + ofNat K 4)) * (-(ofNat K 8 * s2 + ofNat K 4)) =
          -(ofNat K 432 + ofNat K 324 * s2) := by
        have hstep : (-(ofNat K 13 + ofNat K 4 * s2)) * (ofNat K 16 + ofNat K 16 * s2) -
            (-(ofNat K 5 * s2 + ofNat K 4)) * (-(ofNat K 8 * s2 + ofNat K 4)) =
            -((ofNat K 4 * ofNat K 16 + ofNat K 5 * ofNat K 8) * (s2 * s2) +
              (ofNat K 13 * ofNat K 16 + ofNat K 4 * ofNat K 16 +
                ofNat K 5 * ofNat K 4 + ofNat K 4 * ofNat K 8) * s2 +
              (ofNat K 13 * ofNat K 16 + ofNat K 4 * ofNat K 4)) := by grind
        rw [hstep, hs2]
        have hc0 : (ofNat K 4 * ofNat K 16 + ofNat K 5 * ofNat K 8) * ofNat K 2 +
            (ofNat K 13 * ofNat K 16 + ofNat K 4 * ofNat K 4) = ofNat K 432 := by
          simp only [← ofNat_mul]; simp only [← ofNat_add, ← ofNat_mul]
        have hc1 : ofNat K 13 * ofNat K 16 + ofNat K 4 * ofNat K 16 +
            ofNat K 5 * ofNat K 4 + ofNat K 4 * ofNat K 8 = ofNat K 324 := by
          simp only [← ofNat_mul, ← ofNat_add]
        rw [add_assoc, add_comm (_ * s2), ← add_assoc, hc0, hc1]
      have ht2p : (-(ofNat K 13 + ofNat K 4 * s2)) * (-(ofNat K 432 + ofNat K 324 * s2)) =
          ofNat K 8208 + ofNat K 5940 * s2 := by
        have hstep : (-(ofNat K 13 + ofNat K 4 * s2)) * (-(ofNat K 432 + ofNat K 324 * s2)) =
            ofNat K 4 * ofNat K 324 * (s2 * s2) +
              (ofNat K 13 * ofNat K 324 + ofNat K 4 * ofNat K 432) * s2 +
              ofNat K 13 * ofNat K 432 := by grind
        rw [hstep, hs2]
        have hc0 : ofNat K 4 * ofNat K 324 * ofNat K 2 + ofNat K 13 * ofNat K 432 =
            ofNat K 8208 := by
          simp only [← ofNat_mul]; rw [← ofNat_add]
        have hc1 : ofNat K 13 * ofNat K 324 + ofNat K 4 * ofNat K 432 = ofNat K 5940 := by
          simp only [← ofNat_mul]; rw [← ofNat_add]
        rw [add_assoc, add_comm (_ * s2), ← add_assoc, hc0, hc1]
      have hm2 : (-(ofNat K 13 + ofNat K 4 * s2)) * (-(ofNat K 5 * s2 + ofNat K 4)) -
          (ofNat K 8 + ofNat K 14 * s2) * (-(ofNat K 8 * s2 + ofNat K 4)) =
          ofNat K 348 + ofNat K 201 * s2 := by
        have hstep : (-(ofNat K 13 + ofNat K 4 * s2)) * (-(ofNat K 5 * s2 + ofNat K 4)) -
            (ofNat K 8 + ofNat K 14 * s2) * (-(ofNat K 8 * s2 + ofNat K 4)) =
            (ofNat K 4 * ofNat K 5 + ofNat K 14 * ofNat K 8) * (s2 * s2) +
              (ofNat K 13 * ofNat K 5 + ofNat K 4 * ofNat K 4 +
                ofNat K 8 * ofNat K 8 + ofNat K 14 * ofNat K 4) * s2 +
              (ofNat K 13 * ofNat K 4 + ofNat K 8 * ofNat K 4) := by grind
        rw [hstep, hs2]
        have hc0 : (ofNat K 4 * ofNat K 5 + ofNat K 14 * ofNat K 8) * ofNat K 2 +
            (ofNat K 13 * ofNat K 4 + ofNat K 8 * ofNat K 4) = ofNat K 348 := by
          simp only [← ofNat_mul]; simp only [← ofNat_add, ← ofNat_mul]
        have hc1 : ofNat K 13 * ofNat K 5 + ofNat K 4 * ofNat K 4 +
            ofNat K 8 * ofNat K 8 + ofNat K 14 * ofNat K 4 = ofNat K 201 := by
          simp only [← ofNat_mul, ← ofNat_add]
        rw [add_assoc, add_comm (_ * s2), ← add_assoc, hc0, hc1]
      have ht3p : (-(ofNat K 8 * s2 + ofNat K 4)) * (ofNat K 348 + ofNat K 201 * s2) =
          -(ofNat K 4608 + ofNat K 3588 * s2) := by
        have hstep : (-(ofNat K 8 * s2 + ofNat K 4)) * (ofNat K 348 + ofNat K 201 * s2) =
            -(ofNat K 8 * ofNat K 201 * (s2 * s2) +
              (ofNat K 4 * ofNat K 201 + ofNat K 8 * ofNat K 348) * s2 +
              ofNat K 4 * ofNat K 348) := by grind
        rw [hstep, hs2]
        have hc0 : ofNat K 8 * ofNat K 201 * ofNat K 2 + ofNat K 4 * ofNat K 348 =
            ofNat K 4608 := by
          simp only [← ofNat_mul]; rw [← ofNat_add]
        have hc1 : ofNat K 4 * ofNat K 201 + ofNat K 8 * ofNat K 348 = ofNat K 3588 := by
          simp only [← ofNat_mul]; rw [← ofNat_add]
        rw [add_assoc, add_comm (_ * s2), ← add_assoc, hc0, hc1]
      rw [hm0, ht1, hm1, ht2p, hm2, ht3p]
      have hc0 : ofNat K 12816 - ofNat K 8208 - ofNat K 4608 = 0 := by
        rw [← ofNat_sub (by decide), ← ofNat_sub (by decide)]; exact ofNat_zero
      have hc1 : ofNat K 9636 - ofNat K 5940 - ofNat K 3588 = ofNat K 27 * ofNat K 4 := by
        rw [← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_mul]
      calc (ofNat K 12816 + ofNat K 9636 * s2) - (ofNat K 8208 + ofNat K 5940 * s2) +
            -(ofNat K 4608 + ofNat K 3588 * s2)
          = (ofNat K 12816 - ofNat K 8208 - ofNat K 4608) +
              (ofNat K 9636 - ofNat K 5940 - ofNat K 3588) * s2 := by
            clear hd1 ha00_3 ha01_3 hd2 ha11_3 ha02_3 ha12_3 ha22_3 hw3 hm0 ht1 hm1 ht2p hm2 ht3p hc0 hc1
            grind
        _ = ofNat K 27 * (ofNat K 4 * s2) := by rw [hc0, hc1, zero_add', mul_assoc]
    have hinv := congrArg (fun x => OrderedField.inv (ofNat K 27) * x) hscaled
    rw [← mul_assoc, inv_mul_cancel h27_ne, one_mul',
      ← mul_assoc, inv_mul_cancel h27_ne, one_mul'] at hinv
    exact hinv
  have hpos1 : 0 < a00 := by
    rw [hd1]
    exact div_pos (add_pos' (ofNat_pos (by omega)) (mul_pos (ofNat_pos (by omega)) hs2_pos)) h3_pos
  have hpos2 : 0 < a00 * a11 - a01 * a01 := by
    rw [hd2]
    exact div_pos (add_pos' (ofNat_pos (by omega)) (mul_pos (ofNat_pos (by omega)) hs2_pos)) h3_pos
  have hpos3 : 0 < a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) +
      a02 * (a01 * a12 - a11 * a02) := by
    rw [hd3]
    exact mul_pos (ofNat_pos (by omega)) hs2_pos
  exact ⟨hd1, hd2, hd3, hpos1, hpos2, hpos3⟩

end RankFive

/-! ## 3. Rank-7 `(3,3,1)` Perron Seed and Complete Two-Qutrit Staircase -/

section RankSevenAndStaircase

/-- Golden ratio `φ = (1 + √5)/2` satisfies `φ² = φ + 1`. -/
theorem golden_phi_sq (s5 : K) (hs5 : s5 * s5 = ofNat K 5) :
    let phi := (1 + s5) / ofNat K 2
    phi * phi = phi + 1 := by
  intro phi
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h5 : ofNat K 5 = ofNat K 4 + 1 := by
    have : (5 : Nat) = 4 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 2 * ofNat K 2 := by
    have : (4 : Nat) = 2 * 2 := rfl; rw [this, ofNat_mul]
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  dsimp only [phi]
  rw [div_mul_div _ _ _ _ h2_ne h2_ne, ← h4]
  have hnum : (1 + s5) * (1 + s5) = ofNat K 4 * ((1 + s5) / ofNat K 2 + 1) := by
    have h1 : (1 + s5) * (1 + s5) = 1 + ofNat K 2 * s5 + s5 * s5 := by rw [h2]; grind
    rw [h1, hs5, h5, h4]
    have hmul : ofNat K 2 * ofNat K 2 * ((1 + s5) / ofNat K 2 + 1) =
        ofNat K 2 * (ofNat K 2 * ((1 + s5) / ofNat K 2)) + ofNat K 2 * ofNat K 2 := by grind
    rw [hmul, mul_div_cancel_left' h2_ne, h2]; grind
  rw [hnum, OrderedField.div_eq_mul_inv]
  calc (ofNat K 4 * ((1 + s5) / ofNat K 2 + 1)) * OrderedField.inv (ofNat K 4)
      = (ofNat K 4 * OrderedField.inv (ofNat K 4)) * ((1 + s5) / ofNat K 2 + 1) := by grind
    _ = 1 * ((1 + s5) / ofNat K 2 + 1) := by rw [mul_inv_cancel' h4_ne]
    _ = (1 + s5) / ofNat K 2 + 1 := one_mul' _

/-- Rank-7 `(3,3,1)` orbit eigenvector of `R + C = [[3, 2, 1], [1, 4, 0], [2, 0, 2]]`:
    `v = (1, φ/2, φ - 1)` has eigenvalue `3 + √5 = 2 φ²`,
    squared norm `2 + φ² + (φ - 1)² = 5`, and sum `1 + 3φ = √5 φ²`. -/
theorem rankseven_orbit_eigenvector (s5 : K) (hs5 : s5 * s5 = ofNat K 5) :
    let phi := (1 + s5) / ofNat K 2
    let lam := ofNat K 3 + s5
    let v0 : K := 1
    let v1 := phi / ofNat K 2
    let v2 := phi - 1
    (lam = ofNat K 2 * (phi * phi)) ∧
    (ofNat K 3 * v0 + ofNat K 2 * v1 + v2 = lam * v0) ∧
    (v0 + ofNat K 4 * v1 = lam * v1) ∧
    (ofNat K 2 * v0 + ofNat K 2 * v2 = lam * v2) ∧
    (ofNat K 2 * (v0 * v0) + ofNat K 4 * (v1 * v1) + v2 * v2 = ofNat K 5) ∧
    (ofNat K 2 * v0 + ofNat K 4 * v1 + v2 = s5 * (phi * phi)) := by
  intro phi lam v0 v1 v2
  have hphi2 : phi * phi = phi + 1 := golden_phi_sq s5 hs5
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := by
    have : (4 : Nat) = 3 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h5 : ofNat K 5 = ofNat K 4 + 1 := by
    have : (5 : Nat) = 4 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h2phi : ofNat K 2 * phi = 1 + s5 := by
    dsimp only [phi]; exact mul_div_cancel_left' h2_ne
  have hlam : lam = ofNat K 2 * (phi * phi) := by
    rw [hphi2]; dsimp only [lam]; rw [left_distrib, h2phi, mul_one, h3, h2]; grind
  have h4v1 : ofNat K 4 * v1 = ofNat K 2 * phi := by
    dsimp only [v1]
    have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [h4, h3, h2]; grind
    rw [h4eq, mul_assoc, mul_div_cancel_left' h2_ne]
  have h2v1 : ofNat K 2 * v1 = phi := by
    dsimp only [v1]; exact mul_div_cancel_left' h2_ne
  refine ⟨hlam, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2v1, hlam, hphi2]
    dsimp only [v0, v2]; rw [h3, h2]; grind
  · rw [h4v1, hlam]
    dsimp only [v0, v1]
    have hR : ofNat K 2 * (phi * phi) * (phi / ofNat K 2) = phi * phi * phi := by
      calc ofNat K 2 * (phi * phi) * (phi / ofNat K 2)
          = (phi * phi) * (ofNat K 2 * (phi / ofNat K 2)) := by grind
        _ = (phi * phi) * phi := by rw [mul_div_cancel_left' h2_ne]
        _ = phi * phi * phi := rfl
    rw [hR]
    calc 1 + ofNat K 2 * phi = phi + (phi + 1) := by rw [h2]; grind
      _ = phi + phi * phi := by rw [hphi2]
      _ = (phi + 1) * phi := by grind
      _ = (phi * phi) * phi := by rw [hphi2]
  · rw [hlam, hphi2]
    dsimp only [v0, v2]
    have hsq : (phi + 1) * (phi - 1) = phi * phi - 1 := by grind
    rw [mul_assoc, hsq, hphi2]; grind
  · have h4v1sq : ofNat K 4 * (v1 * v1) = phi * phi := by
      dsimp only [v1]
      rw [div_mul_div _ _ _ _ h2_ne h2_ne]
      have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [h4, h3, h2]; grind
      rw [← h4eq]
      exact mul_div_cancel_left' h4_ne
    rw [h4v1sq]
    dsimp only [v0, v2]
    have hsub : (phi - 1) * (phi - 1) = phi * phi - ofNat K 2 * phi + 1 := by rw [h2]; grind
    rw [hsub, hphi2, h5, h4, h3, h2]; grind
  · rw [h4v1]
    dsimp only [v0, v2]
    have h13 : ofNat K 2 * 1 + ofNat K 2 * phi + (phi - 1) = 1 + ofNat K 3 * phi := by
      rw [h3, h2]; grind
    rw [h13, hphi2]
    have h2L : ofNat K 2 * (1 + ofNat K 3 * phi) = ofNat K 2 + ofNat K 3 * (ofNat K 2 * phi) := by
      grind
    have h2R : ofNat K 2 * (s5 * (phi + 1)) = s5 * (ofNat K 2 * phi + ofNat K 2) := by grind
    have heq : ofNat K 2 * (1 + ofNat K 3 * phi) = ofNat K 2 * (s5 * (phi + 1)) := by
      rw [h2L, h2R, h2phi, h3, h2]
      have hid : (1 + 1) + (1 + 1 + 1) * (1 + s5) = (1 + 1 + 1 + 1 + 1) + (1 + 1 + 1) * s5 := by
        grind
      have h5eq : (1 + 1 + 1 + 1 + 1 : K) = s5 * s5 := by
        rw [hs5, h5, h4, h3, h2]
      rw [hid, h5eq]; grind
    have hinv := congrArg (fun x => OrderedField.inv (ofNat K 2) * x) heq
    rw [← mul_assoc, inv_mul_cancel h2_ne, one_mul',
      ← mul_assoc, inv_mul_cancel h2_ne, one_mul'] at hinv
    exact hinv

/-- Strict ordering of the squared thresholds for the complete two-qutrit staircase:
    `f₁² < f₂² < f₃² < f₄² < f₅² < f₆² < f₇² < f₈²`,
    where `f₁ = 1/3`, `f₂ = √2/3`, `f₃ = √3/3`, `f₄ = 2/3`, `f₅ = (t+4)/(3√(t²+4))`,
    `f₆ = √6/3`, `f₇ = (3+√5)/6`, `f₈ = 2/(5-2√2)`. -/
theorem two_qutrit_staircase_strict_chain (s2 s5 : K)
    (hs2_pos : 0 < s2) (hs2 : s2 * s2 = ofNat K 2)
    (hs5_pos : 0 < s5) (hs5 : s5 * s5 = ofNat K 5) :
    let t := ofNat K 3 * s2 / ofNat K 2 - 1
    let f1sq := (1 : K) / ofNat K 9
    let f2sq := ofNat K 2 / ofNat K 9
    let f3sq := ofNat K 3 / ofNat K 9
    let f4sq := ofNat K 4 / ofNat K 9
    let f5sq := (t + ofNat K 4) * (t + ofNat K 4) / (ofNat K 9 * (t * t + ofNat K 4))
    let f6sq := ofNat K 6 / ofNat K 9
    let f7sq := (ofNat K 3 + s5) * (ofNat K 3 + s5) / ofNat K 36
    let f8sq := ofNat K 4 / ((ofNat K 5 - ofNat K 2 * s2) * (ofNat K 5 - ofNat K 2 * s2))
    f1sq < f2sq ∧ f2sq < f3sq ∧ f3sq < f4sq ∧ f4sq < f5sq ∧
    f5sq < f6sq ∧ f6sq < f7sq ∧ f7sq < f8sq := by
  intro t f1sq f2sq f3sq f4sq f5sq f6sq f7sq f8sq
  have h2 : ofNat K 2 = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by
    have : (3 : Nat) = 2 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h4 : ofNat K 4 = ofNat K 3 + 1 := by
    have : (4 : Nat) = 3 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h5 : ofNat K 5 = ofNat K 4 + 1 := by
    have : (5 : Nat) = 4 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h6 : ofNat K 6 = ofNat K 5 + 1 := by
    have : (6 : Nat) = 5 + 1 := rfl; rw [this, ofNat_add, ofNat_one]
  have h9 : ofNat K 9 = ofNat K 6 + ofNat K 3 := by
    have : (9 : Nat) = 6 + 3 := rfl; rw [this, ofNat_add]
  have h36 : ofNat K 36 = ofNat K 9 * ofNat K 4 := by
    have : (36 : Nat) = 9 * 4 := rfl; rw [this, ofNat_mul]
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h5_pos : (0 : K) < ofNat K 5 := ofNat_pos (by omega)
  have h6_pos : (0 : K) < ofNat K 6 := ofNat_pos (by omega)
  have h7_pos : (0 : K) < ofNat K 7 := ofNat_pos (by omega)
  have h9_pos : (0 : K) < ofNat K 9 := ofNat_pos (by omega)
  have h12_pos : (0 : K) < ofNat K 12 := ofNat_pos (by omega)
  have h36_pos : (0 : K) < ofNat K 36 := ofNat_pos (by omega)
  have hdiv9_lt : ∀ a b : K, a < b → a / ofNat K 9 < b / ofNat K 9 := by
    intro a b hab
    rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hab (inv_pos h9_pos)
  have hs2_lt_2 : s2 < ofNat K 2 := by
    exact Classical.byContradiction fun hle => by
      have hge := le_of_not_lt' hle
      have hsq : ofNat K 4 ≤ s2 * s2 := by
        have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
        rw [h4eq]
        exact le_trans (mul_le_mul_of_nonneg_left hge (le_of_lt h2_pos))
          (mul_le_mul_of_nonneg_right hge (le_of_lt hs2_pos))
      rw [hs2] at hsq
      exact not_lt_of_le' hsq (ofNat_lt_ofNat (by omega))
  have ht_pos : 0 < t := by
    dsimp only [t]
    have h1 : ofNat K 2 < ofNat K 3 * s2 := by
      exact Classical.byContradiction fun hle => by
        have hge := le_of_not_lt' hle
        have hsq : (ofNat K 3 * s2) * (ofNat K 3 * s2) ≤ ofNat K 2 * ofNat K 2 := by
          have hnonneg : 0 ≤ ofNat K 3 * s2 := mul_nonneg (le_of_lt h3_pos) (le_of_lt hs2_pos)
          exact le_trans (mul_le_mul_of_nonneg_right hge hnonneg) (mul_le_mul_of_nonneg_left hge (le_of_lt h2_pos))
        have h18 : (ofNat K 3 * s2) * (ofNat K 3 * s2) = ofNat K 18 := by
          have h9eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
          have h18eq : ofNat K 18 = ofNat K 9 * ofNat K 2 := by rw [← ofNat_mul]
          calc (ofNat K 3 * s2) * (ofNat K 3 * s2) = (ofNat K 3 * ofNat K 3) * (s2 * s2) := by grind
            _ = ofNat K 9 * ofNat K 2 := by rw [hs2, h9eq]
            _ = ofNat K 18 := h18eq.symm
        have h4eq : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
        rw [h18, h4eq] at hsq
        exact not_lt_of_le' hsq (ofNat_lt_ofNat (by omega))
    have hdiv : 1 < ofNat K 3 * s2 / ofNat K 2 := by
      rw [lt_div_iff h2_pos, one_mul']; exact h1
    have hsub := add_lt_add_right (-1) hdiv
    rwa [OrderedField.add_neg_cancel, ← OrderedField.sub_eq_add_neg] at hsub
  have ht_lt_2 : t < ofNat K 2 := by
    dsimp only [t]
    have h3s2 : ofNat K 3 * s2 < ofNat K 3 * ofNat K 2 := mul_lt_mul_of_pos_left hs2_lt_2 h3_pos
    have hdiv : ofNat K 3 * s2 / ofNat K 2 < ofNat K 3 := by
      rw [div_lt_iff h2_pos]; exact h3s2
    have hsub := add_lt_add_right (-1) hdiv
    have hL : ofNat K 3 * s2 / ofNat K 2 + -1 = ofNat K 3 * s2 / ofNat K 2 - 1 :=
      (OrderedField.sub_eq_add_neg _ _).symm
    have hR : ofNat K 3 + -1 = ofNat K 2 := by rw [h3]; grind
    rw [hL, hR] at hsub; exact hsub
  have hdenom_pos : 0 < t * t + ofNat K 4 := by
    have h := add_lt_add_of_le_of_lt' (sq_nonneg t) h4_pos
    rwa [zero_add'] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdiv9_lt _ _ (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega))
  · exact hdiv9_lt _ _ (ofNat_lt_ofNat (by omega))
  · exact hdiv9_lt _ _ (ofNat_lt_ofNat (by omega))
  · dsimp only [f4sq, f5sq]
    rw [lt_div_iff (mul_pos h9_pos hdenom_pos)]
    have hL : (ofNat K 4 / ofNat K 9) * (ofNat K 9 * (t * t + ofNat K 4)) =
        ofNat K 4 * (t * t + ofNat K 4) := by
      rw [OrderedField.div_eq_mul_inv]
      calc ofNat K 4 * OrderedField.inv (ofNat K 9) * (ofNat K 9 * (t * t + ofNat K 4))
          = ofNat K 4 * (OrderedField.inv (ofNat K 9) * ofNat K 9) * (t * t + ofNat K 4) := by grind
        _ = ofNat K 4 * 1 * (t * t + ofNat K 4) := by rw [inv_mul_cancel (ne_of_gt h9_pos)]
        _ = ofNat K 4 * (t * t + ofNat K 4) := by rw [mul_one]
    rw [hL]
    have h8_pos : 0 < ofNat K 8 - ofNat K 3 * t := by
      have h3t : ofNat K 3 * t < ofNat K 6 := by
        have h6eq : ofNat K 6 = ofNat K 3 * ofNat K 2 := by rw [← ofNat_mul]
        rw [h6eq]; exact mul_lt_mul_of_pos_left ht_lt_2 h3_pos
      have hlt8 : ofNat K 3 * t < ofNat K 8 := lt_trans h3t (ofNat_lt_ofNat (by omega))
      exact sub_pos.mpr hlt8
    have hprod : 0 < t * (ofNat K 8 - ofNat K 3 * t) := mul_pos ht_pos h8_pos
    have hid : t * (ofNat K 8 - ofNat K 3 * t) =
        (t + ofNat K 4) * (t + ofNat K 4) - ofNat K 4 * (t * t + ofNat K 4) := by
      have h8eq : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
      rw [h8eq, h4, h3, h2]; grind
    rw [hid] at hprod
    exact sub_pos.mp hprod
  · have hf5 : f5sq < ofNat K 5 / ofNat K 9 := rankfive_strictly_below_sqrt5_third s2 hs2
    have h56 : ofNat K 5 / ofNat K 9 < ofNat K 6 / ofNat K 9 :=
      hdiv9_lt _ _ (ofNat_lt_ofNat (by omega))
    exact lt_trans hf5 h56
  · dsimp only [f6sq, f7sq]
    rw [lt_div_iff h36_pos]
    have hL : ofNat K 6 / ofNat K 9 * ofNat K 36 = ofNat K 24 := by
      rw [h36, OrderedField.div_eq_mul_inv]
      have h24 : ofNat K 24 = ofNat K 6 * ofNat K 4 := by rw [← ofNat_mul]
      calc ofNat K 6 * OrderedField.inv (ofNat K 9) * (ofNat K 9 * ofNat K 4)
          = ofNat K 6 * (OrderedField.inv (ofNat K 9) * ofNat K 9) * ofNat K 4 := by grind
        _ = ofNat K 6 * 1 * ofNat K 4 := by rw [inv_mul_cancel (ne_of_gt h9_pos)]
        _ = ofNat K 6 * ofNat K 4 := by rw [mul_one]
        _ = ofNat K 24 := h24.symm
    rw [hL]
    have hs5_gt_2 : ofNat K 2 < s5 := by
      exact Classical.byContradiction fun hle => by
        have hge := le_of_not_lt' hle
        have hsq : s5 * s5 ≤ ofNat K 2 * ofNat K 2 :=
          le_trans (mul_le_mul_of_nonneg_right hge (le_of_lt hs5_pos))
            (mul_le_mul_of_nonneg_left hge (le_of_lt h2_pos))
        have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
        rw [hs5, ← h4eq] at hsq
        exact not_lt_of_le' hsq (ofNat_lt_ofNat (by omega))
    have hexp : (ofNat K 3 + s5) * (ofNat K 3 + s5) = ofNat K 14 + ofNat K 6 * s5 := by
      have h14 : ofNat K 14 = ofNat K 9 + ofNat K 5 := by rw [← ofNat_add]
      have h9eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
      have h6eq : ofNat K 6 = ofNat K 2 * ofNat K 3 := by rw [← ofNat_mul]
      calc (ofNat K 3 + s5) * (ofNat K 3 + s5)
          = ofNat K 3 * ofNat K 3 + ofNat K 2 * ofNat K 3 * s5 + s5 * s5 := by rw [h2]; grind
        _ = ofNat K 9 + ofNat K 6 * s5 + ofNat K 5 := by rw [← h9eq, ← h6eq, hs5]
        _ = ofNat K 14 + ofNat K 6 * s5 := by rw [h14]; grind
    rw [hexp]
    have h6s5 : ofNat K 12 < ofNat K 6 * s5 := by
      have h12 : ofNat K 12 = ofNat K 6 * ofNat K 2 := by rw [← ofNat_mul]
      rw [h12]; exact mul_lt_mul_of_pos_left hs5_gt_2 h6_pos
    have hsum := add_lt_add_left (ofNat K 14) h6s5
    have h26 : ofNat K 14 + ofNat K 12 = ofNat K 26 := by rw [← ofNat_add]
    rw [h26] at hsum
    exact lt_trans (ofNat_lt_ofNat (by omega)) hsum
  · have hs5_lt_7_3 : s5 < ofNat K 7 / ofNat K 3 := by
      rw [lt_div_iff h3_pos, mul_comm]
      exact Classical.byContradiction fun hle => by
        have hge := le_of_not_lt' hle
        have hsq : ofNat K 49 ≤ (ofNat K 3 * s5) * (ofNat K 3 * s5) := by
          have h49 : ofNat K 49 = ofNat K 7 * ofNat K 7 := by rw [← ofNat_mul]
          rw [h49]
          exact le_trans (mul_le_mul_of_nonneg_left hge (le_of_lt h7_pos))
            (mul_le_mul_of_nonneg_right hge (le_of_lt (lt_of_lt_of_le h7_pos hge)))
        have h45 : (ofNat K 3 * s5) * (ofNat K 3 * s5) = ofNat K 45 := by
          have h9eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
          have h45eq : ofNat K 45 = ofNat K 9 * ofNat K 5 := by rw [← ofNat_mul]
          calc (ofNat K 3 * s5) * (ofNat K 3 * s5) = (ofNat K 3 * ofNat K 3) * (s5 * s5) := by grind
            _ = ofNat K 9 * ofNat K 5 := by rw [h9eq, hs5]
            _ = ofNat K 45 := h45eq.symm
        rw [h45] at hsq
        exact not_lt_of_le' hsq (ofNat_lt_ofNat (by omega))
    have hs2_gt_7_5 : ofNat K 7 / ofNat K 5 < s2 := by
      rw [div_lt_iff h5_pos, mul_comm]
      exact Classical.byContradiction fun hle => by
        have hge := le_of_not_lt' hle
        have hsq : (ofNat K 5 * s2) * (ofNat K 5 * s2) ≤ ofNat K 49 := by
          have h49 : ofNat K 49 = ofNat K 7 * ofNat K 7 := by rw [← ofNat_mul]
          rw [h49]
          exact le_trans (mul_le_mul_of_nonneg_right hge (mul_nonneg (le_of_lt h5_pos) (le_of_lt hs2_pos)))
            (mul_le_mul_of_nonneg_left hge (le_of_lt h7_pos))
        have h50 : (ofNat K 5 * s2) * (ofNat K 5 * s2) = ofNat K 50 := by
          have h25 : ofNat K 25 = ofNat K 5 * ofNat K 5 := by rw [← ofNat_mul]
          have h50eq : ofNat K 50 = ofNat K 25 * ofNat K 2 := by rw [← ofNat_mul]
          calc (ofNat K 5 * s2) * (ofNat K 5 * s2) = (ofNat K 5 * ofNat K 5) * (s2 * s2) := by grind
            _ = ofNat K 25 * ofNat K 2 := by rw [h25, hs2]
            _ = ofNat K 50 := h50eq.symm
        rw [h50] at hsq
        exact not_lt_of_le' hsq (ofNat_lt_ofNat (by omega))
    have hdenom8_pos : 0 < ofNat K 5 - ofNat K 2 * s2 := by
      have h2s2 : ofNat K 2 * s2 < ofNat K 4 := by
        have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
        rw [h4eq]; exact mul_lt_mul_of_pos_left hs2_lt_2 h2_pos
      exact sub_pos.mpr (lt_trans h2s2 (ofNat_lt_ofNat (by omega)))
    have hprod_lt_12 : (ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2) < ofNat K 12 := by
      have hA : ofNat K 3 + s5 < ofNat K 16 / ofNat K 3 := by
        have h16 : ofNat K 16 = ofNat K 9 + ofNat K 7 := by rw [← ofNat_add]
        have h9eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
        rw [lt_div_iff h3_pos]
        have hL : (ofNat K 3 + s5) * ofNat K 3 = ofNat K 9 + ofNat K 3 * s5 := by rw [h9eq]; grind
        rw [hL, h16]
        have h3s5 : ofNat K 3 * s5 < ofNat K 7 := by rw [mul_comm, ← lt_div_iff h3_pos]; exact hs5_lt_7_3
        exact add_lt_add_left (ofNat K 9) h3s5
      have hB : ofNat K 5 - ofNat K 2 * s2 < ofNat K 11 / ofNat K 5 := by
        have h11 : ofNat K 11 = ofNat K 25 - ofNat K 14 := by
          have h25 : ofNat K 25 = ofNat K 14 + ofNat K 11 := by rw [← ofNat_add]
          rw [h25]; grind
        rw [lt_div_iff h5_pos]
        have h25 : ofNat K 25 = ofNat K 5 * ofNat K 5 := by rw [← ofNat_mul]
        have h14 : ofNat K 14 = ofNat K 2 * ofNat K 7 := by rw [← ofNat_mul]
        have h5s2 : ofNat K 7 < ofNat K 5 * s2 := by rw [mul_comm (ofNat K 5) s2, ← div_lt_iff h5_pos]; exact hs2_gt_7_5
        have h14lt : ofNat K 14 < ofNat K 2 * (ofNat K 5 * s2) := by
          rw [h14]; exact mul_lt_mul_of_pos_left h5s2 h2_pos
        have hL : (ofNat K 5 - ofNat K 2 * s2) * ofNat K 5 =
            ofNat K 25 - ofNat K 2 * (ofNat K 5 * s2) := by rw [h25]; grind
        rw [hL, h11, sub_eq_add_neg, sub_eq_add_neg]
        exact add_lt_add_left (ofNat K 25) (neg_lt_neg' h14lt)
      have hA_pos : 0 < ofNat K 3 + s5 := add_pos' h3_pos hs5_pos
      have hAB := mul_lt_mul_of_pos_left hB hA_pos
      have h11_pos : 0 < ofNat K 11 / ofNat K 5 := div_pos (ofNat_pos (by omega)) h5_pos
      have hBA := mul_lt_mul_of_pos_right hA h11_pos
      have hmul : (ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2) <
          (ofNat K 16 / ofNat K 3) * (ofNat K 11 / ofNat K 5) := lt_trans hAB hBA
      have h176_lt_180 : (ofNat K 16 / ofNat K 3) * (ofNat K 11 / ofNat K 5) < ofNat K 12 := by
        have h15_pos : (0 : K) < ofNat K 3 * ofNat K 5 := mul_pos h3_pos h5_pos
        rw [div_mul_div _ _ _ _ (ne_of_gt h3_pos) (ne_of_gt h5_pos), div_lt_iff h15_pos]
        have h176 : ofNat K 16 * ofNat K 11 = ofNat K 176 := by rw [← ofNat_mul]
        have h180 : ofNat K 12 * (ofNat K 3 * ofNat K 5) = ofNat K 180 := by
          rw [← ofNat_mul, ← ofNat_mul]
        rw [h176, h180]
        exact ofNat_lt_ofNat (by omega)
      exact lt_trans hmul h176_lt_180
    have hprod_pos : 0 < (ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2) :=
      mul_pos (add_pos' h3_pos hs5_pos) hdenom8_pos
    have hsq_lt : ((ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2)) *
        ((ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2)) < ofNat K 12 * ofNat K 12 :=
      lt_trans (mul_lt_mul_of_pos_left hprod_lt_12 hprod_pos)
        (mul_lt_mul_of_pos_right hprod_lt_12 h12_pos)
    have h144 : ofNat K 12 * ofNat K 12 = ofNat K 36 * ofNat K 4 := by
      have h144a : (12 * 12 : Nat) = 36 * 4 := rfl
      rw [← ofNat_mul, h144a, ofNat_mul]
    rw [h144] at hsq_lt
    dsimp only [f7sq, f8sq]
    rw [div_lt_iff h36_pos]
    have hR : (ofNat K 4 / ((ofNat K 5 - ofNat K 2 * s2) * (ofNat K 5 - ofNat K 2 * s2))) * ofNat K 36 =
        (ofNat K 36 * ofNat K 4) / ((ofNat K 5 - ofNat K 2 * s2) * (ofNat K 5 - ofNat K 2 * s2)) := by
      rw [OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv]; grind
    rw [hR, lt_div_iff (mul_pos hdenom8_pos hdenom8_pos)]
    calc (ofNat K 3 + s5) * (ofNat K 3 + s5) * ((ofNat K 5 - ofNat K 2 * s2) * (ofNat K 5 - ofNat K 2 * s2))
        = ((ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2)) *
            ((ofNat K 3 + s5) * (ofNat K 5 - ofNat K 2 * s2)) := by grind
      _ < ofNat K 36 * ofNat K 4 := hsq_lt

end RankSevenAndStaircase

end OrderedFieldResults

end IsotropicZeroErrorSchmidt
