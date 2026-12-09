import Sniep5SharpBound.RatBasic

namespace Sniep5SharpBound

namespace ExtremalFamily

open OrderedField

variable {K : Type} [OrderedField K]

/-!
# Extremal Family `A*(S)` and Quadratic Boundary `Q(t, S)` (Section 2, Prop. 2.1 & Thm. 1.1)

This module formalizes:
1. The exact quadratic boundary polynomial `Q(t, S) = 4(1 - S)t² + 2(1 - 2S)t - (1 - S)`
   and its homogenized form `Q_hom(λ₁, λ₃, S)` (eqs. (2)–(3)).
2. Proposition 2.1(1): uniqueness, strict monotonicity, exact bracket `max(S, (√5-1)/4) ≤ t*(S) < 1/2`,
   positivity of `a² = (1 - S(1 + 2t*))/4` and `b² = t*(t* + 1/2)`, discriminant positivity
   `8S² - 12S + 5 > 0`, and strict improvement over the Jin–Ke–Sui (2026) linear bound `(4 + S)/9`
   across the entire interval `S ∈ [0, 1/2)`.
3. Proposition 2.1(2): explicit `5 × 5` matrix `A*(S)`, its symmetry, entrywise nonnegativity,
   trace `S`, exact `5 × 5` determinant / characteristic polynomial identity
   `det(x I₅ - A*(S)) - (x - 1)(x - t)²(x - (S - 1/2 - t))(x + 1/2 + t) = -(1/8)(x - t)(2x + 2t + 1) Q(t, S)`,
   and exact eigenvalue ordering `-1 < -1/2 - t* ≤ S - 1/2 - t* < t* = t* < 1`.
-/

/-! ## Section 1: Quadratic Boundary Polynomial `Q(t, S)` -/

/-- Normalized quadratic boundary polynomial `Q(t, S) = 4(1-S)t² + 2(1-2S)t - (1-S)`. -/
def Qpoly (t S : K) : K :=
  ofNat K 4 * (1 - S) * (t * t) + ofNat K 2 * (1 - ofNat K 2 * S) * t - (1 - S)

/-- Homogenized quadratic boundary polynomial (eq. (2)):
    `4(λ₁ - S)λ₃² + 2λ₁(λ₁ - 2S)λ₃ - λ₁²(λ₁ - S)`. -/
def QpolyHom (l1 l3 S : K) : K :=
  ofNat K 4 * (l1 - S) * (l3 * l3) +
  ofNat K 2 * l1 * (l1 - ofNat K 2 * S) * l3 -
  (l1 * l1) * (l1 - S)

/-- Exact scaling identity connecting eq. (2) and normalized `Qpoly`:
    for `λ₁ ≠ 0`, `QpolyHom λ₁ λ₃ S = λ₁³ · Qpoly (λ₃ / λ₁) (S / λ₁)`. -/
theorem QpolyHom_eq_scale {l1 l3 S : K} (hl1 : l1 ≠ 0) :
    QpolyHom l1 l3 S = (l1 * l1 * l1) * Qpoly (l3 / l1) (S / l1) := by
  unfold QpolyHom Qpoly
  have h1S : l1 * (1 - S / l1) = l1 - S := by
    rw [mul_sub, mul_one, mul_div_assoc, OrderedField.mul_comm l1 S, mul_div_cancel hl1]
  have h12S : l1 * (1 - ofNat K 2 * (S / l1)) = l1 - ofNat K 2 * S := by
    rw [mul_sub, mul_one]
    congr 1
    calc l1 * (ofNat K 2 * (S / l1))
        = ofNat K 2 * ((S / l1) * l1) := by ac_rfl
      _ = ofNat K 2 * S := by rw [div_mul_cancel hl1]
  have hterm1 : (l1 * l1 * l1) * (ofNat K 4 * (1 - S / l1) * ((l3 / l1) * (l3 / l1))) =
      ofNat K 4 * (l1 - S) * (l3 * l3) := by
    calc (l1 * l1 * l1) * (ofNat K 4 * (1 - S / l1) * ((l3 / l1) * (l3 / l1)))
        = ofNat K 4 * (l1 * (1 - S / l1)) * (((l3 / l1) * l1) * ((l3 / l1) * l1)) := by ac_rfl
      _ = ofNat K 4 * (l1 - S) * (l3 * l3) := by rw [h1S, div_mul_cancel hl1]
  have hterm2 : (l1 * l1 * l1) * (ofNat K 2 * (1 - ofNat K 2 * (S / l1)) * (l3 / l1)) =
      ofNat K 2 * l1 * (l1 - ofNat K 2 * S) * l3 := by
    calc (l1 * l1 * l1) * (ofNat K 2 * (1 - ofNat K 2 * (S / l1)) * (l3 / l1))
        = ofNat K 2 * l1 * (l1 * (1 - ofNat K 2 * (S / l1))) * ((l3 / l1) * l1) := by ac_rfl
      _ = ofNat K 2 * l1 * (l1 - ofNat K 2 * S) * l3 := by rw [h12S, div_mul_cancel hl1]
  have hterm3 : (l1 * l1 * l1) * (1 - S / l1) = (l1 * l1) * (l1 - S) := by
    calc (l1 * l1 * l1) * (1 - S / l1)
        = (l1 * l1) * (l1 * (1 - S / l1)) := by ac_rfl
      _ = (l1 * l1) * (l1 - S) := by rw [h1S]
  rw [← hterm1, ← hterm2, ← hterm3, ← OrderedField.left_distrib, ← mul_sub]

/-- Exact evaluation `Q(S, S) = -(1 + S)(1 - 2S)²` (Prop. 2.1). -/
theorem Qpoly_at_S (S : K) :
    Qpoly S S = -(1 + S) * ((1 - ofNat K 2 * S) * (1 - ofNat K 2 * S)) := by
  unfold Qpoly
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
    one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
  have hc1 : ofNat K 2 * S * (ofNat K 2 * S) = ofNat K 4 * (S * S) := by
    calc ofNat K 2 * S * (ofNat K 2 * S) = (ofNat K 2 * ofNat K 2) * (S * S) := by ac_rfl
      _ = ofNat K 4 * (S * S) := by rw [h22]
  rw [hc1]
  have hL : ofNat K 4 * (S * S) + -(ofNat K 4 * S * (S * S)) +
      (ofNat K 2 * S + -(ofNat K 2 * (ofNat K 2 * S) * S)) + (-1 + S) =
      -1 + ofNat K 3 * S + -(ofNat K 4 * S * (S * S)) := by
    have h22s : ofNat K 2 * (ofNat K 2 * S) * S = ofNat K 4 * (S * S) := by
      calc ofNat K 2 * (ofNat K 2 * S) * S = (ofNat K 2 * ofNat K 2) * (S * S) := by ac_rfl
        _ = ofNat K 4 * (S * S) := by rw [h22]
    have h3 : ofNat K 2 * S + S = ofNat K 3 * S := by
      have : ofNat K 3 = ofNat K 2 + 1 := rfl
      rw [this, right_distrib, one_mul']
    rw [h22s]
    calc ofNat K 4 * (S * S) + -(ofNat K 4 * S * (S * S)) +
          (ofNat K 2 * S + -(ofNat K 4 * (S * S))) + (-1 + S)
        = (-1 + (ofNat K 2 * S + S) + -(ofNat K 4 * S * (S * S))) +
          (ofNat K 4 * (S * S) + -(ofNat K 4 * (S * S))) := by ac_rfl
      _ = -1 + ofNat K 3 * S + -(ofNat K 4 * S * (S * S)) := by rw [add_neg_cancel', add_zero, h3]
  have hR : -1 + -S + (ofNat K 2 * S + S * (ofNat K 2 * S)) +
      (ofNat K 2 * S + S * (ofNat K 2 * S) + (-(ofNat K 4 * (S * S)) + -(S * (ofNat K 4 * (S * S))))) =
      -1 + ofNat K 3 * S + -(ofNat K 4 * S * (S * S)) := by
    have h22s : ofNat K 2 * S + ofNat K 2 * S = ofNat K 4 * S := by
      rw [← right_distrib, ← h4]
    have h2s2 : S * (ofNat K 2 * S) + S * (ofNat K 2 * S) = ofNat K 4 * (S * S) := by
      calc S * (ofNat K 2 * S) + S * (ofNat K 2 * S)
          = (ofNat K 2 + ofNat K 2) * (S * S) := by
              rw [right_distrib]; congr 1 <;> ac_rfl
        _ = ofNat K 4 * (S * S) := by rw [← h4]
    have h4m1 : ofNat K 4 * S + -S = ofNat K 3 * S := by
      have : ofNat K 4 = ofNat K 3 + 1 := rfl
      rw [this, right_distrib, one_mul', OrderedField.add_assoc, add_neg_cancel', add_zero]
    have h4s3 : S * (ofNat K 4 * (S * S)) = ofNat K 4 * S * (S * S) := by ac_rfl
    rw [h4s3]
    calc -1 + -S + (ofNat K 2 * S + S * (ofNat K 2 * S)) +
          (ofNat K 2 * S + S * (ofNat K 2 * S) + (-(ofNat K 4 * (S * S)) + -(ofNat K 4 * S * (S * S))))
        = (-1 + ((ofNat K 2 * S + ofNat K 2 * S) + -S) + -(ofNat K 4 * S * (S * S))) +
          ((S * (ofNat K 2 * S) + S * (ofNat K 2 * S)) + -(ofNat K 4 * (S * S))) := by ac_rfl
      _ = -1 + ofNat K 3 * S + -(ofNat K 4 * S * (S * S)) := by
          rw [h22s, h4m1, h2s2, add_neg_cancel', add_zero]
  rw [hL, hR]

/-- For `0 ≤ S < 1/2`, `Q(S, S) < 0`. -/
theorem Qpoly_at_S_neg {S : K} (hS0 : 0 ≤ S) (hS2 : ofNat K 2 * S < 1) :
    Qpoly S S < 0 := by
  rw [Qpoly_at_S]
  have h1S : 0 < 1 + S := add_pos_of_pos_of_nonneg zero_lt_one hS0
  have h12S : 0 < 1 - ofNat K 2 * S := sub_pos.mpr hS2
  have hpos : 0 < (1 + S) * ((1 - ofNat K 2 * S) * (1 - ofNat K 2 * S)) :=
    mul_pos h1S (mul_pos h12S h12S)
  rw [neg_mul]
  exact neg_lt_zero hpos

/-- Exact evaluation `Q(1/2, S) = 1 - 2S` (Prop. 2.1). -/
theorem Qpoly_at_half (S : K) :
    Qpoly (1 / ofNat K 2) S = 1 - ofNat K 2 * S := by
  unfold Qpoly
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h4_eq : (ofNat K 4 : K) = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  have h1 : ofNat K 4 * (1 - S) * ((1 / ofNat K 2) * (1 / ofNat K 2)) = 1 - S := by
    rw [h4_eq]
    calc ofNat K 2 * ofNat K 2 * (1 - S) * ((1 / ofNat K 2) * (1 / ofNat K 2))
        = (1 - S) * (((1 / ofNat K 2) * ofNat K 2) * ((1 / ofNat K 2) * ofNat K 2)) := by ac_rfl
      _ = 1 - S := by rw [div_mul_cancel h2_ne, one_mul', mul_one]
  have h2 : ofNat K 2 * (1 - ofNat K 2 * S) * (1 / ofNat K 2) = 1 - ofNat K 2 * S := by
    calc ofNat K 2 * (1 - ofNat K 2 * S) * (1 / ofNat K 2)
        = (1 - ofNat K 2 * S) * ((1 / ofNat K 2) * ofNat K 2) := by ac_rfl
      _ = 1 - ofNat K 2 * S := by rw [div_mul_cancel h2_ne, mul_one]
  rw [h1, h2]
  simp only [OrderedField.sub_eq_add_neg]
  calc 1 + -S + (1 + -(ofNat K 2 * S)) + -(1 + -S)
      = (1 + -(ofNat K 2 * S)) + ((1 + -S) + -(1 + -S)) := by ac_rfl
    _ = 1 + -(ofNat K 2 * S) := by rw [add_neg_cancel', add_zero]

/-- Exact evaluation `Q((1 - S)/(2S), S) = (1 - S)(1 + S)(1 - 2S) / S²` for `S ≠ 0` (Prop. 2.1). -/
theorem Qpoly_at_upper {S : K} (hS : S ≠ 0) :
    Qpoly ((1 - S) / (ofNat K 2 * S)) S =
      (1 - S) * (1 + S) * (1 - ofNat K 2 * S) / (S * S) := by
  unfold Qpoly
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h2S_ne : ofNat K 2 * S ≠ 0 := mul_ne_zero h2_ne hS
  have hSS_ne : S * S ≠ 0 := mul_ne_zero hS hS
  have h4_eq : (ofNat K 4 : K) = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  rw [eq_div_iff hSS_ne]
  have ht1 : ofNat K 4 * (1 - S) * (((1 - S) / (ofNat K 2 * S)) * ((1 - S) / (ofNat K 2 * S))) * (S * S) =
      (1 - S) * ((1 - S) * (1 - S)) := by
    rw [h4_eq]
    calc ofNat K 2 * ofNat K 2 * (1 - S) *
          (((1 - S) / (ofNat K 2 * S)) * ((1 - S) / (ofNat K 2 * S))) * (S * S)
        = (1 - S) * ((((1 - S) / (ofNat K 2 * S)) * (ofNat K 2 * S)) *
                     (((1 - S) / (ofNat K 2 * S)) * (ofNat K 2 * S))) := by ac_rfl
      _ = (1 - S) * ((1 - S) * (1 - S)) := by rw [div_mul_cancel h2S_ne]
  have ht2 : ofNat K 2 * (1 - ofNat K 2 * S) * ((1 - S) / (ofNat K 2 * S)) * (S * S) =
      (1 - S) * ((1 - ofNat K 2 * S) * S) := by
    calc ofNat K 2 * (1 - ofNat K 2 * S) * ((1 - S) / (ofNat K 2 * S)) * (S * S)
        = (((1 - S) / (ofNat K 2 * S)) * (ofNat K 2 * S)) * ((1 - ofNat K 2 * S) * S) := by ac_rfl
      _ = (1 - S) * ((1 - ofNat K 2 * S) * S) := by rw [div_mul_cancel h2S_ne]
  rw [sub_mul, right_distrib, ht1, ht2]
  have hfac : (1 - S) * ((1 - S) * (1 - S)) + (1 - S) * ((1 - ofNat K 2 * S) * S) - (1 - S) * (S * S) =
      (1 - S) * ((1 - S) * (1 - S) + (1 - ofNat K 2 * S) * S - S * S) := by
    rw [← OrderedField.left_distrib, ← mul_sub]
  rw [hfac, OrderedField.mul_assoc]
  congr 1
  have h2 : ofNat K 2 * S = S + S := by
    have : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [this, right_distrib, one_mul']
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
    one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
  rw [h2]
  simp only [OrderedField.left_distrib, right_distrib, neg_add]
  calc 1 + -S + (-S + S * S) + (S + (-(S * S) + -(S * S))) + -(S * S)
      = (1 + -S + (-(S * S) + -(S * S))) + (S + -S) + (S * S + -(S * S)) := by ac_rfl
    _ = 1 + -S + (-(S * S) + -(S * S)) := by rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    _ = 1 + S + (-S + -S + (-(S * S) + -(S * S))) := by
        calc 1 + -S + (-(S * S) + -(S * S))
            = (1 + -S + (-(S * S) + -(S * S))) + (S + -S) := by rw [add_neg_cancel', add_zero]
          _ = 1 + S + (-S + -S + (-(S * S) + -(S * S))) := by ac_rfl

/-- Strict monotonicity of `Q(·, S)` on `[0, ∞)` whenever `2S < 1`. -/
theorem Qpoly_strictMono_nonneg {S t1 t2 : K} (hS2 : ofNat K 2 * S < 1)
    (ht1 : 0 ≤ t1) (hlt : t1 < t2) : Qpoly t1 S < Qpoly t2 S := by
  have h12S : 0 < 1 - ofNat K 2 * S := sub_pos.mpr hS2
  have h1S : 0 < 1 - S := by
    rcases le_total (0 : K) S with hS0 | hS0
    · have hS_le_2S : S ≤ ofNat K 2 * S := by
        have : ofNat K 2 * S = S + S := by
          have : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [this, right_distrib, one_mul']
        rw [this]
        have := OrderedField.add_le_add_left S hS0
        rwa [add_zero] at this
      exact sub_pos.mpr (lt_of_le_of_lt hS_le_2S hS2)
    · exact sub_pos.mpr (lt_of_le_of_lt hS0 zero_lt_one)
  have hdiff : Qpoly t2 S - Qpoly t1 S =
      (t2 - t1) * (ofNat K 4 * (1 - S) * (t2 + t1) + ofNat K 2 * (1 - ofNat K 2 * S)) := by
    unfold Qpoly
    let A : K := ofNat K 4 * (1 - S)
    let B : K := ofNat K 2 * (1 - ofNat K 2 * S)
    let C : K := 1 - S
    show (A * (t2 * t2) + B * t2 - C) - (A * (t1 * t1) + B * t1 - C) =
      (t2 - t1) * (A * (t2 + t1) + B)
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      neg_mul, neg_add, neg_neg]
    calc A * (t2 * t2) + B * t2 + -C + (-(A * (t1 * t1)) + -(B * t1) + C)
        = (A * (t2 * t2) + -(A * (t1 * t1)) + B * t2 + -(B * t1)) + (C + -C) := by ac_rfl
      _ = A * (t2 * t2) + -(A * (t1 * t1)) + B * t2 + -(B * t1) := by rw [add_neg_cancel', add_zero]
      _ = (A * (t2 * t2) + -(A * (t1 * t1)) + B * t2 + -(B * t1)) +
          (t2 * (A * t1) + -(t2 * (A * t1))) := by rw [add_neg_cancel', add_zero]
      _ = t2 * (A * t2) + -(t1 * (A * t2)) + (t2 * (A * t1) + -(t1 * (A * t1))) +
          (t2 * B + -(t1 * B)) := by ac_rfl
  apply sub_pos.mp
  rw [hdiff]
  have ht2_pos : 0 < t2 := lt_of_le_of_lt ht1 hlt
  have hsum_pos : 0 < t2 + t1 := add_pos_of_pos_of_nonneg ht2_pos ht1
  have hfac1 : 0 < ofNat K 4 * (1 - S) * (t2 + t1) :=
    mul_pos (mul_pos (ofNat_pos (by omega)) h1S) hsum_pos
  have hfac2 : 0 < ofNat K 2 * (1 - ofNat K 2 * S) :=
    mul_pos (ofNat_pos (by omega)) h12S
  exact mul_pos (sub_pos.mpr hlt) (add_pos hfac1 hfac2)

/-- Uniqueness of the nonnegative root `t*(S)` of `Q(t, S) = 0`. -/
theorem Qpoly_root_unique {S t1 t2 : K} (hS2 : ofNat K 2 * S < 1)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hq1 : Qpoly t1 S = 0) (hq2 : Qpoly t2 S = 0) :
    t1 = t2 := by
  rcases le_total t1 t2 with hle | hle
  · by_cases heq : t1 = t2
    · exact heq
    · have hlt : t1 < t2 := (lt_iff_le_not_le _ _).mpr ⟨hle, fun hge => heq (le_antisymm hle hge)⟩
      have hq := Qpoly_strictMono_nonneg hS2 ht1 hlt
      rw [hq1, hq2] at hq
      exact absurd hq (lt_irrefl 0)
  · by_cases heq : t2 = t1
    · exact heq.symm
    · have hlt : t2 < t1 := (lt_iff_le_not_le _ _).mpr ⟨hle, fun hge => heq (le_antisymm hle hge)⟩
      have hq := Qpoly_strictMono_nonneg hS2 ht2 hlt
      rw [hq1, hq2] at hq
      exact absurd hq (lt_irrefl 0)

/-- Equivalence between `Q(t, S) ≤ 0` and `t ≤ t*(S)` for `t, t* ≥ 0` (eqs. (2)–(3)). -/
theorem Qpoly_le_zero_iff_le_root {S t t_star : K} (hS2 : ofNat K 2 * S < 1)
    (ht : 0 ≤ t) (hts : 0 ≤ t_star) (hroot : Qpoly t_star S = 0) :
    Qpoly t S ≤ 0 ↔ t ≤ t_star := by
  constructor
  · intro hq
    rcases le_total t t_star with hle | hge
    · exact hle
    · by_cases heq : t = t_star
      · rw [heq]; exact le_refl _
      · have hlt : t_star < t := (lt_iff_le_not_le _ _).mpr ⟨hge, fun h => heq (le_antisymm h hge)⟩
        have hpos := Qpoly_strictMono_nonneg hS2 hts hlt
        rw [hroot] at hpos
        exact absurd (lt_of_lt_of_le hpos hq) (lt_irrefl 0)
  · intro hle
    by_cases heq : t = t_star
    · rw [heq, hroot]; exact le_refl 0
    · have hlt : t < t_star := (lt_iff_le_not_le _ _).mpr ⟨hle, fun h => heq (le_antisymm hle h)⟩
      have hltq := Qpoly_strictMono_nonneg hS2 ht hlt
      rw [hroot] at hltq
      exact le_of_lt hltq

/-- Algebraic identity isolating the trace-zero golden-ratio quadratic `4t² + 2t - 1`:
    `Q(t, S) = (1 - S)(4t² + 2t - 1) - 2 S t`. -/
theorem Qpoly_eq_golden_shift (t S : K) :
    Qpoly t S = (1 - S) * (ofNat K 4 * (t * t) + ofNat K 2 * t - 1) - ofNat K 2 * S * t := by
  unfold Qpoly
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
    one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
  have h2 : ofNat K 2 * (ofNat K 2 * S) * t = ofNat K 2 * S * t + ofNat K 2 * S * t := by
    have h4 : (ofNat K 2 : K) * ofNat K 2 = ofNat K 2 + ofNat K 2 := by
      rw [← ofNat_mul, ← ofNat_add]
    calc ofNat K 2 * (ofNat K 2 * S) * t = (ofNat K 2 * ofNat K 2) * (S * t) := by ac_rfl
      _ = (ofNat K 2 + ofNat K 2) * (S * t) := by rw [h4]
      _ = ofNat K 2 * S * t + ofNat K 2 * S * t := by rw [right_distrib]; congr 1 <;> ac_rfl
  rw [h2, neg_add]
  ac_rfl

/-- **Proposition 2.1(1) Complete Bracket & Positivity of Extremal Parameters**:
For any `0 ≤ S < 1/2` and positive root `t > 0` of `Q(t, S) = 0`:
1. `S < t < 1/2`,
2. `0 < 1 - S(1 + 2t)` (so `a² = (1 - S(1 + 2t))/4 > 0`),
3. `0 < t(t + 1/2)` (so `b² > 0`),
4. `0 ≤ 4t² + 2t - 1` (i.e. `t ≥ (√5 - 1)/4`),
5. `3/10 < t` (exact rational lower bound used in Lemma 3.1(2)). -/
theorem prop_extremal_bounds {S t : K} (hS0 : 0 ≤ S) (hS2 : ofNat K 2 * S < 1)
    (ht0 : 0 < t) (hroot : Qpoly t S = 0) :
    S < t ∧
    t < 1 / ofNat K 2 ∧
    0 < 1 - S * (1 + ofNat K 2 * t) ∧
    0 < t * (t + 1 / ofNat K 2) ∧
    0 ≤ ofNat K 4 * (t * t) + ofNat K 2 * t - 1 ∧
    ofNat K 3 / ofNat K 10 < t := by
  have hS_lt_t : S < t := by
    rcases le_total t S with hle | hgt
    · have hq := Qpoly_at_S_neg hS0 hS2
      by_cases heq : t = S
      · rw [heq] at hroot; rw [hroot] at hq; exact absurd hq (lt_irrefl 0)
      · have hlt : t < S := (lt_iff_le_not_le _ _).mpr ⟨hle, fun h => heq (le_antisymm hle h)⟩
        have hm := Qpoly_strictMono_nonneg hS2 (le_of_lt ht0) hlt
        rw [hroot] at hm
        exact absurd (lt_trans hm hq) (lt_irrefl 0)
    · by_cases heq : S = t
      · rw [← heq] at hroot
        have hq := Qpoly_at_S_neg hS0 hS2
        rw [hroot] at hq; exact absurd hq (lt_irrefl 0)
      · exact (lt_iff_le_not_le _ _).mpr ⟨hgt, fun h => heq (le_antisymm hgt h)⟩
  have ht_lt_half : t < 1 / ofNat K 2 := by
    have hqhalf : 0 < Qpoly (1 / ofNat K 2) S := by
      rw [Qpoly_at_half]; exact sub_pos.mpr hS2
    rcases le_total (1 / ofNat K 2) t with hle | hgt
    · by_cases heq : 1 / ofNat K 2 = t
      · rw [heq, hroot] at hqhalf; exact absurd hqhalf (lt_irrefl 0)
      · have hlt : 1 / ofNat K 2 < t := (lt_iff_le_not_le _ _).mpr ⟨hle, fun h => heq (le_antisymm hle h)⟩
        have hm := Qpoly_strictMono_nonneg hS2 (div_nonneg zero_le_one (ofNat_pos (by omega))) hlt
        rw [hroot] at hm
        exact absurd (lt_trans hqhalf hm) (lt_irrefl 0)
    · by_cases heq : t = 1 / ofNat K 2
      · rw [← heq, hroot] at hqhalf; exact absurd hqhalf (lt_irrefl 0)
      · exact (lt_iff_le_not_le _ _).mpr ⟨hgt, fun h => heq (le_antisymm hgt h)⟩
  have h1S_pos : 0 < 1 - S := sub_pos.mpr (lt_trans hS_lt_t (lt_trans ht_lt_half (by
    rw [div_lt_iff (ofNat_pos (by omega)), one_mul']
    rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega))))
  have ha2_pos : 0 < 1 - S * (1 + ofNat K 2 * t) := by
    by_cases hSz : S = 0
    · rw [hSz, zero_mul, sub_zero]; exact zero_lt_one
    · have hS_pos : 0 < S := (lt_iff_le_not_le _ _).mpr ⟨hS0, fun h => hSz (le_antisymm h hS0)⟩
      have hqup : 0 < Qpoly ((1 - S) / (ofNat K 2 * S)) S := by
        rw [Qpoly_at_upper hSz]
        exact div_pos (mul_pos (mul_pos h1S_pos (add_pos zero_lt_one hS_pos)) (sub_pos.mpr hS2))
          (mul_pos hS_pos hS_pos)
      have ht_lt_up : t < (1 - S) / (ofNat K 2 * S) := by
        rcases le_total ((1 - S) / (ofNat K 2 * S)) t with hle | hgt
        · by_cases heq : (1 - S) / (ofNat K 2 * S) = t
          · rw [heq, hroot] at hqup; exact absurd hqup (lt_irrefl 0)
          · have hlt : (1 - S) / (ofNat K 2 * S) < t :=
              (lt_iff_le_not_le _ _).mpr ⟨hle, fun h => heq (le_antisymm hle h)⟩
            have hm := Qpoly_strictMono_nonneg hS2
              (div_nonneg (le_of_lt h1S_pos) (mul_pos (ofNat_pos (by omega)) hS_pos)) hlt
            rw [hroot] at hm
            exact absurd (lt_trans hqup hm) (lt_irrefl 0)
        · by_cases heq : t = (1 - S) / (ofNat K 2 * S)
          · rw [← heq, hroot] at hqup; exact absurd hqup (lt_irrefl 0)
          · exact (lt_iff_le_not_le _ _).mpr ⟨hgt, fun h => heq (le_antisymm hgt h)⟩
      rw [lt_div_iff (mul_pos (ofNat_pos (by omega)) hS_pos)] at ht_lt_up
      apply sub_pos.mpr
      have heq : S * (1 + ofNat K 2 * t) = S + t * (ofNat K 2 * S) := by
        rw [OrderedField.left_distrib, mul_one]; congr 1; ac_rfl
      rw [heq]
      have h1 := OrderedField.add_lt_add_left S ht_lt_up
      have hR : S + (1 - S) = 1 := by rw [OrderedField.add_comm, sub_add_cancel]
      rwa [hR] at h1
  have hb2_pos : 0 < t * (t + 1 / ofNat K 2) :=
    mul_pos ht0 (add_pos ht0 (div_pos zero_lt_one (ofNat_pos (by omega))))
  have hgolden : 0 ≤ ofNat K 4 * (t * t) + ofNat K 2 * t - 1 := by
    have hshift := Qpoly_eq_golden_shift t S
    rw [hroot] at hshift
    have hprod : (1 - S) * (ofNat K 4 * (t * t) + ofNat K 2 * t - 1) = ofNat K 2 * S * t := by
      have h1 := congrArg (· + ofNat K 2 * S * t) hshift.symm
      rwa [sub_add_cancel, zero_add'] at h1
    have hnonneg : 0 ≤ (1 - S) * (ofNat K 4 * (t * t) + ofNat K 2 * t - 1) := by
      rw [hprod]; exact mul_nonneg (mul_nonneg (ofNat_nonneg _) hS0) (le_of_lt ht0)
    have hmul := mul_le_mul_of_nonneg_left hnonneg (le_of_lt (inv_pos h1S_pos))
    rwa [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h1S_pos), one_mul'] at hmul
  have ht_gt_3_10 : ofNat K 3 / ofNat K 10 < t := by
    apply lt_of_not_ge
    intro hle
    have h10_pos : (0 : K) < ofNat K 10 := ofNat_pos (by omega)
    have h3_10_nonneg : (0 : K) ≤ ofNat K 3 / ofNat K 10 := div_nonneg (ofNat_nonneg _) h10_pos
    have hsq : t * t ≤ (ofNat K 3 / ofNat K 10) * (ofNat K 3 / ofNat K 10) :=
      mul_le_mul hle hle (le_of_lt ht0) h3_10_nonneg
    have hquad_le : ofNat K 4 * (t * t) + ofNat K 2 * t - 1 ≤
        ofNat K 4 * ((ofNat K 3 / ofNat K 10) * (ofNat K 3 / ofNat K 10)) +
        ofNat K 2 * (ofNat K 3 / ofNat K 10) - 1 :=
      sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left hsq (ofNat_nonneg _))
        (mul_le_mul_of_nonneg_left hle (ofNat_nonneg _))) 1
    have hneg : ofNat K 4 * ((ofNat K 3 / ofNat K 10) * (ofNat K 3 / ofNat K 10)) +
        ofNat K 2 * (ofNat K 3 / ofNat K 10) - 1 < 0 := by
      have h100_pos : (0 : K) < ofNat K 10 * ofNat K 10 := mul_pos h10_pos h10_pos
      have h10_ne : ofNat K 10 ≠ 0 := ne_of_gt h10_pos
      rw [← mul_lt_mul_right h100_pos, zero_mul, sub_mul, right_distrib]
      have ha : ofNat K 4 * ((ofNat K 3 / ofNat K 10) * (ofNat K 3 / ofNat K 10)) *
          (ofNat K 10 * ofNat K 10) = ofNat K 36 := by
        calc ofNat K 4 * ((ofNat K 3 / ofNat K 10) * (ofNat K 3 / ofNat K 10)) *
              (ofNat K 10 * ofNat K 10)
            = ofNat K 4 * (((ofNat K 3 / ofNat K 10) * ofNat K 10) *
                           ((ofNat K 3 / ofNat K 10) * ofNat K 10)) := by ac_rfl
          _ = ofNat K 4 * (ofNat K 3 * ofNat K 3) := by rw [div_mul_cancel h10_ne]
          _ = ofNat K 36 := by rw [← ofNat_mul, ← ofNat_mul]
      have hb : ofNat K 2 * (ofNat K 3 / ofNat K 10) * (ofNat K 10 * ofNat K 10) = ofNat K 60 := by
        calc ofNat K 2 * (ofNat K 3 / ofNat K 10) * (ofNat K 10 * ofNat K 10)
            = ofNat K 2 * (((ofNat K 3 / ofNat K 10) * ofNat K 10) * ofNat K 10) := by ac_rfl
          _ = ofNat K 2 * (ofNat K 3 * ofNat K 10) := by rw [div_mul_cancel h10_ne]
          _ = ofNat K 60 := by rw [← ofNat_mul, ← ofNat_mul]
      have hc : (1 : K) * (ofNat K 10 * ofNat K 10) = ofNat K 100 := by
        rw [one_mul', ← ofNat_mul]
      rw [ha, hb, hc, ← ofNat_add]
      have : ofNat K 96 < ofNat K 100 := ofNat_lt_ofNat (K := K) (by omega)
      have hsub := add_lt_add_right (-(ofNat K 100)) this
      rwa [add_neg_cancel', ← OrderedField.sub_eq_add_neg] at hsub
    exact absurd (lt_of_le_of_lt (le_trans hgolden hquad_le) hneg) (lt_irrefl 0)
  exact ⟨hS_lt_t, ht_lt_half, ha2_pos, hb2_pos, hgolden, ht_gt_3_10⟩

/-- **Discriminant Identity & Positivity (eq. (3))**:
    If `Q(t, S) = 0`, then `(4(1 - S)t - (2S - 1))² = 8S² - 12S + 5`,
    and `8S² - 12S + 5 > 0` for all `S : K`. -/
theorem Qpoly_discriminant (t S : K) :
    (ofNat K 4 * (1 - S) * t - (ofNat K 2 * S - 1)) *
    (ofNat K 4 * (1 - S) * t - (ofNat K 2 * S - 1)) =
      ofNat K 4 * (1 - S) * Qpoly t S + (ofNat K 8 * (S * S) - ofNat K 12 * S + ofNat K 5) ∧
    0 < ofNat K 8 * (S * S) - ofNat K 12 * S + ofNat K 5 := by
  constructor
  · unfold Qpoly
    have hdiff_id : (ofNat K 4 * (1 - S) * t - (ofNat K 2 * S - 1)) *
        (ofNat K 4 * (1 - S) * t - (ofNat K 2 * S - 1)) -
        ofNat K 4 * (1 - S) * (ofNat K 4 * (1 - S) * (t * t) +
          ofNat K 2 * (1 - ofNat K 2 * S) * t - (1 - S)) =
        (1 - ofNat K 2 * S) * (1 - ofNat K 2 * S) + ofNat K 4 * ((1 - S) * (1 - S)) := by
      have hneg : -(ofNat K 2 * S - 1) = 1 - ofNat K 2 * S := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      have hL : ofNat K 4 * (1 - S) * t - (ofNat K 2 * S - 1) =
          ofNat K 4 * (1 - S) * t + (1 - ofNat K 2 * S) := by
        rw [OrderedField.sub_eq_add_neg, hneg]
      rw [hL]
      let A : K := ofNat K 4 * (1 - S)
      let B : K := 1 - ofNat K 2 * S
      let C : K := 1 - S
      have hAC : A * C = ofNat K 4 * ((1 - S) * (1 - S)) := by dsimp only [A, C]; ac_rfl
      rw [← hAC]
      show (A * t + B) * (A * t + B) - A * (A * (t * t) + ofNat K 2 * B * t - C) =
        B * B + A * C
      have h8 : A * t * B + B * (A * t) = A * (ofNat K 2 * B * t) := by
        have h2 : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [h2]
        simp only [OrderedField.left_distrib, right_distrib, one_mul']
        ac_rfl
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_add, neg_neg]
      have h16 : A * t * (A * t) = A * (A * (t * t)) := by ac_rfl
      rw [h16]
      calc A * (A * (t * t)) + B * (A * t) + (A * t * B + B * B) +
            (-(A * (A * (t * t))) + -(A * (ofNat K 2 * B * t)) + A * C)
          = (B * B + A * C) +
            (A * (A * (t * t)) + -(A * (A * (t * t)))) +
            ((A * t * B + B * (A * t)) + -(A * (ofNat K 2 * B * t))) := by ac_rfl
        _ = B * B + A * C := by rw [h8, add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    have hsum_id : (1 - ofNat K 2 * S) * (1 - ofNat K 2 * S) + ofNat K 4 * ((1 - S) * (1 - S)) =
        ofNat K 8 * (S * S) - ofNat K 12 * S + ofNat K 5 := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      have h4s2 : ofNat K 2 * S * (ofNat K 2 * S) = ofNat K 4 * (S * S) := by
        calc ofNat K 2 * S * (ofNat K 2 * S) = (ofNat K 2 * ofNat K 2) * (S * S) := by ac_rfl
          _ = ofNat K 4 * (S * S) := by rw [← ofNat_mul]
      have h8 : ofNat K 4 * (S * S) + ofNat K 4 * (S * S) = ofNat K 8 * (S * S) := by
        rw [← right_distrib, ← ofNat_add]
      have h12 : ofNat K 2 * S + ofNat K 2 * S + ofNat K 4 * S + ofNat K 4 * S = ofNat K 12 * S := by
        rw [← right_distrib, ← right_distrib, ← right_distrib, ← ofNat_add, ← ofNat_add, ← ofNat_add]
      have h5 : (1 : K) + ofNat K 4 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_add]
      rw [h4s2]
      calc 1 + -(ofNat K 2 * S) + (-(ofNat K 2 * S) + ofNat K 4 * (S * S)) +
            (ofNat K 4 + -(ofNat K 4 * S) + (-(ofNat K 4 * S) + ofNat K 4 * (S * S)))
          = (ofNat K 4 * (S * S) + ofNat K 4 * (S * S)) +
            -(ofNat K 2 * S + ofNat K 2 * S + ofNat K 4 * S + ofNat K 4 * S) + (1 + ofNat K 4) := by
            simp only [neg_add]; ac_rfl
        _ = ofNat K 8 * (S * S) + -(ofNat K 12 * S) + ofNat K 5 := by rw [h8, h12, h5]
    have h1 := congrArg (· + ofNat K 4 * (1 - S) * Qpoly t S) hdiff_id
    unfold Qpoly at h1
    rw [sub_add_cancel, hsum_id, OrderedField.add_comm] at h1
    exact h1
  · have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
    rw [← mul_lt_mul_right h2_pos, zero_mul]
    have hsq_id : (ofNat K 8 * (S * S) - ofNat K 12 * S + ofNat K 5) * ofNat K 2 =
        (ofNat K 4 * S - ofNat K 3) * (ofNat K 4 * S - ofNat K 3) + 1 := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul, neg_add, neg_neg]
      have h16 : ofNat K 8 * (S * S) * ofNat K 2 = ofNat K 4 * S * (ofNat K 4 * S) := by
        calc ofNat K 8 * (S * S) * ofNat K 2 = (ofNat K 8 * ofNat K 2) * (S * S) := by ac_rfl
          _ = (ofNat K 4 * ofNat K 4) * (S * S) := by rw [← ofNat_mul, ← ofNat_mul]
          _ = ofNat K 4 * S * (ofNat K 4 * S) := by ac_rfl
      have h24 : ofNat K 12 * S * ofNat K 2 = ofNat K 4 * S * ofNat K 3 + ofNat K 3 * (ofNat K 4 * S) := by
        calc ofNat K 12 * S * ofNat K 2 = (ofNat K 12 * ofNat K 2) * S := by ac_rfl
          _ = (ofNat K 4 * ofNat K 3 + ofNat K 3 * ofNat K 4) * S := by
              rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
          _ = ofNat K 4 * S * ofNat K 3 + ofNat K 3 * (ofNat K 4 * S) := by
              rw [right_distrib]; congr 1 <;> ac_rfl
      have h10 : ofNat K 5 * ofNat K 2 = ofNat K 3 * ofNat K 3 + 1 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_one, ← ofNat_add]
      rw [h16, h24, h10, neg_add]
      ac_rfl
    rw [hsq_id]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) zero_lt_one

/-- **Strict Improvement over Jin–Ke–Sui (2026) (`eq:jks`)**:
For every `S ∈ [0, 1/2)`, `81 · Q((4 + S)/9, S) = (1 - 2S)(55 + 33S + 2S²) > 0`,
hence `t*(S) < (4 + S)/9` across the entire low-trace interval! -/
theorem Qpoly_strict_improvement_jks {S t_star : K} (hS0 : 0 ≤ S) (hS2 : ofNat K 2 * S < 1)
    (_hts0 : 0 < t_star) (hroot : Qpoly t_star S = 0) :
    0 < Qpoly ((ofNat K 4 + S) / ofNat K 9) S ∧
    t_star < (ofNat K 4 + S) / ofNat K 9 := by
  have h9_pos : (0 : K) < ofNat K 9 := ofNat_pos (by omega)
  have h9_ne : ofNat K 9 ≠ 0 := ne_of_gt h9_pos
  have h81_pos : (0 : K) < ofNat K 9 * ofNat K 9 := mul_pos h9_pos h9_pos
  have hq_pos : 0 < Qpoly ((ofNat K 4 + S) / ofNat K 9) S := by
    rw [← mul_lt_mul_right h81_pos, zero_mul]
    have hid : Qpoly ((ofNat K 4 + S) / ofNat K 9) S * (ofNat K 9 * ofNat K 9) =
        (1 - ofNat K 2 * S) * (ofNat K 55 + ofNat K 33 * S + ofNat K 2 * (S * S)) := by
      unfold Qpoly
      rw [sub_mul, right_distrib]
      have ht1 : ofNat K 4 * (1 - S) * (((ofNat K 4 + S) / ofNat K 9) * ((ofNat K 4 + S) / ofNat K 9)) *
          (ofNat K 9 * ofNat K 9) = ofNat K 4 * (1 - S) * ((ofNat K 4 + S) * (ofNat K 4 + S)) := by
        calc ofNat K 4 * (1 - S) * (((ofNat K 4 + S) / ofNat K 9) * ((ofNat K 4 + S) / ofNat K 9)) *
              (ofNat K 9 * ofNat K 9)
            = ofNat K 4 * (1 - S) * ((((ofNat K 4 + S) / ofNat K 9) * ofNat K 9) *
                                     (((ofNat K 4 + S) / ofNat K 9) * ofNat K 9)) := by ac_rfl
          _ = ofNat K 4 * (1 - S) * ((ofNat K 4 + S) * (ofNat K 4 + S)) := by rw [div_mul_cancel h9_ne]
      have ht2 : ofNat K 2 * (1 - ofNat K 2 * S) * ((ofNat K 4 + S) / ofNat K 9) *
          (ofNat K 9 * ofNat K 9) = ofNat K 18 * (1 - ofNat K 2 * S) * (ofNat K 4 + S) := by
        calc ofNat K 2 * (1 - ofNat K 2 * S) * ((ofNat K 4 + S) / ofNat K 9) * (ofNat K 9 * ofNat K 9)
            = (ofNat K 2 * ofNat K 9) * (1 - ofNat K 2 * S) * (((ofNat K 4 + S) / ofNat K 9) * ofNat K 9) := by ac_rfl
          _ = ofNat K 18 * (1 - ofNat K 2 * S) * (ofNat K 4 + S) := by rw [div_mul_cancel h9_ne, ← ofNat_mul]
      have ht3 : (1 - S) * (ofNat K 9 * ofNat K 9) = ofNat K 81 * (1 - S) := by
        rw [← ofNat_mul, OrderedField.mul_comm]
      rw [ht1, ht2, ht3]
      have hnat_mul : ∀ (m n : Nat) (x : K), ofNat K m * (ofNat K n * x) = ofNat K (m * n) * x := by
        intro m n x; rw [← OrderedField.mul_assoc, ← ofNat_mul]
      have hL : ofNat K 4 * (1 - S) * ((ofNat K 4 + S) * (ofNat K 4 + S)) +
          ofNat K 18 * (1 - ofNat K 2 * S) * (ofNat K 4 + S) - ofNat K 81 * (1 - S) =
          ofNat K 55 + -(ofNat K 77 * S) + -(ofNat K 64 * (S * S)) + -(ofNat K 4 * (S * S * S)) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          mul_one, mul_neg, neg_mul, neg_add, neg_neg]
        have a1 : ofNat K 4 * (ofNat K 4 * ofNat K 4) = ofNat K 64 := by rw [← ofNat_mul, ← ofNat_mul]
        have a2 : ofNat K 4 * (ofNat K 4 * S) = ofNat K 16 * S := hnat_mul 4 4 S
        have a3 : ofNat K 4 * (S * ofNat K 4) = ofNat K 16 * S := by
          rw [OrderedField.mul_comm S]; exact hnat_mul 4 4 S
        have a4 : ofNat K 4 * S * (ofNat K 4 * ofNat K 4) = ofNat K 64 * S := by
          calc ofNat K 4 * S * (ofNat K 4 * ofNat K 4) = (ofNat K 4 * (ofNat K 4 * ofNat K 4)) * S := by ac_rfl
            _ = ofNat K 64 * S := by rw [a1]
        have a5 : ofNat K 4 * S * (ofNat K 4 * S) = ofNat K 16 * (S * S) := by
          calc ofNat K 4 * S * (ofNat K 4 * S) = (ofNat K 4 * ofNat K 4) * (S * S) := by ac_rfl
            _ = ofNat K 16 * (S * S) := by rw [← ofNat_mul]
        have a6 : ofNat K 4 * S * (S * ofNat K 4) = ofNat K 16 * (S * S) := by
          calc ofNat K 4 * S * (S * ofNat K 4) = (ofNat K 4 * ofNat K 4) * (S * S) := by ac_rfl
            _ = ofNat K 16 * (S * S) := by rw [← ofNat_mul]
        have a7 : ofNat K 4 * S * (S * S) = ofNat K 4 * (S * S * S) := by ac_rfl
        have b1 : ofNat K 18 * ofNat K 4 = ofNat K 72 := (ofNat_mul 18 4).symm
        have b2 : ofNat K 18 * (ofNat K 2 * S) * ofNat K 4 = ofNat K 144 * S := by
          calc ofNat K 18 * (ofNat K 2 * S) * ofNat K 4 = (ofNat K 18 * ofNat K 2 * ofNat K 4) * S := by ac_rfl
            _ = ofNat K 144 * S := by rw [← ofNat_mul, ← ofNat_mul]
        have b3 : ofNat K 18 * (ofNat K 2 * S) * S = ofNat K 36 * (S * S) := by
          calc ofNat K 18 * (ofNat K 2 * S) * S = (ofNat K 18 * ofNat K 2) * (S * S) := by ac_rfl
            _ = ofNat K 36 * (S * S) := by rw [← ofNat_mul]
        rw [a1, a2, a3, a4, a5, a6, a7, b1, b2, b3]
        have c0 : ofNat K 64 + ofNat K 72 + -ofNat K 81 = ofNat K 55 := by
          have : ofNat K 64 + ofNat K 72 = ofNat K 55 + ofNat K 81 := by rw [← ofNat_add, ← ofNat_add]
          rw [this, OrderedField.add_assoc, add_neg_cancel', add_zero]
        have c1 : ofNat K 16 * S + ofNat K 16 * S + ofNat K 18 * S + ofNat K 81 * S +
            (-(ofNat K 64 * S) + -(ofNat K 144 * S)) = -(ofNat K 77 * S) := by
          have hp : ofNat K 16 * S + ofNat K 16 * S + ofNat K 18 * S + ofNat K 81 * S = ofNat K 131 * S := by
            rw [← right_distrib, ← right_distrib, ← right_distrib, ← ofNat_add, ← ofNat_add, ← ofNat_add]
          have hm : ofNat K 64 * S + ofNat K 144 * S = ofNat K 208 * S := by
            rw [← right_distrib, ← ofNat_add]
          have h208 : ofNat K 208 * S = ofNat K 131 * S + ofNat K 77 * S := by
            rw [← right_distrib, ← ofNat_add]
          rw [hp, ← neg_add, hm, h208, neg_add]
          calc ofNat K 131 * S + (-(ofNat K 131 * S) + -(ofNat K 77 * S))
              = (ofNat K 131 * S + -(ofNat K 131 * S)) + -(ofNat K 77 * S) := by ac_rfl
            _ = -(ofNat K 77 * S) := by rw [add_neg_cancel', zero_add']
        have c2 : ofNat K 4 * (S * S) +
            (-(ofNat K 16 * (S * S)) + -(ofNat K 16 * (S * S)) + -(ofNat K 36 * (S * S))) =
            -(ofNat K 64 * (S * S)) := by
          have hm : ofNat K 16 * (S * S) + ofNat K 16 * (S * S) + ofNat K 36 * (S * S) =
              ofNat K 68 * (S * S) := by
            rw [← right_distrib, ← right_distrib, ← ofNat_add, ← ofNat_add]
          have h68 : ofNat K 68 * (S * S) = ofNat K 4 * (S * S) + ofNat K 64 * (S * S) := by
            rw [← right_distrib, ← ofNat_add]
          rw [← neg_add, ← neg_add, hm, h68, neg_add]
          calc ofNat K 4 * (S * S) + (-(ofNat K 4 * (S * S)) + -(ofNat K 64 * (S * S)))
              = (ofNat K 4 * (S * S) + -(ofNat K 4 * (S * S))) + -(ofNat K 64 * (S * S)) := by ac_rfl
            _ = -(ofNat K 64 * (S * S)) := by rw [add_neg_cancel', zero_add']
        calc _ = (ofNat K 64 + ofNat K 72 + -ofNat K 81) +
              (ofNat K 16 * S + ofNat K 16 * S + ofNat K 18 * S + ofNat K 81 * S +
                (-(ofNat K 64 * S) + -(ofNat K 144 * S))) +
              (ofNat K 4 * (S * S) +
                (-(ofNat K 16 * (S * S)) + -(ofNat K 16 * (S * S)) + -(ofNat K 36 * (S * S)))) +
              -(ofNat K 4 * (S * S * S)) := by ac_rfl
          _ = ofNat K 55 + -(ofNat K 77 * S) + -(ofNat K 64 * (S * S)) +
              -(ofNat K 4 * (S * S * S)) := by rw [c0, c1, c2]
      have hR : (1 - ofNat K 2 * S) * (ofNat K 55 + ofNat K 33 * S + ofNat K 2 * (S * S)) =
          ofNat K 55 + -(ofNat K 77 * S) + -(ofNat K 64 * (S * S)) + -(ofNat K 4 * (S * S * S)) := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', neg_mul]
        have r1 : ofNat K 2 * S * ofNat K 55 = ofNat K 110 * S := by
          calc ofNat K 2 * S * ofNat K 55 = (ofNat K 2 * ofNat K 55) * S := by ac_rfl
            _ = ofNat K 110 * S := by rw [← ofNat_mul]
        have r2 : ofNat K 2 * S * (ofNat K 33 * S) = ofNat K 66 * (S * S) := by
          calc ofNat K 2 * S * (ofNat K 33 * S) = (ofNat K 2 * ofNat K 33) * (S * S) := by ac_rfl
            _ = ofNat K 66 * (S * S) := by rw [← ofNat_mul]
        have r3 : ofNat K 2 * S * (ofNat K 2 * (S * S)) = ofNat K 4 * (S * S * S) := by
          calc ofNat K 2 * S * (ofNat K 2 * (S * S)) = (ofNat K 2 * ofNat K 2) * (S * S * S) := by ac_rfl
            _ = ofNat K 4 * (S * S * S) := by rw [← ofNat_mul]
        rw [r1, r2, r3]
        have s1 : ofNat K 33 * S + -(ofNat K 110 * S) = -(ofNat K 77 * S) := by
          have h110 : ofNat K 110 * S = ofNat K 33 * S + ofNat K 77 * S := by
            rw [← right_distrib, ← ofNat_add]
          rw [h110, neg_add, ← OrderedField.add_assoc, add_neg_cancel', zero_add']
        have s2 : ofNat K 2 * (S * S) + -(ofNat K 66 * (S * S)) = -(ofNat K 64 * (S * S)) := by
          have h66 : ofNat K 66 * (S * S) = ofNat K 2 * (S * S) + ofNat K 64 * (S * S) := by
            rw [← right_distrib, ← ofNat_add]
          rw [h66, neg_add, ← OrderedField.add_assoc, add_neg_cancel', zero_add']
        calc _ = ofNat K 55 + (ofNat K 33 * S + -(ofNat K 110 * S)) +
              (ofNat K 2 * (S * S) + -(ofNat K 66 * (S * S))) + -(ofNat K 4 * (S * S * S)) := by ac_rfl
          _ = ofNat K 55 + -(ofNat K 77 * S) + -(ofNat K 64 * (S * S)) +
              -(ofNat K 4 * (S * S * S)) := by rw [s1, s2]
      rw [hL, hR]
    rw [hid]
    have h12S : 0 < 1 - ofNat K 2 * S := sub_pos.mpr hS2
    have hpoly_pos : 0 < ofNat K 55 + ofNat K 33 * S + ofNat K 2 * (S * S) :=
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (ofNat_pos (by omega)) (mul_nonneg (ofNat_nonneg _) hS0))
        (mul_nonneg (ofNat_nonneg _) (sq_nonneg S))
    exact mul_pos h12S hpoly_pos
  refine ⟨hq_pos, ?_⟩
  apply lt_of_not_ge
  intro hge
  by_cases heq : (ofNat K 4 + S) / ofNat K 9 = t_star
  · rw [heq, hroot] at hq_pos; exact absurd hq_pos (lt_irrefl 0)
  · have hlt : (ofNat K 4 + S) / ofNat K 9 < t_star :=
      (lt_iff_le_not_le _ _).mpr ⟨hge, fun h => heq (le_antisymm hge h)⟩
    have hm := Qpoly_strictMono_nonneg hS2
      (div_nonneg (add_nonneg (ofNat_nonneg _) hS0) h9_pos) hlt
    rw [hroot] at hm
    exact absurd (lt_trans hq_pos hm) (lt_irrefl 0)

/-! ## Section 2: Explicit `5 × 5` Matrix `A*(S)` & Characteristic Polynomial (Prop. 2.1(2)) -/

/-- `5 × 5` matrices over any `OrderedField K`. -/
abbrev Mat5 (K : Type) := Fin 5 → Fin 5 → K

/-- Trace of a `5 × 5` matrix. -/
def tr5 (M : Mat5 K) : K :=
  M 0 0 + M 1 1 + M 2 2 + M 3 3 + M 4 4

/-- `2 × 2` determinant. -/
def det2 (a b c d : K) : K := a * d - b * c

/-- `3 × 3` determinant via cofactor expansion along row 0. -/
def det3 (M : Fin 3 → Fin 3 → K) : K :=
  M 0 0 * det2 (M 1 1) (M 1 2) (M 2 1) (M 2 2) -
  M 0 1 * det2 (M 1 0) (M 1 2) (M 2 0) (M 2 2) +
  M 0 2 * det2 (M 1 0) (M 1 1) (M 2 0) (M 2 1)

/-- Index map inserting a gap at `j : Fin (n + 1)` (pure-core replacement for `Fin.succAbove`). -/
def skipIdx {n : Nat} (j : Fin (n + 1)) (c : Fin n) : Fin (n + 1) :=
  if h : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩

/-- Minor obtained by deleting row 0 and column `j` from a `(n+1) × (n+1)` matrix. -/
def subRow0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → K) (j : Fin (n + 1)) :
    Fin n → Fin n → K :=
  fun r c => M r.succ (skipIdx j c)

/-- `4 × 4` determinant via cofactor expansion along row 0. -/
def det4 (M : Fin 4 → Fin 4 → K) : K :=
  M 0 0 * det3 (subRow0 M 0) -
  M 0 1 * det3 (subRow0 M 1) +
  M 0 2 * det3 (subRow0 M 2) -
  M 0 3 * det3 (subRow0 M 3)

/-- `5 × 5` determinant via cofactor expansion along row 0. -/
def det5 (M : Mat5 K) : K :=
  M 0 0 * det4 (subRow0 M 0) -
  M 0 1 * det4 (subRow0 M 1) +
  M 0 2 * det4 (subRow0 M 2) -
  M 0 3 * det4 (subRow0 M 3) +
  M 0 4 * det4 (subRow0 M 4)

/-- Characteristic matrix `x I₅ - A`. -/
def charMat5 (x : K) (A : Mat5 K) : Mat5 K :=
  fun i j => (if i = j then x else 0) - A i j

/-- Explicit mirror-symmetric weighted `5`-cycle extremal matrix `A*(S)` (eq. (4)):
    diagonal `(S, 0, 0, 0, 0)`, edges `(0,1),(0,4) = a`, `(1,2),(3,4) = b`, `(2,3) = 1/2`. -/
def A_star (S a b : K) : Mat5 K := fun i j =>
  match i.val, j.val with
  | 0, 0 => S
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 => a
  | 1, 2 | 2, 1 | 3, 4 | 4, 3 => b
  | 2, 3 | 3, 2 => 1 / ofNat K 2
  | _, _ => 0

theorem A_star_symm (S a b : K) (i j : Fin 5) :
    A_star S a b i j = A_star S a b j i := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl

theorem A_star_nonneg {S a b : K} (hS : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : Fin 5) :
    0 ≤ A_star S a b i j := by
  have hhalf : (0 : K) ≤ 1 / ofNat K 2 := div_nonneg zero_le_one (ofNat_pos (by omega))
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 => exact hS
  | 0, 1 | 1, 0 | 0, 4 | 4, 0 => exact ha
  | 1, 2 | 2, 1 | 3, 4 | 4, 3 => exact hb
  | 2, 3 | 3, 2 => exact hhalf
  | 0, 2 | 0, 3 | 1, 1 | 1, 3 | 1, 4
  | 2, 0 | 2, 2 | 2, 4 | 3, 0 | 3, 1 | 3, 3 | 4, 1 | 4, 2 | 4, 4 => exact le_refl 0

theorem A_star_tr (S a b : K) : tr5 (A_star S a b) = S := by
  change S + 0 + 0 + 0 + 0 = S
  simp only [add_zero]

/-- Exact symbolic expansion of `det5 (x I₅ - A_star S a b)` for arbitrary `(x, S, a, b)`:
    `det(x I₅ - A*(S)) = (x - S)((x² - b²)² - (1/4) x²) - 2 a² (x(x² - b²) - (1/4) x + (1/2) b²)`. -/
theorem A_star_charpoly_general (x S a b : K) :
    det5 (charMat5 x (A_star S a b)) =
      (x - S) * ((x * x - b * b) * (x * x - b * b) - (1 / ofNat K 4) * (x * x)) -
      ofNat K 2 * (a * a) * (x * (x * x - b * b) - (1 / ofNat K 4) * x + (1 / ofNat K 2) * (b * b)) := by
  let h : K := 1 / ofNat K 2
  have hh : h * h = 1 / ofNat K 4 := by
    dsimp only [h]
    have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by omega)
    rw [div_mul_div _ _ _ _ h2_ne h2_ne, one_mul', ← ofNat_mul]
  let M : Mat5 K := charMat5 x (A_star S a b)
  -- Concrete entries of M = x I₅ - A*(S):
  have hM00 : M 0 0 = x - S := rfl
  have hM01 : M 0 1 = -a := by show (0 : K) - a = -a; exact zero_sub a
  have hM02 : M 0 2 = 0 := by show (0 : K) - 0 = 0; exact sub_zero 0
  have hM03 : M 0 3 = 0 := by show (0 : K) - 0 = 0; exact sub_zero 0
  have hM04 : M 0 4 = -a := by show (0 : K) - a = -a; exact zero_sub a
  -- Cofactor (0, 0): 4x4 path P_4 with weights b, h, b
  have hC0 : det4 (subRow0 M 0) = (x * x - b * b) * (x * x - b * b) - (h * h) * (x * x) := by
    change (x - 0) * ((x - 0) * ((x - 0) * (x - 0) - (0 - b) * (0 - b)) -
              (0 - h) * ((0 - h) * (x - 0) - (0 - b) * (0 - 0)) +
              (0 - 0) * ((0 - h) * (0 - b) - (x - 0) * (0 - 0))) -
           (0 - b) * ((0 - b) * ((x - 0) * (x - 0) - (0 - b) * (0 - b)) -
              (0 - h) * ((0 - 0) * (x - 0) - (0 - b) * (0 - 0)) +
              (0 - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - 0))) +
           (0 - 0) * ((0 - b) * ((0 - h) * (x - 0) - (0 - b) * (0 - 0)) -
              (x - 0) * ((0 - 0) * (x - 0) - (0 - b) * (0 - 0)) +
              (0 - 0) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - 0))) -
           (0 - 0) * ((0 - b) * ((0 - h) * (0 - b) - (x - 0) * (0 - 0)) -
              (x - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - 0)) +
              (0 - h) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - 0))) = _
    simp only [sub_zero, zero_sub, mul_zero, zero_mul, add_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    ac_rfl
  -- Cofactor (0, 1):
  have hC1 : det4 (subRow0 M 1) = (-a) * (x * (x * x - b * b) - (h * h) * x + h * (b * b)) := by
    change (0 - a) * ((x - 0) * ((x - 0) * (x - 0) - (0 - b) * (0 - b)) -
              (0 - h) * ((0 - h) * (x - 0) - (0 - b) * (0 - 0)) +
              (0 - 0) * ((0 - h) * (0 - b) - (x - 0) * (0 - 0))) -
           (0 - b) * ((0 - 0) * ((x - 0) * (x - 0) - (0 - b) * (0 - b)) -
              (0 - h) * ((0 - 0) * (x - 0) - (0 - b) * (0 - a)) +
              (0 - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - a))) +
           (0 - 0) * ((0 - 0) * ((0 - h) * (x - 0) - (0 - b) * (0 - 0)) -
              (x - 0) * ((0 - 0) * (x - 0) - (0 - b) * (0 - a)) +
              (0 - 0) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - a))) -
           (0 - 0) * ((0 - 0) * ((0 - h) * (0 - b) - (x - 0) * (0 - 0)) -
              (x - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - a)) +
              (0 - h) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - a))) = _
    simp only [sub_zero, zero_sub, mul_zero, zero_mul, add_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
      mul_neg, neg_add, neg_neg]
    ac_rfl
  -- Cofactor (0, 4):
  -- Rows 1..4, cols 0..3: [-a, x, -b, 0], [0, -b, x, -h], [0, 0, -h, x], [-a, 0, 0, -b]
  have hC4 : det4 (subRow0 M 4) = a * (x * (x * x - b * b) - (h * h) * x + h * (b * b)) := by
    change (0 - a) * ((0 - b) * ((0 - h) * (0 - b) - (x - 0) * (0 - 0)) -
              (x - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - 0)) +
              (0 - h) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - 0))) -
           (x - 0) * ((0 - 0) * ((0 - h) * (0 - b) - (x - 0) * (0 - 0)) -
              (x - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - a)) +
              (0 - h) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - a))) +
           (0 - b) * ((0 - 0) * ((0 - 0) * (0 - b) - (x - 0) * (0 - 0)) -
              (0 - b) * ((0 - 0) * (0 - b) - (x - 0) * (0 - a)) +
              (0 - h) * ((0 - 0) * (0 - 0) - (0 - 0) * (0 - a))) -
           (0 - 0) * ((0 - 0) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - 0)) -
              (0 - b) * ((0 - 0) * (0 - 0) - (0 - h) * (0 - a)) +
              (x - 0) * ((0 - 0) * (0 - 0) - (0 - 0) * (0 - a))) = _
    simp only [sub_zero, zero_sub, mul_zero, zero_mul, add_zero, neg_zero, mul_neg, neg_mul, neg_neg]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
      mul_neg, neg_add, neg_neg]
    ac_rfl
  change M 0 0 * det4 (subRow0 M 0) - M 0 1 * det4 (subRow0 M 1) +
         M 0 2 * det4 (subRow0 M 2) - M 0 3 * det4 (subRow0 M 3) +
         M 0 4 * det4 (subRow0 M 4) = _
  rw [hM00, hM01, hM02, hM03, hM04, hC0, hC1, hC4, hh]
  simp only [zero_mul, add_zero, sub_zero, neg_mul, mul_neg, neg_neg]
  have h2a : ofNat K 2 * (a * a) = a * a + a * a := by
    have h2_eq : (ofNat K 2 : K) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [h2_eq, right_distrib, one_mul']
  rw [h2a]
  dsimp only [h]
  simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_add]
  ac_rfl

/-- **Proposition 2.1(2) Exact Characteristic Polynomial Remainder Identity**:
With `a² = (1 - S(1 + 2t))/4` and `b² = t(t + 1/2)`,
`det(x I₅ - A*(S)) - (x - 1)(x - t)²(x - (S - 1/2 - t))(x + 1/2 + t) = -(1/8)(x - t)(2x + 2t + 1) Q(t, S)`! -/
theorem A_star_charpoly_identity (x S t a b : K)
    (ha : a * a = (1 - S * (1 + ofNat K 2 * t)) / ofNat K 4)
    (hb : b * b = t * (t + 1 / ofNat K 2)) :
    det5 (charMat5 x (A_star S a b)) -
      (x - 1) * ((x - t) * (x - t)) * (x - (S - 1 / ofNat K 2 - t)) * (x + 1 / ofNat K 2 + t) =
      -(1 / ofNat K 8) * (x - t) * (ofNat K 2 * x + ofNat K 2 * t + 1) * Qpoly t S := by
  rw [A_star_charpoly_general, ha]
  have h2_ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h4_ne : (ofNat K 4 : K) ≠ 0 := ofNat_ne_zero (by omega)
  have h8_ne : (ofNat K 8 : K) ≠ 0 := ofNat_ne_zero (by omega)
  let F : K := (x - t) * (x + 1 / ofNat K 2 + t)
  -- Key factorization: F = x² + (1/2)x - b²
  have hF_eq : F = x * x + (1 / ofNat K 2) * x - b * b := by
    dsimp only [F]; rw [hb]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      neg_mul, neg_add]
    calc _ = (x * x + 1 / ofNat K 2 * x + -(t * t) + -(t * (1 / ofNat K 2))) + (x * t + -(x * t)) := by ac_rfl
      _ = x * x + 1 / ofNat K 2 * x + (-(t * t) + -(t * (1 / ofNat K 2))) := by
          rw [add_neg_cancel', add_zero]; ac_rfl
  -- Factor 1: (x² - b²)² - (1/4) x² = F * (x² - (1/2) x - b²)
  have hfac1 : (x * x - b * b) * (x * x - b * b) - (1 / ofNat K 4) * (x * x) =
      F * (x * x - (1 / ofNat K 2) * x - b * b) := by
    rw [hF_eq]
    have h4 : (1 / ofNat K 2 : K) * (1 / ofNat K 2) = 1 / ofNat K 4 := by
      rw [div_mul_div _ _ _ _ h2_ne h2_ne, one_mul', ← ofNat_mul]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    have h14 : 1 / ofNat K 2 * x * (1 / ofNat K 2 * x) = 1 / ofNat K 4 * (x * x) := by
      calc 1 / ofNat K 2 * x * (1 / ofNat K 2 * x) = ((1 / ofNat K 2) * (1 / ofNat K 2)) * (x * x) := by ac_rfl
        _ = 1 / ofNat K 4 * (x * x) := by rw [h4]
    rw [h14]
    symm
    calc _ = (x * x * (x * x) + -(b * b * (x * x)) + (-(x * x * (b * b)) + b * b * (b * b)) +
           -(1 / ofNat K 4 * (x * x))) +
          (1 / ofNat K 2 * x * (x * x) + -(1 / ofNat K 2 * x * (x * x))) +
          (b * b * (1 / ofNat K 2 * x) + -(b * b * (1 / ofNat K 2 * x))) := by ac_rfl
      _ = x * x * (x * x) + -(b * b * (x * x)) + (-(x * x * (b * b)) + b * b * (b * b)) +
          -(1 / ofNat K 4 * (x * x)) := by
          rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
  -- Factor 2: x(x² - b²) - (1/4) x + (1/2) b² = F * (x - 1/2)
  have hfac2 : x * (x * x - b * b) - (1 / ofNat K 4) * x + (1 / ofNat K 2) * (b * b) =
      F * (x - 1 / ofNat K 2) := by
    rw [hF_eq]
    have h4 : (1 / ofNat K 2 : K) * (1 / ofNat K 2) = 1 / ofNat K 4 := by
      rw [div_mul_div _ _ _ _ h2_ne h2_ne, one_mul', ← ofNat_mul]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_neg, neg_mul, neg_add, neg_neg]
    have h14 : 1 / ofNat K 2 * x * (1 / ofNat K 2) = 1 / ofNat K 4 * x := by
      calc 1 / ofNat K 2 * x * (1 / ofNat K 2) = ((1 / ofNat K 2) * (1 / ofNat K 2)) * x := by ac_rfl
        _ = 1 / ofNat K 4 * x := by rw [h4]
    rw [h14]
    symm
    calc _ = (x * (x * x) + -(x * (b * b)) + -(1 / ofNat K 4 * x) + 1 / ofNat K 2 * (b * b)) +
          (1 / ofNat K 2 * x * x + -(1 / ofNat K 2 * x * x)) := by ac_rfl
      _ = x * (x * x) + -(x * (b * b)) + -(1 / ofNat K 4 * x) + 1 / ofNat K 2 * (b * b) := by
          rw [add_neg_cancel', add_zero]
  -- Factor 3: target = F * ((x - 1)(x - t)(x - (S - 1/2 - t)))
  have hfac3 : (x - 1) * ((x - t) * (x - t)) * (x - (S - 1 / ofNat K 2 - t)) * (x + 1 / ofNat K 2 + t) =
      F * ((x - 1) * (x - t) * (x - (S - 1 / ofNat K 2 - t))) := by
    dsimp only [F]; ac_rfl
  -- Factor 4: RHS = F * (-Q(t, S) / 4)
  have hfac4 : -(1 / ofNat K 8) * (x - t) * (ofNat K 2 * x + ofNat K 2 * t + 1) * Qpoly t S =
      F * (-(Qpoly t S / ofNat K 4)) := by
    dsimp only [F]
    have h2F : ofNat K 2 * (x + 1 / ofNat K 2 + t) = ofNat K 2 * x + ofNat K 2 * t + 1 := by
      rw [OrderedField.left_distrib, OrderedField.left_distrib,
          OrderedField.mul_comm (ofNat K 2) (1 / ofNat K 2), div_mul_cancel h2_ne]
      ac_rfl
    have h8_eq : (1 / ofNat K 8 : K) * ofNat K 2 = 1 / ofNat K 4 := by
      rw [div_mul_eq_mul_div, one_mul', div_eq_div_iff h8_ne h4_ne, one_mul', ← ofNat_mul]
    rw [← h2F]
    calc -(1 / ofNat K 8) * (x - t) * (ofNat K 2 * (x + 1 / ofNat K 2 + t)) * Qpoly t S
        = -((x - t) * (x + 1 / ofNat K 2 + t) * (((1 / ofNat K 8) * ofNat K 2) * Qpoly t S)) := by
            simp only [neg_mul]; congr 1; ac_rfl
      _ = (x - t) * (x + 1 / ofNat K 2 + t) * -(Qpoly t S / ofNat K 4) := by
            rw [h8_eq, mul_neg]; congr 1
            have hq : (1 / ofNat K 4 : K) * Qpoly t S = Qpoly t S / ofNat K 4 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, one_mul', OrderedField.mul_comm]
            rw [hq]
  rw [hfac1, hfac2, hfac3, hfac4]
  -- Now factor F out of the entire LHS!
  have hLHS : (x - S) * (F * (x * x - 1 / ofNat K 2 * x - b * b)) -
      ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (F * (x - 1 / ofNat K 2)) -
      F * ((x - 1) * (x - t) * (x - (S - 1 / ofNat K 2 - t))) =
      F * ((x - S) * (x * x - 1 / ofNat K 2 * x - b * b) -
           ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (x - 1 / ofNat K 2) -
           (x - 1) * (x - t) * (x - (S - 1 / ofNat K 2 - t))) := by
    have h1 : (x - S) * (F * (x * x - 1 / ofNat K 2 * x - b * b)) =
        F * ((x - S) * (x * x - 1 / ofNat K 2 * x - b * b)) := by ac_rfl
    have h2 : ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (F * (x - 1 / ofNat K 2)) =
        F * (ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (x - 1 / ofNat K 2)) := by ac_rfl
    rw [h1, h2, ← mul_sub, ← mul_sub]
  rw [hLHS]
  congr 1
  -- Remaining goal: pure 4-cleared cubic identity equal to -Q(t, S) / 4!
  -- Multiply both sides by 4 ≠ 0:
  have hmul4 : ((x - S) * (x * x - 1 / ofNat K 2 * x - b * b) -
      ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (x - 1 / ofNat K 2) -
      (x - 1) * (x - t) * (x - (S - 1 / ofNat K 2 - t))) * ofNat K 4 = -Qpoly t S := by
    rw [hb]
    have h4_half : (1 / ofNat K 2 : K) * ofNat K 4 = ofNat K 2 := by
      rw [div_mul_eq_mul_div, one_mul', div_eq_iff h2_ne, ← ofNat_mul]
    have h2_half : (1 / ofNat K 2 : K) * ofNat K 2 = 1 := div_mul_cancel h2_ne
    have h4_eq : (ofNat K 4 : K) = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
    -- Term 1 * 4 = 2*(x - S)*(2*x² - x - 2*t² - t)
    have hT1 : (x - S) * (x * x - 1 / ofNat K 2 * x - t * (t + 1 / ofNat K 2)) * ofNat K 4 =
        ofNat K 2 * (x - S) * (ofNat K 2 * (x * x) - x - ofNat K 2 * (t * t) - t) := by
      rw [h4_eq]
      calc (x - S) * (x * x - 1 / ofNat K 2 * x - t * (t + 1 / ofNat K 2)) * (ofNat K 2 * ofNat K 2)
          = ofNat K 2 * (x - S) * ((x * x - 1 / ofNat K 2 * x - t * (t + 1 / ofNat K 2)) * ofNat K 2) := by ac_rfl
        _ = ofNat K 2 * (x - S) * (ofNat K 2 * (x * x) - x - ofNat K 2 * (t * t) - t) := by
            congr 1
            rw [sub_mul, sub_mul, OrderedField.left_distrib, OrderedField.mul_comm (x * x) (ofNat K 2),
                OrderedField.mul_comm (1 / ofNat K 2 * x), right_distrib]
            have hx2 : ofNat K 2 * (1 / ofNat K 2 * x) = x := by
              rw [← OrderedField.mul_assoc, OrderedField.mul_comm (ofNat K 2) (1 / ofNat K 2), h2_half, one_mul']
            rw [hx2]
            have hb1 : t * t * ofNat K 2 = ofNat K 2 * (t * t) := OrderedField.mul_comm _ _
            have hb2 : t * (1 / ofNat K 2) * ofNat K 2 = t := by
              rw [OrderedField.mul_assoc, h2_half, mul_one]
            rw [hb1, hb2]
            simp only [OrderedField.sub_eq_add_neg, neg_add]
            ac_rfl
    -- Term 2 * 4 = (1 - S - 2 S t) * (2 x - 1)
    have hT2 : ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (x - 1 / ofNat K 2) * ofNat K 4 =
        (1 - S - ofNat K 2 * S * t) * (ofNat K 2 * x - 1) := by
      have h1 : ofNat K 2 * ((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * (x - 1 / ofNat K 2) * ofNat K 4 =
          (((1 - S * (1 + ofNat K 2 * t)) / ofNat K 4) * ofNat K 4) * (ofNat K 2 * (x - 1 / ofNat K 2)) := by ac_rfl
      rw [h1, div_mul_cancel h4_ne]
      congr 1
      · rw [OrderedField.left_distrib, mul_one]
        simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
      · rw [mul_sub, OrderedField.mul_comm (ofNat K 2) (1 / ofNat K 2), h2_half]
    -- Term 3 * 4 = 2*(x - 1)*(x - t)*(2x - 2S + 1 + 2t)
    have hT3 : (x - 1) * (x - t) * (x - (S - 1 / ofNat K 2 - t)) * ofNat K 4 =
        ofNat K 2 * (x - 1) * (x - t) * (ofNat K 2 * x - ofNat K 2 * S + 1 + ofNat K 2 * t) := by
      rw [h4_eq]
      calc (x - 1) * (x - t) * (x - (S - 1 / ofNat K 2 - t)) * (ofNat K 2 * ofNat K 2)
          = ofNat K 2 * (x - 1) * (x - t) * ((x - (S - 1 / ofNat K 2 - t)) * ofNat K 2) := by ac_rfl
        _ = ofNat K 2 * (x - 1) * (x - t) * (ofNat K 2 * x - ofNat K 2 * S + 1 + ofNat K 2 * t) := by
            congr 1
            simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul, neg_add, neg_neg]
            rw [h2_half]
            have hx : x * ofNat K 2 = ofNat K 2 * x := OrderedField.mul_comm _ _
            have hS : S * ofNat K 2 = ofNat K 2 * S := OrderedField.mul_comm _ _
            have ht : t * ofNat K 2 = ofNat K 2 * t := OrderedField.mul_comm _ _
            rw [hx, hS, ht]; ac_rfl
    rw [sub_mul, sub_mul, hT1, hT2, hT3]
    -- Collect each of the three cubic/linear polynomials by powers of x: x³, x², x¹, x⁰
    have h22 : (ofNat K 2 : K) * ofNat K 2 = ofNat K 4 := (ofNat_mul 2 2).symm
    have h2plus2 : (ofNat K 2 : K) + ofNat K 2 = ofNat K 4 := (ofNat_add 2 2).symm
    have hP1 : ofNat K 2 * (x - S) * (ofNat K 2 * (x * x) - x - ofNat K 2 * (t * t) - t) =
        ofNat K 4 * (x * x * x) + (-(ofNat K 2) + -(ofNat K 4 * S)) * (x * x) +
        (-(ofNat K 4 * (t * t)) + -(ofNat K 2 * t) + ofNat K 2 * S) * x +
        (ofNat K 4 * S * (t * t) + ofNat K 2 * S * t) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_neg, neg_mul, neg_add, neg_neg]
      have m1 : ofNat K 2 * x * (ofNat K 2 * (x * x)) = ofNat K 4 * (x * x * x) := by
        calc ofNat K 2 * x * (ofNat K 2 * (x * x)) = (ofNat K 2 * ofNat K 2) * (x * x * x) := by ac_rfl
          _ = ofNat K 4 * (x * x * x) := by rw [h22]
      have m2 : ofNat K 2 * S * (ofNat K 2 * (x * x)) = ofNat K 4 * S * (x * x) := by
        calc ofNat K 2 * S * (ofNat K 2 * (x * x)) = (ofNat K 2 * ofNat K 2) * S * (x * x) := by ac_rfl
          _ = ofNat K 4 * S * (x * x) := by rw [h22]
      have m3 : ofNat K 2 * x * (ofNat K 2 * (t * t)) = ofNat K 4 * (t * t) * x := by
        calc ofNat K 2 * x * (ofNat K 2 * (t * t)) = (ofNat K 2 * ofNat K 2) * (t * t) * x := by ac_rfl
          _ = ofNat K 4 * (t * t) * x := by rw [h22]
      have m4 : ofNat K 2 * S * (ofNat K 2 * (t * t)) = ofNat K 4 * S * (t * t) := by
        calc ofNat K 2 * S * (ofNat K 2 * (t * t)) = (ofNat K 2 * ofNat K 2) * S * (t * t) := by ac_rfl
          _ = ofNat K 4 * S * (t * t) := by rw [h22]
      rw [m1, m2, m3, m4]; ac_rfl
    have hP2 : (1 - S - ofNat K 2 * S * t) * (ofNat K 2 * x - 1) =
        (ofNat K 2 + -(ofNat K 2 * S) + -(ofNat K 4 * S * t)) * x +
        (-1 + S + ofNat K 2 * S * t) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      have m1 : ofNat K 2 * S * t * (ofNat K 2 * x) = ofNat K 4 * S * t * x := by
        calc ofNat K 2 * S * t * (ofNat K 2 * x) = (ofNat K 2 * ofNat K 2) * S * t * x := by ac_rfl
          _ = ofNat K 4 * S * t * x := by rw [h22]
      rw [m1]; ac_rfl
    have hP3 : ofNat K 2 * (x - 1) * (x - t) * (ofNat K 2 * x - ofNat K 2 * S + 1 + ofNat K 2 * t) =
        ofNat K 4 * (x * x * x) + (-(ofNat K 2) + -(ofNat K 4 * S)) * (x * x) +
        (-(ofNat K 4 * (t * t)) + -(ofNat K 2 * t) + ofNat K 4 * S + ofNat K 4 * S * t + -(ofNat K 2)) * x +
        (ofNat K 2 * t + ofNat K 4 * (t * t) + -(ofNat K 4 * S * t)) := by
      have hquad : (x - 1) * (x - t) = x * x + (-1 + -t) * x + t := by
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', mul_neg, neg_mul, neg_add, neg_neg]; ac_rfl
      have h2l : ofNat K 2 * (x - 1) * (x - t) = ofNat K 2 * ((x - 1) * (x - t)) := by ac_rfl
      rw [h2l, hquad]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      have n1 : ofNat K 2 * (x * x) * (ofNat K 2 * x) = ofNat K 4 * (x * x * x) := by
        calc ofNat K 2 * (x * x) * (ofNat K 2 * x) = (ofNat K 2 * ofNat K 2) * (x * x * x) := by ac_rfl
          _ = ofNat K 4 * (x * x * x) := by rw [h22]
      have n2 : ofNat K 2 * (x * x) * (ofNat K 2 * S) = ofNat K 4 * S * (x * x) := by
        calc ofNat K 2 * (x * x) * (ofNat K 2 * S) = (ofNat K 2 * ofNat K 2) * S * (x * x) := by ac_rfl
          _ = ofNat K 4 * S * (x * x) := by rw [h22]
      have n3 : ofNat K 2 * (x * x) * (ofNat K 2 * t) = ofNat K 4 * t * (x * x) := by
        calc ofNat K 2 * (x * x) * (ofNat K 2 * t) = (ofNat K 2 * ofNat K 2) * t * (x * x) := by ac_rfl
          _ = ofNat K 4 * t * (x * x) := by rw [h22]
      have n4 : ofNat K 2 * x * (ofNat K 2 * x) = ofNat K 4 * (x * x) := by
        calc ofNat K 2 * x * (ofNat K 2 * x) = (ofNat K 2 * ofNat K 2) * (x * x) := by ac_rfl
          _ = ofNat K 4 * (x * x) := by rw [h22]
      have n5 : ofNat K 2 * (t * x) * (ofNat K 2 * x) = ofNat K 4 * t * (x * x) := by
        calc ofNat K 2 * (t * x) * (ofNat K 2 * x) = (ofNat K 2 * ofNat K 2) * t * (x * x) := by ac_rfl
          _ = ofNat K 4 * t * (x * x) := by rw [h22]
      have n6 : ofNat K 2 * x * (ofNat K 2 * S) = ofNat K 4 * S * x := by
        calc ofNat K 2 * x * (ofNat K 2 * S) = (ofNat K 2 * ofNat K 2) * S * x := by ac_rfl
          _ = ofNat K 4 * S * x := by rw [h22]
      have n7 : ofNat K 2 * (t * x) * (ofNat K 2 * S) = ofNat K 4 * S * t * x := by
        calc ofNat K 2 * (t * x) * (ofNat K 2 * S) = (ofNat K 2 * ofNat K 2) * S * t * x := by ac_rfl
          _ = ofNat K 4 * S * t * x := by rw [h22]
      have n8 : ofNat K 2 * x * (ofNat K 2 * t) = ofNat K 4 * t * x := by
        calc ofNat K 2 * x * (ofNat K 2 * t) = (ofNat K 2 * ofNat K 2) * t * x := by ac_rfl
          _ = ofNat K 4 * t * x := by rw [h22]
      have n9 : ofNat K 2 * (t * x) * (ofNat K 2 * t) = ofNat K 4 * (t * t) * x := by
        calc ofNat K 2 * (t * x) * (ofNat K 2 * t) = (ofNat K 2 * ofNat K 2) * (t * t) * x := by ac_rfl
          _ = ofNat K 4 * (t * t) * x := by rw [h22]
      have n10 : ofNat K 2 * t * (ofNat K 2 * x) = ofNat K 4 * t * x := by
        calc ofNat K 2 * t * (ofNat K 2 * x) = (ofNat K 2 * ofNat K 2) * t * x := by ac_rfl
          _ = ofNat K 4 * t * x := by rw [h22]
      have n11 : ofNat K 2 * t * (ofNat K 2 * S) = ofNat K 4 * S * t := by
        calc ofNat K 2 * t * (ofNat K 2 * S) = (ofNat K 2 * ofNat K 2) * S * t := by ac_rfl
          _ = ofNat K 4 * S * t := by rw [h22]
      have n12 : ofNat K 2 * t * (ofNat K 2 * t) = ofNat K 4 * (t * t) := by
        calc ofNat K 2 * t * (ofNat K 2 * t) = (ofNat K 2 * ofNat K 2) * (t * t) := by ac_rfl
          _ = ofNat K 4 * (t * t) := by rw [h22]
      rw [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
      have h2m4 : ofNat K 2 * (x * x) + -(ofNat K 4 * (x * x)) = -(ofNat K 2 * (x * x)) := by
        rw [← h2plus2, right_distrib, neg_add, ← OrderedField.add_assoc, add_neg_cancel', zero_add']
      calc _ = (ofNat K 4 * (x * x * x) +
             ((ofNat K 2 * (x * x) + -(ofNat K 4 * (x * x))) + -(ofNat K 4 * S * (x * x))) +
             (-(ofNat K 4 * (t * t) * x) + -(ofNat K 2 * (t * x)) + ofNat K 4 * S * x +
              ofNat K 4 * S * t * x + -(ofNat K 2 * x)) +
             (ofNat K 2 * t + ofNat K 4 * (t * t) + -(ofNat K 4 * S * t))) +
            (ofNat K 4 * t * (x * x) + -(ofNat K 4 * t * (x * x))) +
            (ofNat K 4 * t * x + -(ofNat K 4 * t * x)) := by ac_rfl
        _ = ofNat K 4 * (x * x * x) +
            (-(ofNat K 2 * (x * x)) + -(ofNat K 4 * S * (x * x))) +
            (-(ofNat K 4 * (t * t) * x) + -(ofNat K 2 * (t * x)) + ofNat K 4 * S * x +
             ofNat K 4 * S * t * x + -(ofNat K 2 * x)) +
            (ofNat K 2 * t + ofNat K 4 * (t * t) + -(ofNat K 4 * S * t)) := by
            rw [h2m4, add_neg_cancel', add_neg_cancel', add_zero, add_zero]
        _ = _ := by ac_rfl
    rw [hP1, hP2, hP3]
    -- Now cancel x³, x², x¹ cleanly and compare constant terms to -Qpoly t S!
    have h4S : ofNat K 4 * S = ofNat K 2 * S + ofNat K 2 * S := by
      rw [← h2plus2, right_distrib]
    have hx_coeff : (-(ofNat K 4 * (t * t)) + -(ofNat K 2 * t) + ofNat K 2 * S) +
        -(ofNat K 2 + -(ofNat K 2 * S) + -(ofNat K 4 * S * t)) +
        -(-(ofNat K 4 * (t * t)) + -(ofNat K 2 * t) + ofNat K 4 * S + ofNat K 4 * S * t + -(ofNat K 2)) = 0 := by
      simp only [neg_add, neg_neg]
      rw [h4S, neg_add]
      calc _ = (ofNat K 4 * (t * t) + -(ofNat K 4 * (t * t))) +
            (ofNat K 2 * t + -(ofNat K 2 * t)) +
            (ofNat K 2 * S + -(ofNat K 2 * S)) +
            (ofNat K 2 * S + -(ofNat K 2 * S)) +
            ((ofNat K 2 * S + ofNat K 2 * S) * t + -((ofNat K 2 * S + ofNat K 2 * S) * t)) +
            (ofNat K 2 + -ofNat K 2) := by ac_rfl
        _ = 0 := by simp only [add_neg_cancel', add_zero]
    have hconst : (ofNat K 4 * S * (t * t) + ofNat K 2 * S * t) +
        -(-1 + S + ofNat K 2 * S * t) +
        -(ofNat K 2 * t + ofNat K 4 * (t * t) + -(ofNat K 4 * S * t)) = -Qpoly t S := by
      unfold Qpoly
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      have h22st : ofNat K 2 * (ofNat K 2 * S) * t = ofNat K 4 * S * t := by
        calc ofNat K 2 * (ofNat K 2 * S) * t = (ofNat K 2 * ofNat K 2) * S * t := by ac_rfl
          _ = ofNat K 4 * S * t := by rw [h22]
      rw [h22st]
      calc ofNat K 4 * S * (t * t) + ofNat K 2 * S * t + (1 + -S + -(ofNat K 2 * S * t)) +
            (-(ofNat K 2 * t) + -(ofNat K 4 * (t * t)) + ofNat K 4 * S * t)
          = (-(ofNat K 4 * (t * t)) + ofNat K 4 * S * (t * t) +
             (-(ofNat K 2 * t) + ofNat K 4 * S * t) + (1 + -S)) +
            (ofNat K 2 * S * t + -(ofNat K 2 * S * t)) := by ac_rfl
        _ = -(ofNat K 4 * (t * t)) + ofNat K 4 * S * (t * t) +
            (-(ofNat K 2 * t) + ofNat K 4 * S * t) + (1 + -S) := by rw [add_neg_cancel', add_zero]
        _ = _ := by ac_rfl
    have hpoly_sub : ∀ (a3 a2 a1 a0 b1 b0 c3 c2 c1 c0 : K),
        (a3 * (x * x * x) + a2 * (x * x) + a1 * x + a0) -
        (b1 * x + b0) -
        (c3 * (x * x * x) + c2 * (x * x) + c1 * x + c0) =
        (a3 + -c3) * (x * x * x) + (a2 + -c2) * (x * x) + (a1 + -b1 + -c1) * x + (a0 + -b0 + -c0) := by
      intro a3 a2 a1 a0 b1 b0 c3 c2 c1 c0
      simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_add, neg_mul]; ac_rfl
    rw [hpoly_sub, add_neg_cancel', add_neg_cancel', hx_coeff, zero_mul, zero_mul, zero_mul, hconst]
    simp only [zero_add']
  have h1 := congrArg (· / ofNat K 4) hmul4
  rw [mul_div_cancel h4_ne] at h1
  rw [h1, div_eq_mul_inv, div_eq_mul_inv, neg_mul]

/-- **Proposition 2.1(2) Exact Spectrum of `A*(S)`**:
When `Q(t, S) = 0`, `a² = (1 - S(1 + 2t))/4`, `b² = t(t + 1/2)`,
`det(x I₅ - A*(S)) = (x - 1)(x - t)²(x - (S - 1/2 - t))(x + 1/2 + t)`. -/
theorem A_star_spectrum_exact {x S t a b : K}
    (hroot : Qpoly t S = 0)
    (ha : a * a = (1 - S * (1 + ofNat K 2 * t)) / ofNat K 4)
    (hb : b * b = t * (t + 1 / ofNat K 2)) :
    det5 (charMat5 x (A_star S a b)) =
      (x - 1) * ((x - t) * (x - t)) * (x - (S - 1 / ofNat K 2 - t)) * (x + 1 / ofNat K 2 + t) := by
  have h := A_star_charpoly_identity x S t a b ha hb
  rw [hroot, mul_zero] at h
  have h1 := congrArg (· + (x - 1) * ((x - t) * (x - t)) * (x - (S - 1 / ofNat K 2 - t)) * (x + 1 / ofNat K 2 + t)) h
  rwa [sub_add_cancel, zero_add'] at h1

/-- **Proposition 2.1(2) Exact Eigenvalue Ordering**:
For `0 ≤ S < 1/2`, `0 < t`, `Q(t, S) = 0`:
`-1 < -(1/2) - t ≤ S - 1/2 - t < t < 1` (confirming `λ₁ = 1`, `λ₂ = λ₃ = t*(S)`). -/
theorem A_star_eigenvalue_order {S t : K} (hS0 : 0 ≤ S) (hS2 : ofNat K 2 * S < 1)
    (ht0 : 0 < t) (hroot : Qpoly t S = 0) :
    -(1 : K) < -(1 / ofNat K 2) - t ∧
    -(1 / ofNat K 2) - t ≤ S - 1 / ofNat K 2 - t ∧
    S - 1 / ofNat K 2 - t < t ∧
    t < 1 := by
  have hb := prop_extremal_bounds hS0 hS2 ht0 hroot
  have hhalf_lt1 : (1 / ofNat K 2 : K) < 1 := by
    rw [div_lt_iff (ofNat_pos (by omega)), one_mul', ← ofNat_one]
    exact ofNat_lt_ofNat (by omega)
  have ht_lt1 : t < 1 := lt_trans hb.2.1 hhalf_lt1
  have h1 : -(1 : K) < -(1 / ofNat K 2) - t := by
    have hsum : 1 / ofNat K 2 + t < 1 := by
      have h := OrderedField.add_lt_add_left (1 / ofNat K 2) hb.2.1
      have hhh : (1 / ofNat K 2 : K) + 1 / ofNat K 2 = 1 := by
        rw [← add_div]
        have : (1 : K) + 1 = ofNat K 2 := by rw [← ofNat_one, ← ofNat_add]
        rw [this, div_self (ofNat_ne_zero (by omega))]
      rwa [hhh] at h
    have hneg := neg_lt_neg hsum
    rwa [neg_add, ← OrderedField.sub_eq_add_neg] at hneg
  have h2 : -(1 / ofNat K 2) - t ≤ S - 1 / ofNat K 2 - t := by
    have h := add_le_add_right (-(1 / ofNat K 2) - t) hS0
    rw [zero_add'] at h
    have hR : S + (-(1 / ofNat K 2) - t) = S - 1 / ofNat K 2 - t := by
      simp only [OrderedField.sub_eq_add_neg]; ac_rfl
    rwa [hR] at h
  have h3 : S - 1 / ofNat K 2 - t < t := by
    have hS_lt_t := hb.1
    have hlt1 : S - 1 / ofNat K 2 < S := by
      have h := OrderedField.add_lt_add_left S (neg_lt_zero (div_pos zero_lt_one (ofNat_pos (K := K) (n := 2) (by omega))))
      rwa [add_zero, ← OrderedField.sub_eq_add_neg] at h
    have hlt2 : S - 1 / ofNat K 2 - t < S - 1 / ofNat K 2 := by
      have h := OrderedField.add_lt_add_left (S - 1 / ofNat K 2) (neg_lt_zero ht0)
      rwa [add_zero, ← OrderedField.sub_eq_add_neg] at h
    exact lt_trans hlt2 (lt_trans hlt1 hS_lt_t)
  exact ⟨h1, h2, h3, ht_lt1⟩

end ExtremalFamily

end Sniep5SharpBound
