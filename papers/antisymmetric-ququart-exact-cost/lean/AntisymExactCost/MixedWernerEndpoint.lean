import AntisymExactCost.RatBasic
import AntisymExactCost.MinimumCostLocus

/-!
# Linear Stability of the Antisymmetric Werner Entanglement-Cost Endpoint (v1.5.0)

This module formalizes the core algebraic, quartic-plateau, sharpness, obstruction,
spectral-domination, and complex-interpolation exponent theorems of
*Linear stability of the antisymmetric Werner entanglement-cost endpoint*
(`papers/antisymmetric-ququart-exact-cost/mixed-werner-endpoint/mixed-werner-endpoint.tex`,
v1.5.0):

1. **Exact plateau radius `r_d = 1 / (32 (C_d + 1))` & uniform quartic bounds (Theorem 1)**:
   - Radical coefficient bounds (for any `s2 > 0, s2² = 2` and `s4 > 0, s4² = s2`):
     `9 s2 < 13` (from `2 · 9² = 162 < 169 = 13²`), `6 / s2 < 5` (from `36 < 50`),
     `2 / s4 < 2`, hence `9 s2 C + 6/√2 + 2/2^{1/4} + 1 < 13 C + 8`.
   - Young's inequality: `4 a³ b L s_δ ≤ a⁴ s_δ² + 4 L² a² b²`.
   - Exact plateau inequality for ALL `d ≥ 2`, `0 ≤ r ≤ r_d`, `0 ≤ s ≤ 1`:
     `r (13 C_d + 8) < 1/2` and `(1 - s)² / 2 + r s (13 C_d + 8) ≤ 1/2`,
     assembling Theorem 1 (`exact_norm_plateau_bound`).
2. **Standalone `B_{1/3}` sharpness & optimal `Θ(1/d)` dimensional order (§2)**:
   - Single-site `B_{1/3}` identity: `(2 - u)² - (2 - u²) = 2 (1 - u)² ≥ 0`, yielding
     `2 Tr(ρ_{Z,A}²) ≤ (2 + f)²` for all `λ ∈ [0, 1]`.
   - Sharpness of `r = 1/3`: for any `r > 1/3`, `(2 - u²) > (1 + ((1/r - 1)/2)(1 - u))²`
     whenever `u < 1` is sufficiently close to `1`.
   - Two-site obstruction (`rs ≥ 1 / (d + 1)`):
     exact threshold `x_-² + (1 / (d + 1)) x_+² = 1/2` for all `d ≥ 2` where
     `x_±² = (d ± 1)/(2 d)`, nonvanishing residual swap coefficient `rs - 1 ≠ 0`,
     strong-multiplicativity failure against `B_{1/3}` for `r ≥ 3 / (d + 1)`.
3. **Spectral test domination & complex interpolation exponents (§3)**:
   - Exact spectral test domination orientation: for `0 < r < 1`,
     `r^count / r^threshold ≥ 1 ↔ count ≤ threshold`.
   - Exact complex interpolation exponents: for `q = 2 / (2 - θ)` (`0 ≤ θ ≤ 1`),
     `1 / (2 q) = (1 - θ)/2 + θ/4` and `2 / q - 2 = -θ` (simple-wedge equality).
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingMixedWernerEndpoint {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section MixedWernerCore

variable {K : Type} [OrderedField K]

/-! ### 1. Plateau Radius `r_d = 1 / (32 (C_d + 1))` & Exact Norm Plateau (Theorem 1) -/

/-- Exact plateau radius `r_d = 1 / (32 (C_d + 1))` in Theorem 1 (v1.5.0). -/
def plateauRadius (d : Nat) : K :=
  (1 : K) / ofNat K (32 * (slaterConst d + 1))

theorem plateauRadius_pos (d : Nat) : (0 : K) < plateauRadius (K := K) d := by
  unfold plateauRadius
  exact div_pos zero_lt_one (ofNat_pos (by omega : 0 < 32 * (slaterConst d + 1)))

theorem plateauRadius_lt_one (d : Nat) : plateauRadius (K := K) d < (1 : K) := by
  unfold plateauRadius
  have hden : (0 : K) < ofNat K (32 * (slaterConst d + 1)) :=
    ofNat_pos (by omega : 0 < 32 * (slaterConst d + 1))
  rw [div_lt_iff hden, one_mul']
  rw [← ofNat_one]
  exact ofNat_lt_ofNat (by omega : 1 < 32 * (slaterConst d + 1))

theorem plateauRadius_le_one (d : Nat) : plateauRadius (K := K) d ≤ (1 : K) :=
  le_of_lt (plateauRadius_lt_one d)

/-- Exact radical bounds for the quartic expansion constants (Theorem 1):
Given `s2 > 0` with `s2² = 2` (so `s2 = √2`) and `s4 > 0` with `s4² = s2` (so `s4 = 2^{1/4}`):
1. `9 s2 < 13` (from `2 · 9² = 162 < 169 = 13²`),
2. `6 / s2 < 5` (from `36 < 50`),
3. `2 / s4 < 2` (from `1 < s4`),
4. For any `C ≥ 0`, `9 s2 C + 6 / s2 + 2 / s4 + 1 < 13 C + 8`. -/
theorem quartic_radical_coeff_bounds {s2 s4 C : K}
    (hs2_pos : (0 : K) < s2) (hs2_sq : s2 * s2 = ofNat K 2)
    (hs4_pos : (0 : K) < s4) (hs4_sq : s4 * s4 = s2)
    (hC_nn : (0 : K) ≤ C) :
    ofNat K 9 * s2 < ofNat K 13 ∧
    ofNat K 6 / s2 < ofNat K 5 ∧
    ofNat K 2 / s4 < ofNat K 2 ∧
    ofNat K 9 * s2 * C + ofNat K 6 / s2 + ofNat K 2 / s4 + (1 : K) <
      ofNat K 13 * C + ofNat K 8 := by
  have h9s2 : ofNat K 9 * s2 < ofNat K 13 := by
    exact Classical.byContradiction fun hge => by
      have hle : ofNat K 13 ≤ ofNat K 9 * s2 := by
        cases le_total (ofNat K 13) (ofNat K 9 * s2) with
        | inl h => exact h
        | inr h =>
          exfalso
          exact hge ((lt_iff_le_not_le _ _).mpr ⟨h, fun h' => hge (by
            exfalso
            have heq : ofNat K 9 * s2 = ofNat K 13 := le_antisymm h h'
            have hsq : (ofNat K 9 * s2) * (ofNat K 9 * s2) = ofNat K 13 * ofNat K 13 := by rw [heq]
            have hl : (ofNat K 9 * s2) * (ofNat K 9 * s2) = ofNat K 162 := by
              have : (ofNat K 9 * s2) * (ofNat K 9 * s2) = (ofNat K 9 * ofNat K 9) * (s2 * s2) := by grind
              rw [this, hs2_sq, ← ofNat_mul, ← ofNat_mul]
            have hr : ofNat K 13 * ofNat K 13 = ofNat K 169 := by rw [← ofNat_mul]
            rw [hl, hr] at hsq
            exact ne_of_lt (ofNat_lt_ofNat (K := K) (by decide : 162 < 169)) hsq)⟩)
      have hsq := of_mul_le_mul hle hle (ofNat_nonneg 13) (of_mul_nonneg (ofNat_nonneg 9) (le_of_lt hs2_pos))
      have hl : ofNat K 13 * ofNat K 13 = ofNat K 169 := by rw [← ofNat_mul]
      have hr : (ofNat K 9 * s2) * (ofNat K 9 * s2) = ofNat K 162 := by
        have : (ofNat K 9 * s2) * (ofNat K 9 * s2) = (ofNat K 9 * ofNat K 9) * (s2 * s2) := by grind
        rw [this, hs2_sq, ← ofNat_mul, ← ofNat_mul]
      rw [hl, hr] at hsq
      exact not_le_of_lt (ofNat_lt_ofNat (K := K) (by decide : 162 < 169)) hsq
  have h6s2 : ofNat K 6 / s2 < ofNat K 5 := by
    rw [div_lt_iff hs2_pos]
    exact Classical.byContradiction fun hge => by
      have hle : ofNat K 5 * s2 ≤ ofNat K 6 := by
        cases le_total (ofNat K 5 * s2) (ofNat K 6) with
        | inl h => exact h
        | inr h =>
          exact absurd ((lt_iff_le_not_le _ _).mpr ⟨h, fun h' => by
            have heq : ofNat K 5 * s2 = ofNat K 6 := le_antisymm h' h
            have hsq : (ofNat K 5 * s2) * (ofNat K 5 * s2) = ofNat K 6 * ofNat K 6 := by rw [heq]
            have hl : (ofNat K 5 * s2) * (ofNat K 5 * s2) = ofNat K 50 := by
              have : (ofNat K 5 * s2) * (ofNat K 5 * s2) = (ofNat K 5 * ofNat K 5) * (s2 * s2) := by grind
              rw [this, hs2_sq, ← ofNat_mul, ← ofNat_mul]
            have hr : ofNat K 6 * ofNat K 6 = ofNat K 36 := by rw [← ofNat_mul]
            rw [hl, hr] at hsq
            exact ne_of_gt (ofNat_lt_ofNat (K := K) (by decide : 36 < 50)) hsq⟩) hge
      have hsq := of_mul_le_mul hle hle (of_mul_nonneg (ofNat_nonneg 5) (le_of_lt hs2_pos)) (ofNat_nonneg 6)
      have hl : (ofNat K 5 * s2) * (ofNat K 5 * s2) = ofNat K 50 := by
        have : (ofNat K 5 * s2) * (ofNat K 5 * s2) = (ofNat K 5 * ofNat K 5) * (s2 * s2) := by grind
        rw [this, hs2_sq, ← ofNat_mul, ← ofNat_mul]
      have hr : ofNat K 6 * ofNat K 6 = ofNat K 36 := by rw [← ofNat_mul]
      rw [hl, hr] at hsq
      exact not_le_of_lt (ofNat_lt_ofNat (K := K) (by decide : 36 < 50)) hsq
  have hs4_gt1 : (1 : K) < s4 := by
    exact Classical.byContradiction fun hle => by
      have hs4_le1 : s4 ≤ (1 : K) := by
        cases le_total s4 (1 : K) with
        | inl h => exact h
        | inr h =>
          exact absurd ((lt_iff_le_not_le _ _).mpr ⟨h, fun h' => by
            have heq : s4 = (1 : K) := le_antisymm h' h
            have hs2_1 : s2 = (1 : K) := by rw [← hs4_sq, heq, mul_one]
            have h2_1 : ofNat K 2 = (1 : K) := by rw [← hs2_sq, hs2_1, mul_one]
            rw [← ofNat_one] at h2_1
            exact ne_of_gt (ofNat_lt_ofNat (K := K) (by decide : 1 < 2)) h2_1⟩) hle
      have hs2_le1 : s2 ≤ (1 : K) := by
        rw [← hs4_sq]
        have h := of_mul_le_mul hs4_le1 hs4_le1 (le_of_lt hs4_pos) zero_le_one
        rwa [mul_one] at h
      have h2_le1 : ofNat K 2 ≤ (1 : K) := by
        rw [← hs2_sq]
        have h := of_mul_le_mul hs2_le1 hs2_le1 (le_of_lt hs2_pos) zero_le_one
        rwa [mul_one] at h
      rw [← ofNat_one] at h2_le1
      exact not_le_of_lt (ofNat_lt_ofNat (K := K) (by decide : 1 < 2)) h2_le1
  have h2s4 : ofNat K 2 / s4 < ofNat K 2 := by
    rw [div_lt_iff hs4_pos]
    have h := mul_lt_mul_of_pos_left hs4_gt1 (ofNat_pos (by decide : 0 < 2))
    rwa [mul_one] at h
  refine ⟨h9s2, h6s2, h2s4, ?_⟩
  have hC_term : ofNat K 9 * s2 * C ≤ ofNat K 13 * C :=
    mul_le_mul_of_nonneg_right (le_of_lt h9s2) hC_nn
  have h8eq : ofNat K 8 = ofNat K 5 + ofNat K 2 + (1 : K) := by
    rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
  have hsum1 : ofNat K 9 * s2 * C + ofNat K 6 / s2 < ofNat K 13 * C + ofNat K 5 :=
    lt_of_le_of_lt (add_le_add_right (ofNat K 6 / s2) hC_term) (add_lt_add_left (ofNat K 13 * C) h6s2)
  have hsum2 : ofNat K 9 * s2 * C + ofNat K 6 / s2 + ofNat K 2 / s4 <
      ofNat K 13 * C + ofNat K 5 + ofNat K 2 :=
    lt_trans (add_lt_add_right (ofNat K 2 / s4) hsum1) (add_lt_add_left (ofNat K 13 * C + ofNat K 5) h2s4)
  have hsum3 := add_lt_add_right (1 : K) hsum2
  have hr : ofNat K 13 * C + ofNat K 5 + ofNat K 2 + (1 : K) = ofNat K 13 * C + ofNat K 8 := by
    rw [h8eq]; grind
  rwa [hr] at hsum3

/-- Exact Young's inequality for the quartic cross term (Theorem 1):
`4 a³ b L s_δ ≤ a⁴ s_δ² + 4 L² a² b²`. -/
theorem quartic_young_ineq (a b L sDelta : K) :
    ofNat K 4 * (a * a * a) * b * L * sDelta ≤
      (a * a * a * a) * (sDelta * sDelta) + ofNat K 4 * (L * L) * (a * a) * (b * b) := by
  have hsq : (0 : K) ≤ (a * a * sDelta - ofNat K 2 * L * a * b) *
      (a * a * sDelta - ofNat K 2 * L * a * b) := sq_nonneg _
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have hdiff : ((a * a * a * a) * (sDelta * sDelta) + ofNat K 4 * (L * L) * (a * a) * (b * b)) -
      ofNat K 4 * (a * a * a) * b * L * sDelta =
      (a * a * sDelta - ofNat K 2 * L * a * b) * (a * a * sDelta - ofNat K 2 * L * a * b) := by
    rw [h4eq, h2eq]; grind
  exact (sub_nonneg).mp (by rw [hdiff]; exact hsq)

/-- Exact plateau constant bound for ALL `d ≥ 2`, `0 ≤ r ≤ r_d`, `0 ≤ s ≤ 1`:
1. `r · (13 C_d + 8) < 1 / 2`,
2. `(1 - s)² / 2 + r s (13 C_d + 8) ≤ 1 / 2`. -/
theorem plateau_weight_bound {d : Nat} {r s : K}
    (hr_le : r ≤ plateauRadius (K := K) d)
    (hs_nn : (0 : K) ≤ s) (hs_le : s ≤ (1 : K)) :
    r * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) < (1 : K) / ofNat K 2 ∧
    ((1 : K) - s) * ((1 : K) - s) / ofNat K 2 +
      r * s * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) ≤ (1 : K) / ofNat K 2 := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hcoeff_nn : (0 : K) ≤ ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8 :=
    of_add_nonneg (of_mul_nonneg (ofNat_nonneg 13) (ofNat_nonneg _)) (ofNat_nonneg 8)
  have hr_lt : r * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) < (1 : K) / ofNat K 2 := by
    have h1 := mul_le_mul_of_nonneg_right hr_le hcoeff_nn
    have h2 : plateauRadius (K := K) d * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) <
        (1 : K) / ofNat K 2 := by
      unfold plateauRadius
      have hden : (0 : K) < ofNat K (32 * (slaterConst d + 1)) :=
        ofNat_pos (by omega : 0 < 32 * (slaterConst d + 1))
      rw [div_mul_eq_mul_div, one_mul', of_div_lt_div_iff hden h2pos, one_mul']
      have hl : (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) * ofNat K 2 =
          ofNat K (26 * slaterConst d + 16) := by
        rw [right_distrib, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
        congr 1; omega
      rw [hl]
      exact ofNat_lt_ofNat (by omega : 26 * slaterConst d + 16 < 32 * (slaterConst d + 1))
    exact lt_of_le_of_lt h1 h2
  refine ⟨hr_lt, ?_⟩
  have hterm : r * s * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) ≤ s / ofNat K 2 := by
    have heq : r * s * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) =
        s * (r * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8)) := by grind
    rw [heq]
    have h := mul_le_mul_of_nonneg_left (le_of_lt hr_lt) hs_nn
    rwa [mul_div_assoc, mul_one] at h
  have hsum := add_le_add_left (((1 : K) - s) * ((1 : K) - s) / ofNat K 2) hterm
  have hquad : ((1 : K) - s) * ((1 : K) - s) / ofNat K 2 + s / ofNat K 2 ≤ (1 : K) / ofNat K 2 := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ h2pos
    have hdiff : (1 : K) - (((1 : K) - s) * ((1 : K) - s) + s) = s * ((1 : K) - s) := by grind
    exact (sub_nonneg).mp (by rw [hdiff]; exact of_mul_nonneg hs_nn (sub_nonneg.mpr hs_le))
  exact le_trans hsum hquad

/-- **Theorem 1 (Exact norm plateau assembly)**:
For any `d ≥ 2`, `0 ≤ r ≤ r_d`, `0 ≤ s ≤ 1`, `a, b, L, s_δ, s2, s4 ≥ 0` with
`a² = 1 - s`, `b² = r s`, `s2² = 2`, `s4² = s2`, `4 L² = 9 s2 C_d`, and quartic bound
`Q ≤ a⁴ (1/2 - s_δ²) + 4 a³ b L s_δ + 6 a² b² / s2 + 4 a b³ / s4 + b⁴`,
we obtain `Q ≤ 1 / 2`. -/
theorem exact_norm_plateau_bound {d : Nat} {r s a b L sDelta s2 s4 Q : K}
    (hr_nn : (0 : K) ≤ r) (hr_le : r ≤ plateauRadius (K := K) d)
    (hs_nn : (0 : K) ≤ s) (hs_le : s ≤ (1 : K))
    (ha_sq : a * a = (1 : K) - s) (hb_sq : b * b = r * s)
    (hs2_pos : (0 : K) < s2) (hs2_sq : s2 * s2 = ofNat K 2)
    (hs4_pos : (0 : K) < s4) (hs4_sq : s4 * s4 = s2)
    (h4L2 : ofNat K 4 * (L * L) = ofNat K 9 * s2 * ofNat K (slaterConst d))
    (hQ : Q ≤ (a * a * a * a) * ((1 : K) / ofNat K 2 - sDelta * sDelta) +
        ofNat K 4 * (a * a * a) * b * L * sDelta +
        ofNat K 6 * (a * a) * (b * b) / s2 +
        ofNat K 4 * a * (b * b * b) / s4 +
        b * b * b * b) :
    Q ≤ (1 : K) / ofNat K 2 := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have hr_le1 : r ≤ (1 : K) := le_trans hr_le (plateauRadius_le_one d)
  have hyoung := quartic_young_ineq a b L sDelta
  have hstep1 : Q ≤ (a * a * a * a) / ofNat K 2 +
      ofNat K 4 * (L * L) * (a * a) * (b * b) +
      ofNat K 6 * (a * a) * (b * b) / s2 +
      ofNat K 4 * a * (b * b * b) / s4 +
      b * b * b * b := by
    have hcancel : (a * a * a * a) * ((1 : K) / ofNat K 2 - sDelta * sDelta) +
        ((a * a * a * a) * (sDelta * sDelta) + ofNat K 4 * (L * L) * (a * a) * (b * b)) =
        (a * a * a * a) / ofNat K 2 + ofNat K 4 * (L * L) * (a * a) * (b * b) := by
      rw [mul_sub, mul_div_assoc, mul_one]; grind
    have h1 := add_le_add_left ((a * a * a * a) * ((1 : K) / ofNat K 2 - sDelta * sDelta)) hyoung
    rw [hcancel] at h1
    have h2 := add_le_add_right (ofNat K 6 * (a * a) * (b * b) / s2) h1
    have h3 := add_le_add_right (ofNat K 4 * a * (b * b * b) / s4) h2
    have h4 := add_le_add_right (b * b * b * b) h3
    exact le_trans hQ h4
  have ha2_le1 : a * a ≤ (1 : K) := by
    rw [ha_sq]
    have h := of_sub_le_sub_left (1 : K) hs_nn
    rwa [sub_zero] at h
  have ha2b2_le : (a * a) * (b * b) ≤ r * s := by
    rw [← hb_sq]
    have h := mul_le_mul_of_nonneg_right ha2_le1 (sq_nonneg b)
    rwa [one_mul'] at h
  have hab_le_half : a * b ≤ (1 : K) / ofNat K 2 := by
    have hsq : (a * b) * (a * b) ≤ ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) := by
      have hl : (a * b) * (a * b) = (a * a) * (b * b) := by grind
      rw [hl, ha_sq, hb_sq]
      have h1 : ((1 : K) - s) * (r * s) ≤ ((1 : K) - s) * s := by
        have h := mul_le_mul_of_nonneg_right hr_le1 hs_nn
        rw [one_mul'] at h
        exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs_le)
      have h2 : ((1 : K) - s) * s ≤ ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) := by
        have h4 : (0 : K) ≤ ((1 : K) - ofNat K 2 * s) * ((1 : K) - ofNat K 2 * s) := sq_nonneg _
        have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
        apply of_le_of_mul_le_mul_left (mul_pos h2pos h2pos)
        have hr : ofNat K 2 * ofNat K 2 * (((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2)) = (1 : K) := by
          have : ofNat K 2 * ofNat K 2 * (((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2)) =
              (ofNat K 2 * ((1 : K) / ofNat K 2)) * (ofNat K 2 * ((1 : K) / ofNat K 2)) := by grind
          rw [this, of_mul_div_cancel_left h2ne, mul_one]
        rw [hr]
        have hdiff : (1 : K) - ofNat K 2 * ofNat K 2 * (((1 : K) - s) * s) =
            ((1 : K) - ofNat K 2 * s) * ((1 : K) - ofNat K 2 * s) := by
          rw [h2eq]; grind
        exact (sub_nonneg).mp (by rw [hdiff]; exact h4)
      exact le_trans h1 h2
    exact Classical.byContradiction fun hlt => by
      have hgt : (1 : K) / ofNat K 2 < a * b := lt_of_not_le hlt
      have hhalf_pos : (0 : K) < (1 : K) / ofNat K 2 := div_pos zero_lt_one h2pos
      have h1 := mul_lt_mul_of_pos_left hgt hhalf_pos
      have h2 := mul_lt_mul_of_pos_right hgt (lt_trans hhalf_pos hgt)
      exact not_le_of_lt (lt_trans h1 h2) hsq
  have h4ab3_le : ofNat K 4 * a * (b * b * b) ≤ ofNat K 2 * (r * s) := by
    have heq : ofNat K 4 * a * (b * b * b) = ofNat K 4 * (a * b) * (b * b) := by grind
    rw [heq, hb_sq]
    have h4half : ofNat K 4 * (a * b) ≤ ofNat K 2 := by
      have h := mul_le_mul_of_nonneg_left hab_le_half (ofNat_nonneg 4)
      have h42 : ofNat K 4 * ((1 : K) / ofNat K 2) = ofNat K 2 := by
        rw [mul_div_assoc, mul_one]; exact (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
      rwa [h42] at h
    exact mul_le_mul_of_nonneg_right h4half (of_mul_nonneg hr_nn hs_nn)
  have hb4_le : b * b * b * b ≤ r * s := by
    have heq : b * b * b * b = (b * b) * (b * b) := by grind
    rw [heq, hb_sq]
    have hrs_le1 : r * s ≤ (1 : K) := by
      have h := of_mul_le_mul hr_le1 hs_le hs_nn zero_le_one
      rwa [mul_one] at h
    have h := mul_le_mul_of_nonneg_right hrs_le1 (of_mul_nonneg hr_nn hs_nn)
    rwa [one_mul'] at h
  have hrad := (quartic_radical_coeff_bounds hs2_pos hs2_sq hs4_pos hs4_sq
    (ofNat_nonneg (K := K) (slaterConst d))).2.2.2
  have ht1 : ofNat K 4 * (L * L) * (a * a) * (b * b) ≤ ofNat K 9 * s2 * ofNat K (slaterConst d) * (r * s) := by
    have heq : ofNat K 4 * (L * L) * (a * a) * (b * b) =
        (ofNat K 4 * (L * L)) * ((a * a) * (b * b)) := by grind
    rw [heq, h4L2]
    exact mul_le_mul_of_nonneg_left ha2b2_le
      (of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 9) (le_of_lt hs2_pos)) (ofNat_nonneg _))
  have ht2 : ofNat K 6 * (a * a) * (b * b) / s2 ≤ (ofNat K 6 / s2) * (r * s) := by
    have heq : ofNat K 6 * (a * a) * (b * b) / s2 = (ofNat K 6 / s2) * ((a * a) * (b * b)) := by
      rw [div_mul_eq_mul_div, mul_assoc]
    rw [heq]
    exact mul_le_mul_of_nonneg_left ha2b2_le (div_nonneg (ofNat_nonneg 6) hs2_pos)
  have ht3 : ofNat K 4 * a * (b * b * b) / s4 ≤ (ofNat K 2 / s4) * (r * s) := by
    have h := div_le_div_of_nonneg_right h4ab3_le hs4_pos
    rw [div_mul_eq_mul_div]
    exact h
  have htail : ofNat K 4 * (L * L) * (a * a) * (b * b) +
      ofNat K 6 * (a * a) * (b * b) / s2 +
      ofNat K 4 * a * (b * b * b) / s4 +
      b * b * b * b ≤
      r * s * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) := by
    have hsum := add_le_add (add_le_add (add_le_add ht1 ht2) ht3) hb4_le
    have hfac : ofNat K 9 * s2 * ofNat K (slaterConst d) * (r * s) +
        (ofNat K 6 / s2) * (r * s) + (ofNat K 2 / s4) * (r * s) + r * s =
        (ofNat K 9 * s2 * ofNat K (slaterConst d) + ofNat K 6 / s2 + ofNat K 2 / s4 + (1 : K)) * (r * s) := by
      grind
    rw [hfac] at hsum
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hrad) (of_mul_nonneg hr_nn hs_nn)
    have hcomm : (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) * (r * s) =
        r * s * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) := by grind
    rw [hcomm] at hmul
    exact le_trans hsum hmul
  have ha4 : a * a * a * a = ((1 : K) - s) * ((1 : K) - s) := by
    have : a * a * a * a = (a * a) * (a * a) := by grind
    rw [this, ha_sq]
  have hmid : Q ≤ ((1 : K) - s) * ((1 : K) - s) / ofNat K 2 +
      r * s * (ofNat K 13 * ofNat K (slaterConst d) + ofNat K 8) := by
    have h1 : (a * a * a * a) / ofNat K 2 +
        ofNat K 4 * (L * L) * (a * a) * (b * b) +
        ofNat K 6 * (a * a) * (b * b) / s2 +
        ofNat K 4 * a * (b * b * b) / s4 +
        b * b * b * b =
        ((1 : K) - s) * ((1 : K) - s) / ofNat K 2 +
        (ofNat K 4 * (L * L) * (a * a) * (b * b) +
          ofNat K 6 * (a * a) * (b * b) / s2 +
          ofNat K 4 * a * (b * b * b) / s4 +
          b * b * b * b) := by rw [ha4]; grind
    rw [h1] at hstep1
    exact le_trans hstep1 (add_le_add_left _ htail)
  exact le_trans hmid (plateau_weight_bound hr_le hs_nn hs_le).2

/-! ### 2. Standalone `B_{1/3}` Sharpness & Optimal `Θ(1/d)` Dimensional Order (§2) -/

/-- **Standalone `B_{1/3}` quartic identity (§2)**:
`(2 - u)² - (2 - u²) = 2 (1 - u)² ≥ 0`, hence `2 - u² ≤ (2 - u)²`. -/
theorem standalone_B_third_identity (u : K) :
    (ofNat K 2 - u) * (ofNat K 2 - u) - (ofNat K 2 - u * u) =
      ofNat K 2 * ((1 : K) - u) * ((1 : K) - u) := by
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  rw [h2eq]; grind

/-- **Standalone `B_{1/3}` purity bound (§2)**:
For `λ ∈ [0, 1]` and `u` with `u² = 4 λ (1 - λ)` (so `2 (λ² + (1 - λ)²) = 2 - u²`),
if `f ≥ -u` and `u ≤ 2`, then `2 (λ² + (1 - λ)²) ≤ (2 + f)²`. -/
theorem standalone_B_third_bound {lam u f : K}
    (hu_sq : u * u = ofNat K 4 * lam * ((1 : K) - lam))
    (hu_le : u ≤ ofNat K 2) (hf : -u ≤ f) :
    ofNat K 2 * (lam * lam + ((1 : K) - lam) * ((1 : K) - lam)) ≤
      (ofNat K 2 + f) * (ofNat K 2 + f) := by
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have hpur : ofNat K 2 * (lam * lam + ((1 : K) - lam) * ((1 : K) - lam)) =
      ofNat K 2 - u * u := by
    rw [hu_sq, h4eq, h2eq]; grind
  rw [hpur]
  have h1 : ofNat K 2 - u * u ≤ (ofNat K 2 - u) * (ofNat K 2 - u) := by
    have h := standalone_B_third_identity u
    have hnn : (0 : K) ≤ ofNat K 2 * ((1 : K) - u) * ((1 : K) - u) := by
      have : ofNat K 2 * ((1 : K) - u) * ((1 : K) - u) =
          ofNat K 2 * (((1 : K) - u) * ((1 : K) - u)) := by grind
      rw [this]
      exact of_mul_nonneg (ofNat_nonneg 2) (sq_nonneg _)
    exact (sub_nonneg).mp (by rw [h]; exact hnn)
  have h2 : ofNat K 2 - u ≤ ofNat K 2 + f := by
    have h := add_le_add_left (ofNat K 2) hf
    simpa [sub_eq_add_neg] using h
  have h2_nn : (0 : K) ≤ ofNat K 2 - u := sub_nonneg.mpr hu_le
  have hsq := of_mul_le_mul h2 h2 h2_nn (le_trans h2_nn h2)
  exact le_trans h1 hsq

/-- **Sharpness of `r = 1/3` for a single site (§2)**:
For any `r > 1/3`, set `c = (1 / r - 1) / 2` (so `c < 1`). Whenever `0 < 1 - u` and
`(1 + c²) (1 - u) < 2 (1 - c)`, we have `(1 + c (1 - u))² < 2 - u²`, strictly violating
the `1/2` fourth-power norm bound. -/
theorem standalone_B_third_sharp {r u : K}
    (hu_lt : u < (1 : K))
    (hu_close : ((1 : K) + (((1 : K) / r - (1 : K)) / ofNat K 2) *
        (((1 : K) / r - (1 : K)) / ofNat K 2)) * ((1 : K) - u) <
        ofNat K 2 * ((1 : K) - ((1 : K) / r - (1 : K)) / ofNat K 2)) :
    ((1 : K) + (((1 : K) / r - (1 : K)) / ofNat K 2) * ((1 : K) - u)) *
      ((1 : K) + (((1 : K) / r - (1 : K)) / ofNat K 2) * ((1 : K) - u)) <
      ofNat K 2 - u * u := by
  let c : K := ((1 : K) / r - (1 : K)) / ofNat K 2
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h1mu_pos : (0 : K) < (1 : K) - u := sub_pos.mpr hu_lt
  have hdiff : (ofNat K 2 - u * u) - ((1 : K) + c * ((1 : K) - u)) * ((1 : K) + c * ((1 : K) - u)) =
      ((1 : K) - u) * (ofNat K 2 * ((1 : K) - c) - ((1 : K) + c * c) * ((1 : K) - u)) := by
    rw [h2eq]; grind
  exact (sub_pos).mp (by rw [hdiff]; exact mul_pos h1mu_pos (sub_pos.mpr hu_close))

/-- **Two-site obstruction threshold `rs = 1 / (d + 1)` (§2)**:
With `x_-² = (d - 1)/(2 d)` and `x_+² = (d + 1)/(2 d)`:
1. Exact threshold identity: `x_-² + (1 / (d + 1)) · x_+² = 1 / 2` for every `d ≥ 2`.
2. Nonzero swap residual at equality: `1 / (d + 1) - 1 ≠ 0` for every `d ≥ 2`. -/
theorem two_site_obstruction_threshold {d : Nat} (hd : 2 ≤ d) :
    (ofNat K (d - 1) / (ofNat K 2 * ofNat K d) +
      ((1 : K) / ofNat K (d + 1)) * (ofNat K (d + 1) / (ofNat K 2 * ofNat K d)) =
      (1 : K) / ofNat K 2) ∧
    ((1 : K) / ofNat K (d + 1) - (1 : K) ≠ (0 : K)) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega : 0 < d)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega : 0 < d + 1)
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have hd_ne : ofNat K d ≠ (0 : K) := ne_of_gt hd_pos
  have hdp1_ne : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt hdp1_pos
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h2d_ne : ofNat K 2 * ofNat K d ≠ (0 : K) := mul_ne_zero h2ne hd_ne
  constructor
  · have hcancel : ((1 : K) / ofNat K (d + 1)) * (ofNat K (d + 1) / (ofNat K 2 * ofNat K d)) =
        (1 : K) / (ofNat K 2 * ofNat K d) := by
      rw [div_mul_div _ _ _ _ hdp1_ne h2d_ne, one_mul', div_eq_div_iff (mul_ne_zero hdp1_ne h2d_ne) h2d_ne]
      grind
    rw [hcancel, ← add_div]
    have hdm1 : ofNat K (d - 1) + (1 : K) = ofNat K d := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    rw [hdm1, div_eq_div_iff h2d_ne h2ne, one_mul', mul_comm]
  · intro heq
    have h1 : (1 : K) / ofNat K (d + 1) = (1 : K) := by
      have h := congrArg (· + (1 : K)) heq
      simpa [sub_add_cancel, zero_add'] using h
    have h2 : (1 : K) = ofNat K (d + 1) := by
      have h := (of_div_eq_iff hdp1_ne).mp h1
      rwa [one_mul'] at h
    rw [← ofNat_one] at h2
    exact ne_of_lt (ofNat_lt_ofNat (K := K) (by omega : 1 < d + 1)) h2

/-- Strict violation `(x_-² + rs · x_+²)² + rem > 1/4` whenever `rs ≥ 1 / (d + 1)` and `rem > 0`. -/
theorem two_site_obstruction_strict {d : Nat} (hd : 2 ≤ d) {rs rem : K}
    (hrs : (1 : K) / ofNat K (d + 1) ≤ rs) (hrem : (0 : K) < rem) :
    (1 : K) / ofNat K 4 <
      (ofNat K (d - 1) / (ofNat K 2 * ofNat K d) +
        rs * (ofNat K (d + 1) / (ofNat K 2 * ofNat K d))) *
      (ofNat K (d - 1) / (ofNat K 2 * ofNat K d) +
        rs * (ofNat K (d + 1) / (ofNat K 2 * ofNat K d))) + rem := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega : 0 < d)
  have hdp1_pos : (0 : K) < ofNat K (d + 1) := ofNat_pos (by omega : 0 < d + 1)
  have hxplus_nn : (0 : K) ≤ ofNat K (d + 1) / (ofNat K 2 * ofNat K d) :=
    div_nonneg (le_of_lt hdp1_pos) (mul_pos h2pos hd_pos)
  have hhalf_ge : (1 : K) / ofNat K 2 ≤
      ofNat K (d - 1) / (ofNat K 2 * ofNat K d) +
        rs * (ofNat K (d + 1) / (ofNat K 2 * ofNat K d)) := by
    rw [← (two_site_obstruction_threshold (K := K) hd).1]
    exact add_le_add_left _ (mul_le_mul_of_nonneg_right hrs hxplus_nn)
  have hhalf_nn : (0 : K) ≤ (1 : K) / ofNat K 2 := div_nonneg zero_le_one h2pos
  have hsq := of_mul_le_mul hhalf_ge hhalf_ge hhalf_nn (le_trans hhalf_nn hhalf_ge)
  have hquarter : ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) = (1 : K) / ofNat K 4 := by
    rw [div_mul_div _ _ _ _ h2ne h2ne, one_mul', ← ofNat_mul]
  rw [hquarter] at hsq
  have hlt := add_lt_add_left ((1 : K) / ofNat K 4) hrem
  rw [add_zero] at hlt
  exact lt_of_lt_of_le hlt (add_le_add_right rem hsq)

/-- **Optimal `Θ(1/d)` arbitrary-companion plateau order (§2)**:
Taking the standalone companion `B_{1/3}` (`s = 1/3`), any `r ≥ 3 / (d + 1)` satisfies
`r · (1/3) ≥ 1 / (d + 1)`, triggering the two-site obstruction against `B_{1/3}`. -/
theorem arbitrary_companion_upper_order {d : Nat} (hd : 2 ≤ d) {r : K}
    (hr : ofNat K 3 / ofNat K (d + 1) ≤ r) :
    (1 : K) / ofNat K (d + 1) ≤ r * ((1 : K) / ofNat K 3) := by
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h3ne : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  have hdp1_ne : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d + 1))
  have h := mul_le_mul_of_nonneg_right hr (div_nonneg zero_le_one h3pos)
  have hl : (ofNat K 3 / ofNat K (d + 1)) * ((1 : K) / ofNat K 3) = (1 : K) / ofNat K (d + 1) := by
    rw [div_mul_div _ _ _ _ hdp1_ne h3ne, mul_one, div_eq_div_iff (mul_ne_zero hdp1_ne h3ne) hdp1_ne]
    grind
  rwa [hl] at h

/-! ### 3. Spectral Test Domination & Complex Interpolation Exponents (§3) -/

theorem fpow_pos {x : K} (hx : (0 : K) < x) (n : Nat) : (0 : K) < fpow x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ m ih => exact mul_pos ih hx

theorem fpow_add (x : K) (a b : Nat) : fpow x (a + b) = fpow x a * fpow x b := by
  induction b with
  | zero =>
    change fpow x a = fpow x a * (1 : K)
    rw [mul_one]
  | succ m ih =>
    change fpow x (a + m) * x = fpow x a * (fpow x m * x)
    rw [ih, mul_assoc]

theorem fpow_le_one_of_lt_one {x : K} (hx0 : (0 : K) < x) (hx1 : x < (1 : K)) (n : Nat) :
    fpow x n ≤ (1 : K) := by
  induction n with
  | zero => exact le_refl _
  | succ m ih =>
    unfold fpow
    have h := of_mul_le_mul ih (le_of_lt hx1) (le_of_lt hx0) zero_le_one
    rwa [one_mul'] at h

theorem fpow_lt_one_of_pos {x : K} (hx0 : (0 : K) < x) (hx1 : x < (1 : K)) {n : Nat} (hn : 0 < n) :
    fpow x n < (1 : K) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold fpow
    have h1 := mul_le_mul_of_nonneg_right (fpow_le_one_of_lt_one hx0 hx1 m) (le_of_lt hx0)
    rw [one_mul'] at h1
    exact lt_of_le_of_lt h1 hx1

/-- **Spectral test domination orientation (§3)**:
For any `0 < r < 1` and any `count, threshold : Nat`,
`r^count / r^threshold ≥ 1 ↔ count ≤ threshold`,
certifying that the trial pass projector `{count ≤ threshold}` is dominated by `r^{-threshold} M`. -/
theorem spectral_test_domination {r : K} (hr0 : (0 : K) < r) (hr1 : r < (1 : K))
    (count threshold : Nat) :
    (1 : K) ≤ fpow r count / fpow r threshold ↔ count ≤ threshold := by
  have hden_pos : (0 : K) < fpow r threshold := fpow_pos hr0 threshold
  rw [le_div_iff hden_pos, one_mul']
  constructor
  · intro hle
    exact Classical.byContradiction fun hgt => by
      have hlt : threshold < count := Nat.lt_of_not_ge hgt
      have hdecomp : count = threshold + (count - threshold) := by omega
      rw [hdecomp, fpow_add] at hle
      have hlt1 : fpow r (count - threshold) < (1 : K) :=
        fpow_lt_one_of_pos hr0 hr1 (by omega : 0 < count - threshold)
      have hstrict := mul_lt_mul_of_pos_left hlt1 hden_pos
      rw [mul_one] at hstrict
      exact not_le_of_lt hstrict hle
  · intro hle
    have hdecomp : threshold = count + (threshold - count) := by omega
    rw [hdecomp, fpow_add]
    have hle1 : fpow r (threshold - count) ≤ (1 : K) :=
      fpow_le_one_of_lt_one hr0 hr1 (threshold - count)
    have h := mul_le_mul_of_nonneg_left hle1 (le_of_lt (fpow_pos hr0 count))
    rwa [mul_one] at h

/-- **Complex interpolation exponents & simple-wedge equality (§3)**:
For any `θ ∈ [0, 1]` and `q = 2 / (2 - θ)`:
1. `1 / (2 q) = (1 - θ) / 2 + θ / 4` (interpolation exponent relation),
2. `2 / q - 2 = -θ` (fourth-power slope of a single simple wedge). -/
theorem complex_interpolation_exponents {θ : K} (hθ_le : θ ≤ (1 : K)) :
    let q : K := ofNat K 2 / (ofNat K 2 - θ)
    (1 : K) / (ofNat K 2 * q) = ((1 : K) - θ) / ofNat K 2 + θ / ofNat K 4 ∧
    ofNat K 2 / q - ofNat K 2 = -θ := by
  intro q
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h4ne : ofNat K 4 ≠ (0 : K) := ne_of_gt h4pos
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h2mθ_pos : (0 : K) < ofNat K 2 - θ := by
    have h1lt2 : (1 : K) < ofNat K 2 := by
      rw [← ofNat_one]; exact ofNat_lt_ofNat (by decide : 1 < 2)
    exact sub_pos.mpr (lt_of_le_of_lt hθ_le h1lt2)
  have h2mθ_ne : ofNat K 2 - θ ≠ (0 : K) := ne_of_gt h2mθ_pos
  have hq_pos : (0 : K) < q := div_pos h2pos h2mθ_pos
  have hq_ne : q ≠ (0 : K) := ne_of_gt hq_pos
  have h2q : ofNat K 2 * q = ofNat K 4 / (ofNat K 2 - θ) := by
    change ofNat K 2 * (ofNat K 2 / (ofNat K 2 - θ)) = ofNat K 4 / (ofNat K 2 - θ)
    rw [mul_div_assoc, ← ofNat_mul]
  constructor
  · rw [h2q]
    have hlhs : (1 : K) / (ofNat K 4 / (ofNat K 2 - θ)) = (ofNat K 2 - θ) / ofNat K 4 := by
      rw [of_div_eq_iff (ne_of_gt (div_pos h4pos h2mθ_pos))]
      rw [div_mul_div _ _ _ _ h4ne h2mθ_ne, mul_comm (ofNat K 4) (ofNat K 2 - θ)]
      exact (div_self (mul_ne_zero h2mθ_ne h4ne)).symm
    rw [hlhs]
    apply of_mul_left_cancel h4ne
    rw [of_mul_div_cancel_left h4ne, left_distrib, of_mul_div_cancel_left h4ne]
    have h4_2 : ofNat K 4 * (((1 : K) - θ) / ofNat K 2) = ofNat K 2 * ((1 : K) - θ) := by
      rw [mul_div_assoc, ← div_mul_eq_mul_div]
      have h42 : ofNat K 4 / ofNat K 2 = ofNat K 2 := (of_div_eq_iff h2ne).mpr (by rw [← ofNat_mul])
      rw [h42]
    rw [h4_2, h2eq]; grind
  · have h2divq : ofNat K 2 / q = ofNat K 2 - θ := by
      rw [of_div_eq_iff hq_ne]
      change ofNat K 2 = (ofNat K 2 - θ) * (ofNat K 2 / (ofNat K 2 - θ))
      rw [of_mul_div_cancel_left h2mθ_ne]
    rw [h2divq]; grind

end MixedWernerCore

end AntisymExactCost
