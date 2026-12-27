import WHTensorNorm.RatBasic
import WHTensorNorm.BellThresholdsTwoCoreAndGap13

/-!
# Finite-Dimensional Purity Bounds & Unlimited-Length Gap Regimes (v1.36.0)

Standalone zero-Mathlib Lean 4 formalization over any `OrderedField K` covering
`mixed-purity-bound/werner-purity.tex` and `ERRATUM.md` (v1.36.0):
- Exact finite-dimensional CSW two-copy PPT matrix `R_d` and purity factor
  `μ(d) = 3(L_d + 2) / (2(2L_d + d² - d + 4))` for all `d ≥ 4`.
- Local row-cone decomposition `t_d = d⁻¹ X_d + ((d-2)/(2d)) Y_d`, dual vector
  `u_d = t_d + Z_d / (2(A + B)) = (-μ(d), μ(d), C/(2(A+B)))`, and exact `‖u_d‖_∞ = μ(d)`.
- Strict improvements `μ(d) < 3/4` and `μ(d)(1 + 2/d) < 1` for all `d ≥ 4`.
- Two-sided row-cone optimality barrier (`Proposition 1`) via signed witness
  `s_d = (-B, A, 0)/(A + B)` and multi-site tensor-product cone-expansion duality.
- Both unlimited-length strict `27/25` PPT/SEP gap regimes (`Theorem 2`):
  Regime 1 (`d ≥ 11`) and Regime 2 (qutrit-rich `k ≥ 4j + 6`).
-/

namespace WHTensorNorm

open OrderedField

local instance instGrindCommRingFinitePurity {K : Type} [OrderedField K] : Lean.Grind.CommRing K := orderedFieldGrindCommRing

-- ============================================================================
-- Section 0: Lightweight 3-Vector and Power Helpers over `OrderedField K`
-- ============================================================================

section Helpers

variable {K : Type} [OrderedField K]

/-- Dot product on 3-tuples. -/
def dot3 (u v : K × K × K) : K :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Entrywise addition on 3-tuples. -/
def add3 (u v : K × K × K) : K × K × K :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Scalar multiplication on 3-tuples. -/
def smul3 (c : K) (u : K × K × K) : K × K × K :=
  (c * u.1, c * u.2.1, c * u.2.2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : (0 : K) ≤ a + b := by
  have := add_le_add ha hb; rwa [add_zero] at this

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : (0 : K) < a + b := by
  have h1 := add_lt_add_right b ha
  rw [zero_add'] at h1
  exact lt_trans hb h1

theorem add_pos_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : (0 : K) < a + b := by
  have h1 := add_le_add_left a hb
  rw [add_zero] at h1
  exact lt_of_lt_of_le ha h1

theorem add_nonneg_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : (0 : K) < a + b := by
  have := add_pos_nonneg' hb ha; rwa [add_comm] at this

theorem neg_div' (a b : K) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem div_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h
  have h1 : (a / b) * b = 0 * b := congrArg (· * b) h
  rw [div_mul_cancel hb, zero_mul] at h1
  exact ha h1

theorem div_eq_iff' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, mul_div_cancel hb]

theorem neg_nonpos_of_nonneg' {a : K} (ha : 0 ≤ a) : -a ≤ 0 := by
  have := neg_le_neg ha; rwa [neg_zero] at this

theorem mul_le_cancel_left_pos {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hinv := inv_pos hc
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hinv)
  have hl : inv c * (c * a) = a := by rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul']
  have hr : inv c * (c * b) = b := by rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul']
  rwa [hl, hr] at h1

theorem le_of_mul_two_nonneg {a : K} (h : 0 ≤ ofNat K 2 * a) : (0 : K) ≤ a := by
  have h2 : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h0 : ofNat K 2 * 0 ≤ ofNat K 2 * a := by rwa [mul_zero]
  exact mul_le_cancel_left_pos h2 h0

theorem fpow_nonneg' {a : K} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ fpow a n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (fpow_nonneg' ha n) ha

theorem fpow_pos' {a : K} (ha : 0 < a) : ∀ n : Nat, 0 < fpow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (fpow_pos' ha n) ha

theorem fpow_le_fpow' {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, fpow a n ≤ fpow b n
  | 0 => le_refl 1
  | n + 1 =>
    have hb : 0 ≤ b := le_trans ha hab
    have h1 : fpow a n * a ≤ fpow b n * a :=
      mul_le_mul_of_nonneg_right (fpow_le_fpow' ha hab n) ha
    have h2 : fpow b n * a ≤ fpow b n * b :=
      mul_le_mul_of_nonneg_left hab (fpow_nonneg' hb n)
    le_trans h1 h2

theorem fpow_add' (a : K) (m : Nat) : ∀ n : Nat, fpow a (m + n) = fpow a m * fpow a n
  | 0 => by simp [fpow]; grind
  | n + 1 => by
    rw [Nat.add_succ]; simp only [fpow, fpow_add' a m n]; grind

theorem fpow_one_base : ∀ n : Nat, fpow (1 : K) n = 1
  | 0 => rfl
  | n + 1 => by simp only [fpow, fpow_one_base n, mul_one]

theorem fpow_le_one' {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∀ n : Nat, fpow a n ≤ 1
  | 0 => le_refl 1
  | n + 1 => by
    simp only [fpow]
    have h1 : fpow a n * a ≤ fpow a n * 1 :=
      mul_le_mul_of_nonneg_left ha1 (fpow_nonneg' ha0 n)
    rw [mul_one] at h1
    exact le_trans h1 (fpow_le_one' ha0 ha1 n)

theorem fpow_anti_of_le_one' {a : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {m n : Nat} (hmn : m ≤ n) : fpow a n ≤ fpow a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [fpow_add']
  have h1 : fpow a m * fpow a k ≤ fpow a m * 1 :=
    mul_le_mul_of_nonneg_left (fpow_le_one' ha0 ha1 k) (fpow_nonneg' ha0 m)
  rwa [mul_one] at h1

theorem fpow_mono_of_one_le' {a : K} (ha1 : 1 ≤ a)
    {m n : Nat} (hmn : m ≤ n) : fpow a m ≤ fpow a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [fpow_add']
  have ha0 : (0 : K) ≤ a := le_trans zero_le_one ha1
  have hk : (1 : K) ≤ fpow a k := by
    have h := fpow_le_fpow' zero_le_one ha1 k
    rwa [fpow_one_base] at h
  have h1 : fpow a m * 1 ≤ fpow a m * fpow a k :=
    mul_le_mul_of_nonneg_left hk (fpow_nonneg' ha0 m)
  rwa [mul_one] at h1

theorem fpow_abs_le' {a b : K} (hb : 0 ≤ b) (h1 : -b ≤ a) (h2 : a ≤ b) :
    ∀ n : Nat, -fpow b n ≤ fpow a n ∧ fpow a n ≤ fpow b n
  | 0 => by
    simp only [fpow]
    exact ⟨le_trans (neg_nonpos_of_nonneg' zero_le_one) zero_le_one, le_refl 1⟩
  | n + 1 => by
    have ih := fpow_abs_le' hb h1 h2 n
    have hba : 0 ≤ b - a := sub_nonneg.mpr h2
    have hpa : 0 ≤ b + a := by
      have := add_le_add_right b h1; rwa [neg_add_cancel, add_comm] at this
    have hbn_sub : 0 ≤ fpow b n - fpow a n := sub_nonneg.mpr ih.2
    have hbn_add : 0 ≤ fpow b n + fpow a n := by
      have := add_le_add_right (fpow b n) ih.1; rwa [neg_add_cancel, add_comm] at this
    simp only [fpow]
    constructor
    · have hpos : 0 ≤ (b + a) * (fpow b n + fpow a n) + (b - a) * (fpow b n - fpow a n) :=
        add_nonneg' (mul_nonneg hpa hbn_add) (mul_nonneg hba hbn_sub)
      have hid : (b + a) * (fpow b n + fpow a n) + (b - a) * (fpow b n - fpow a n) =
          ofNat K 2 * (fpow b n * b + fpow a n * a) := by
        have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
        grind
      rw [hid] at hpos
      have hsum : 0 ≤ fpow b n * b + fpow a n * a := le_of_mul_two_nonneg hpos
      have h3 := add_le_add_left (-(fpow b n * b)) hsum
      rw [add_zero] at h3
      have hr : -(fpow b n * b) + (fpow b n * b + fpow a n * a) = fpow a n * a := by grind
      rwa [hr] at h3
    · have hpos : 0 ≤ (b + a) * (fpow b n - fpow a n) + (b - a) * (fpow b n + fpow a n) :=
        add_nonneg' (mul_nonneg hpa hbn_sub) (mul_nonneg hba hbn_add)
      have hid : (b + a) * (fpow b n - fpow a n) + (b - a) * (fpow b n + fpow a n) =
          ofNat K 2 * (fpow b n * b - fpow a n * a) := by
        have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
        grind
      rw [hid] at hpos
      exact sub_nonneg.mp (le_of_mul_two_nonneg hpos)

theorem nat_pow_pos {q : Nat} (hq : 0 < q) : ∀ n : Nat, 0 < q ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (nat_pow_pos hq n) hq

/-- Binomial coefficient `C(n, k)` (standalone core Lean 4, zero Mathlib). -/
def cswBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => cswBinom n k + cswBinom n (k + 1)

theorem fpow_div_ofNat (p q : Nat) (hq : 0 < q) :
    ∀ n : Nat, fpow (ofNat K p / ofNat K q) n = ofNat K (p ^ n) / ofNat K (q ^ n)
  | 0 => by simp only [fpow, Nat.pow_zero, ofNat_one, div_one]
  | n + 1 => by
    simp only [fpow]
    rw [fpow_div_ofNat p q hq n]
    rw [div_mul_div _ _ _ _ (ofNat_ne_zero (nat_pow_pos hq n)) (ofNat_ne_zero hq)]
    rw [← ofNat_mul, ← ofNat_mul, Nat.pow_succ, Nat.pow_succ]

end Helpers

-- ============================================================================
-- Section 1: Finite-Dimensional Purity Bounds & Optimality Barrier (v1.36.0)
-- ============================================================================

section FinitePurityV136

variable {K : Type} [OrderedField K]

/-- `L_d = d(d - 1)(d - 2)`. -/
def cswL (d : K) : K := d * (d - 1) * (d - ofNat K 2)

/-- First entry `A(d)` of the rescaled third CSW row `Z_d`. -/
def cswA (d : K) : K := (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) / cswL d

/-- Second entry `B(d)` of the rescaled third CSW row `Z_d`. -/
def cswB (d : K) : K := (cswL d - d * d + d + ofNat K 2) / cswL d

/-- Third entry `C(d)` of the rescaled third CSW row `Z_d`. -/
def cswC (d : K) : K := (cswL d - ofNat K 2) / cswL d

/-- Finite-dimensional two-copy purity factor `μ(d) = 3(L_d + 2) / (2(2L_d + d² - d + 4))`. -/
def cswMu (d : K) : K :=
  ofNat K 3 * (cswL d + ofNat K 2) /
    (ofNat K 2 * (ofNat K 2 * cswL d + d * d - d + ofNat K 4))

/-- Local CSW row `X_d = (1, 1, -1)`. -/
def cswRowX : K × K × K := (1, 1, -1)

/-- Local CSW row `Y_d = (-2(d+1)/(d-2), 1, 2/(d-2))`. -/
def cswRowY (d : K) : K × K × K :=
  (-(ofNat K 2 * (d + 1)) / (d - ofNat K 2), 1, ofNat K 2 / (d - ofNat K 2))

/-- Local CSW row `Z_d = (A(d), B(d), C(d))`. -/
def cswRowZ (d : K) : K × K × K := (cswA d, cswB d, cswC d)

/-- Local purity objective `t_d = (-1, 1/2, 0)`. -/
def cswObj : K × K × K := (-1, 1 / ofNat K 2, 0)

/-- Dual witness vector `u_d = t_d + Z_d / (2(A + B))`. -/
def cswDualU (d : K) : K × K × K :=
  add3 cswObj (smul3 (1 / (ofNat K 2 * (cswA d + cswB d))) (cswRowZ d))

/-- Signed lower witness `s_d = (-B, A, 0) / (A + B)` for Proposition 1 (v1.36.0). -/
def cswSignedS (d : K) : K × K × K :=
  (-cswB d / (cswA d + cswB d), cswA d / (cswA d + cswB d), 0)

theorem csw_d_ge4_aux {d : K} (hd : ofNat K 4 ≤ d) :
    0 < d ∧ 0 < d - 1 ∧ 0 < d - ofNat K 2 ∧ 0 < cswL d := by
  have hd0 : 0 < d := lt_of_lt_of_le (ofNat_pos (by decide)) hd
  have hd1 : 0 < d - 1 :=
    sub_pos.mpr (lt_of_lt_of_le (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by decide)) hd)
  have hd2 : 0 < d - ofNat K 2 :=
    sub_pos.mpr (lt_of_lt_of_le (ofNat_lt_ofNat (by decide)) hd)
  exact ⟨hd0, hd1, hd2, mul_pos (mul_pos hd0 hd1) hd2⟩

/-- Exact polynomial positivity and ordering of `A(d), B(d), C(d)` for all `d ≥ 4` (v1.36.0). -/
theorem cswABC_pos_and_order {d : K} (hd : ofNat K 4 ≤ d) :
    0 < cswB d ∧ cswB d < cswA d ∧ 0 < cswC d ∧
    cswC d < cswA d + ofNat K 2 * cswB d ∧ 0 < cswA d + cswB d := by
  have hL : 0 < cswL d := (csw_d_ge4_aux hd).2.2.2
  let x : K := d - ofNat K 4
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 4 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
  have h9 : ofNat K 9 = ofNat K 8 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h14 : ofNat K 14 = ofNat K 8 + ofNat K 4 + ofNat K 2 := by rw [← ofNat_add, ← ofNat_add]
  have h18 : ofNat K 18 = ofNat K 9 + ofNat K 9 := by rw [← ofNat_add]
  have h19 : ofNat K 19 = ofNat K 18 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h21 : ofNat K 21 = ofNat K 19 + ofNat K 2 := by rw [← ofNat_add]
  have h22 : ofNat K 22 = ofNat K 21 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h26 : ofNat K 26 = ofNat K 22 + ofNat K 4 := by rw [← ofNat_add]
  have h36 : ofNat K 36 = ofNat K 18 + ofNat K 18 := by rw [← ofNat_add]
  have h52 : ofNat K 52 = ofNat K 26 + ofNat K 26 := by rw [← ofNat_add]
  have h56 : ofNat K 56 = ofNat K 52 + ofNat K 4 := by rw [← ofNat_add]
  have hBL : cswL d - d * d + d + ofNat K 2 =
      ofNat K 14 + ofNat K 19 * x + ofNat K 8 * (x * x) + x * x * x := by
    simp only [cswL]; grind
  have hAB : (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) -
      (cswL d - d * d + d + ofNat K 2) =
      ofNat K 36 + ofNat K 21 * x + ofNat K 3 * (x * x) := by grind
  have hCL : cswL d - ofNat K 2 =
      ofNat K 22 + ofNat K 26 * x + ofNat K 9 * (x * x) + x * x * x := by
    simp only [cswL]; grind
  have hABC : (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) +
      ofNat K 2 * (cswL d - d * d + d + ofNat K 2) - (cswL d - ofNat K 2) =
      ofNat K 56 + ofNat K 52 * x + ofNat K 18 * (x * x) + ofNat K 2 * (x * x * x) := by
    simp only [cswL]; grind
  have hBL_pos : 0 < cswL d - d * d + d + ofNat K 2 := by
    rw [hBL]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 19) hx))
        (mul_nonneg (ofNat_nonneg 8) hx2)) hx3
  have hAB_pos : 0 < (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) -
      (cswL d - d * d + d + ofNat K 2) := by
    rw [hAB]
    exact add_pos_nonneg'
      (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 21) hx))
      (mul_nonneg (ofNat_nonneg 3) hx2)
  have hCL_pos : 0 < cswL d - ofNat K 2 := by
    rw [hCL]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 26) hx))
        (mul_nonneg (ofNat_nonneg 9) hx2)) hx3
  have hABC_pos : 0 < (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) +
      ofNat K 2 * (cswL d - d * d + d + ofNat K 2) - (cswL d - ofNat K 2) := by
    rw [hABC]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 52) hx))
        (mul_nonneg (ofNat_nonneg 18) hx2))
      (mul_nonneg (ofNat_nonneg 2) hx3)
  have hB : 0 < cswB d := div_pos hBL_pos hL
  have hBA : cswB d < cswA d := by
    apply sub_pos.mp
    simp only [cswA, cswB, ← sub_div]
    exact div_pos hAB_pos hL
  have hC : 0 < cswC d := div_pos hCL_pos hL
  have hCAB : cswC d < cswA d + ofNat K 2 * cswB d := by
    apply sub_pos.mp
    simp only [cswA, cswB, cswC]
    rw [mul_div_assoc, ← add_div, ← sub_div]
    exact div_pos hABC_pos hL
  exact ⟨hB, hBA, hC, hCAB, add_pos' (lt_trans hB hBA) hB⟩

/-- Exact identities linking `A(d), B(d)` to the closed-form `μ(d)` (v1.36.0, Theorem 1). -/
theorem cswMu_eq_AB_ratio {d : K} (hd : ofNat K 4 ≤ d) :
    cswA d + ofNat K 2 * cswB d = ofNat K 3 * (cswL d + ofNat K 2) / cswL d ∧
    cswA d + cswB d = (ofNat K 2 * cswL d + d * d - d + ofNat K 4) / cswL d ∧
    cswMu d = (cswA d + ofNat K 2 * cswB d) / (ofNat K 2 * (cswA d + cswB d)) := by
  have hL : cswL d ≠ 0 := ne_of_gt (csw_d_ge4_aux hd).2.2.2
  have hAB : cswA d + cswB d ≠ 0 := ne_of_gt (cswABC_pos_and_order hd).2.2.2.2
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h1 : cswA d + ofNat K 2 * cswB d = ofNat K 3 * (cswL d + ofNat K 2) / cswL d := by
    simp only [cswA, cswB]; rw [mul_div_assoc, ← add_div]; congr 1; grind
  have h2eq : cswA d + cswB d = (ofNat K 2 * cswL d + d * d - d + ofNat K 4) / cswL d := by
    simp only [cswA, cswB]; rw [← add_div]; congr 1; grind
  have hden : ofNat K 2 * cswL d + d * d - d + ofNat K 4 ≠ 0 := by
    intro h0; rw [h0, zero_div] at h2eq; exact hAB h2eq
  have h3eq : cswMu d = (cswA d + ofNat K 2 * cswB d) / (ofNat K 2 * (cswA d + cswB d)) := by
    rw [h1, h2eq, cswMu, mul_div_assoc]
    have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
    rw [div_eq_div_iff (mul_ne_zero h2ne hden) (div_ne_zero' (mul_ne_zero h2ne hden) hL)]
    rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_div_iff hL hL]
  exact ⟨h1, h2eq, h3eq⟩

/-- Local purity objective `t_d` lies in the nonnegative row cone `d⁻¹ X_d + ((d-2)/(2d)) Y_d`
(v1.36.0, Theorem 1). -/
theorem cswObj_in_row_cone {d : K} (hd : ofNat K 4 ≤ d) :
    0 < 1 / d ∧ 0 < (d - ofNat K 2) / (ofNat K 2 * d) ∧
    add3 (smul3 (1 / d) cswRowX) (smul3 ((d - ofNat K 2) / (ofNat K 2 * d)) (cswRowY d)) = cswObj := by
  have ⟨hd0, _, hd2, _⟩ := csw_d_ge4_aux hd
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  refine ⟨div_pos zero_lt_one hd0, div_pos hd2 (mul_pos h2pos hd0), ?_⟩
  simp only [add3, smul3, cswRowX, cswRowY, cswObj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [mul_one, div_mul_div _ _ _ _ (mul_ne_zero h2ne hdne) hd2ne]
    rw [div_add_div _ _ _ _ hdne (mul_ne_zero (mul_ne_zero h2ne hdne) hd2ne)]
    rw [div_eq_iff' (mul_ne_zero hdne (mul_ne_zero (mul_ne_zero h2ne hdne) hd2ne))]
    grind
  · rw [mul_one, mul_one, div_add_div _ _ _ _ hdne (mul_ne_zero h2ne hdne)]
    rw [div_eq_div_iff (mul_ne_zero hdne (mul_ne_zero h2ne hdne)) h2ne]
    grind
  · rw [mul_neg, mul_one, neg_div', div_mul_div _ _ _ _ (mul_ne_zero h2ne hdne) hd2ne]
    rw [div_add_div _ _ _ _ hdne (mul_ne_zero (mul_ne_zero h2ne hdne) hd2ne)]
    rw [div_eq_iff' (mul_ne_zero hdne (mul_ne_zero (mul_ne_zero h2ne hdne) hd2ne))]
    grind

/-- Exact evaluation and infinity norm `‖u_d‖_∞ = μ(d)` of the dual witness `u_d`
(v1.36.0, Theorem 1). -/
theorem cswDualU_exact_and_linf {d : K} (hd : ofNat K 4 ≤ d) :
    (cswDualU d).1 = -cswMu d ∧
    (cswDualU d).2.1 = cswMu d ∧
    (cswDualU d).2.2 = cswC d / (ofNat K 2 * (cswA d + cswB d)) ∧
    0 < (cswDualU d).2.2 ∧
    (cswDualU d).2.2 < cswMu d := by
  have ⟨_, _, hC, hCAB, hAB⟩ := cswABC_pos_and_order hd
  have ⟨_, _, hmu⟩ := cswMu_eq_AB_ratio hd
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have hden_pos : 0 < ofNat K 2 * (cswA d + cswB d) := mul_pos h2pos hAB
  have hden : ofNat K 2 * (cswA d + cswB d) ≠ 0 := ne_of_gt hden_pos
  have h2ne : (ofNat K 2 : K) ≠ 0 := ne_of_gt h2pos
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h1 : (cswDualU d).1 = -cswMu d := by
    simp only [cswDualU, add3, smul3, cswObj, cswRowZ]
    rw [hmu, neg_div', div_mul_eq_mul_div, one_mul']
    rw [show (-1 : K) = -(ofNat K 2 * (cswA d + cswB d)) / (ofNat K 2 * (cswA d + cswB d)) by
      rw [← neg_div', div_self hden]]
    rw [← add_div]; congr 1; grind
  have h2eq : (cswDualU d).2.1 = cswMu d := by
    simp only [cswDualU, add3, smul3, cswObj, cswRowZ]
    rw [hmu, div_mul_eq_mul_div, one_mul']
    rw [div_add_div _ _ _ _ h2ne hden, div_eq_div_iff (mul_ne_zero h2ne hden) hden]
    grind
  have h3 : (cswDualU d).2.2 = cswC d / (ofNat K 2 * (cswA d + cswB d)) := by
    simp only [cswDualU, add3, smul3, cswObj, cswRowZ]
    rw [zero_add', div_mul_eq_mul_div, one_mul']
  have h3pos : 0 < (cswDualU d).2.2 := by rw [h3]; exact div_pos hC hden_pos
  have h3lt : (cswDualU d).2.2 < cswMu d := by
    rw [h3, hmu, div_lt_iff hden_pos, div_mul_cancel hden]
    exact hCAB
  exact ⟨h1, h2eq, h3, h3pos, h3lt⟩

/-- Strict improvements `0 < μ(d) < 3/4` and `μ(d)(1 + 2/d) < 1` for all `d ≥ 4`
(v1.36.0, Theorem 1 entropic corollary). -/
theorem cswMu_strict_improvements {d : K} (hd : ofNat K 4 ≤ d) :
    0 < cswMu d ∧ cswMu d < ofNat K 3 / ofNat K 4 ∧
    cswMu d * (1 + ofNat K 2 / d) < 1 := by
  have ⟨hd0, _, _, hL⟩ := csw_d_ge4_aux hd
  let x : K := d - ofNat K 4
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 4 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  let N : K := ofNat K 3 * (cswL d + ofNat K 2)
  let D : K := ofNat K 2 * (ofNat K 2 * cswL d + d * d - d + ofNat K 4)
  have hNpos : 0 < N := mul_pos (ofNat_pos (by decide)) (add_pos' hL (ofNat_pos (by decide)))
  have hDpos : 0 < D := by
    have hAB := (cswABC_pos_and_order hd).2.2.2.2
    have h2 := (cswMu_eq_AB_ratio hd).2.1
    have hnum : 0 < ofNat K 2 * cswL d + d * d - d + ofNat K 4 := by
      have hmul : (cswA d + cswB d) * cswL d = ofNat K 2 * cswL d + d * d - d + ofNat K 4 := by
        rw [h2, div_mul_cancel (ne_of_gt hL)]
      rw [← hmul]; exact mul_pos hAB hL
    exact mul_pos (ofNat_pos (by decide)) hnum
  have hmu_pos : 0 < cswMu d := div_pos hNpos hDpos
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h9 : ofNat K 9 = ofNat K 6 + ofNat K 3 := by rw [← ofNat_add]
  have h30 : ofNat K 30 = ofNat K 6 * ofNat K 4 + ofNat K 6 := by rw [← ofNat_mul, ← ofNat_add]
  have h42 : ofNat K 42 = ofNat K 30 + ofNat K 6 + ofNat K 6 := by rw [← ofNat_add, ← ofNat_add]
  have h44 : ofNat K 44 = ofNat K 42 + ofNat K 2 := by rw [← ofNat_add]
  have h54 : ofNat K 54 = ofNat K 42 + ofNat K 6 + ofNat K 6 := by rw [← ofNat_add, ← ofNat_add]
  have h72 : ofNat K 72 = ofNat K 54 + ofNat K 9 + ofNat K 9 := by rw [← ofNat_add, ← ofNat_add]
  have h3D4N : ofNat K 3 * D - ofNat K 4 * N =
      ofNat K 72 + ofNat K 42 * x + ofNat K 6 * (x * x) := by
    simp only [N, D, cswL]; grind
  have h3D4N_pos : 0 < ofNat K 3 * D - ofNat K 4 * N := by
    rw [h3D4N]
    exact add_pos_nonneg'
      (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 42) hx))
      (mul_nonneg (ofNat_nonneg 6) hx2)
  have hmu_lt34 : cswMu d < ofNat K 3 / ofNat K 4 := by
    rw [cswMu, div_lt_iff hDpos, div_mul_eq_mul_div, lt_div_iff (ofNat_pos (by decide))]
    have hlt : ofNat K 4 * N < ofNat K 3 * D := sub_pos.mp h3D4N_pos
    have hcomm : N * ofNat K 4 = ofNat K 4 * N := mul_comm _ _
    rwa [hcomm]
  have hcost : D * d - N * (d + ofNat K 2) =
      ofNat K 44 + ofNat K 54 * x + ofNat K 30 * (x * x) +
      ofNat K 9 * (x * x * x) + x * x * x * x := by
    simp only [N, D, cswL]; grind
  have hcost_pos : 0 < D * d - N * (d + ofNat K 2) := by
    rw [hcost]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 54) hx))
          (mul_nonneg (ofNat_nonneg 30) hx2))
        (mul_nonneg (ofNat_nonneg 9) hx3)) hx4
  have hmu_cost : cswMu d * (1 + ofNat K 2 / d) < 1 := by
    have hdne : d ≠ 0 := ne_of_gt hd0
    have h12 : (1 : K) + ofNat K 2 / d = (d + ofNat K 2) / d := by
      rw [show (1 : K) = d / d by rw [div_self hdne], ← add_div]
    rw [h12, cswMu, div_mul_div _ _ _ _ (ne_of_gt hDpos) hdne]
    rw [div_lt_iff (mul_pos hDpos hd0), one_mul']
    exact sub_pos.mp hcost_pos
  exact ⟨hmu_pos, hmu_lt34, hmu_cost⟩

/-- Two-sided row-cone optimality barrier witness `s_d = (-B, A, 0)/(A + B)`
(v1.36.0, Proposition 1): unit `ℓ₁` norm, `R_d s_d ≥ 0` with `Z_d · s_d = 0`,
and exact objective pairing `t_d · s_d = μ(d)`. -/
theorem cswSignedS_barrier {d : K} (hd : ofNat K 4 ≤ d) :
    (-(cswSignedS d).1) + (cswSignedS d).2.1 + (cswSignedS d).2.2 = 1 ∧
    (cswSignedS d).1 < 0 ∧ 0 < (cswSignedS d).2.1 ∧
    0 < dot3 cswRowX (cswSignedS d) ∧
    0 < dot3 (cswRowY d) (cswSignedS d) ∧
    dot3 (cswRowZ d) (cswSignedS d) = 0 ∧
    dot3 cswObj (cswSignedS d) = cswMu d := by
  have ⟨hd0, _, hd2, _⟩ := csw_d_ge4_aux hd
  have ⟨hB, hBA, _, _, hAB⟩ := cswABC_pos_and_order hd
  have hA : 0 < cswA d := lt_trans hB hBA
  have hABne : cswA d + cswB d ≠ 0 := ne_of_gt hAB
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have hmu := (cswMu_eq_AB_ratio hd).2.2
  have hl1 : (-(cswSignedS d).1) + (cswSignedS d).2.1 + (cswSignedS d).2.2 = 1 := by
    simp only [cswSignedS]
    rw [add_zero, ← neg_div', neg_neg, ← add_div, add_comm, div_self hABne]
  have hs1 : (cswSignedS d).1 < 0 := by
    simp only [cswSignedS]
    rw [← neg_div']
    have hpos := div_pos hB hAB
    have h := add_lt_add_left (-(cswB d / (cswA d + cswB d))) hpos
    rwa [add_zero, neg_add_cancel] at h
  have hs2 : 0 < (cswSignedS d).2.1 := div_pos hA hAB
  have hXs : 0 < dot3 cswRowX (cswSignedS d) := by
    simp only [dot3, cswRowX, cswSignedS]
    rw [one_mul', one_mul', mul_zero, add_zero, ← add_div]
    have hsub : -cswB d + cswA d = cswA d - cswB d := by grind
    rw [hsub]
    exact div_pos (sub_pos.mpr hBA) hAB
  have hYs : 0 < dot3 (cswRowY d) (cswSignedS d) := by
    simp only [dot3, cswRowY, cswSignedS]
    rw [mul_zero, add_zero, one_mul', ← neg_div', ← neg_div', neg_mul_neg]
    exact add_pos' (mul_pos (div_pos (mul_pos (ofNat_pos (by decide))
      (add_pos' hd0 zero_lt_one)) hd2) (div_pos hB hAB)) (div_pos hA hAB)
  have hZs : dot3 (cswRowZ d) (cswSignedS d) = 0 := by
    simp only [dot3, cswRowZ, cswSignedS]
    rw [mul_zero, add_zero, mul_div_assoc, mul_div_assoc, ← add_div]
    have : cswA d * -cswB d + cswB d * cswA d = 0 := by grind
    rw [this, zero_div]
  have hts : dot3 cswObj (cswSignedS d) = cswMu d := by
    simp only [dot3, cswObj, cswSignedS]
    rw [zero_mul, add_zero, neg_mul, one_mul', ← neg_div', neg_neg]
    rw [div_mul_div _ _ _ _ h2ne hABne, div_add_div _ _ _ _ hABne (mul_ne_zero h2ne hABne)]
    rw [hmu, div_eq_div_iff (mul_ne_zero hABne (mul_ne_zero h2ne hABne)) (mul_ne_zero h2ne hABne)]
    grind
  exact ⟨hl1, hs1, hs2, hXs, hYs, hZs, hts⟩

/-- Multi-site tensor-cone duality & optimality (v1.36.0 Theorem 1 & Proposition 1):
1. If a vector `u` satisfies `‖u‖_∞ ≤ M` (`-M ≤ u i ≤ M`) and `p` is a probability
   vector (`p i ≥ 0`, `∑ p = 1`) with `(u - t) · p ≥ 0`, then `t · p ≤ M`.
2. Conversely, if `s` has `∑ |s_i| ≤ 1` (witnessed by `a_i ≥ 0` with `-a_i ≤ s_i ≤ a_i`
   and `∑ a_i = 1`), `t · s = M`, and `w · s ≥ 0`, then any `B` with
   `-B ≤ t_i + w_i ≤ B` for all `i` satisfies `M ≤ B`. -/
theorem multisite_row_cone_duality {n : Nat} :
    -- (1) Dual upper bound on purity:
    (∀ (t u p : Fin n → K) (M : K),
      (∀ i, 0 ≤ p i) → fsum n p = 1 →
      (∀ i, u i ≤ M) →
      0 ≤ fsum n (fun i => (u i - t i) * p i) →
      fsum n (fun i => t i * p i) ≤ M) ∧
    -- (2) Primal two-sided optimality barrier:
    (∀ (t w s a : Fin n → K) (M B : K),
      (∀ i, 0 ≤ a i) → fsum n a = 1 →
      (∀ i, -a i ≤ s i ∧ s i ≤ a i) →
      fsum n (fun i => t i * s i) = M →
      0 ≤ fsum n (fun i => w i * s i) →
      (∀ i, -B ≤ t i + w i ∧ t i + w i ≤ B) →
      M ≤ B) := by
  constructor
  · intro t u p M hp hsum hu hcone
    have h1 : fsum n (fun i => t i * p i) ≤ fsum n (fun i => u i * p i) := by
      have hdiff : fsum n (fun i => u i * p i) - fsum n (fun i => t i * p i) =
          fsum n (fun i => (u i - t i) * p i) := by
        rw [← fsum_sub]
        apply fsum_congr; intro i; grind
      exact sub_nonneg.mp (by rw [hdiff]; exact hcone)
    have h2 : fsum n (fun i => u i * p i) ≤ fsum n (fun i => M * p i) :=
      fsum_le_fsum (fun i => mul_le_mul_of_nonneg_right (hu i) (hp i))
    rw [fsum_mul_left, hsum, mul_one] at h2
    exact le_trans h1 h2
  · intro t w s a M B ha hsum hsa hts hws hB
    have h1 : M ≤ fsum n (fun i => (t i + w i) * s i) := by
      have hsplit : fsum n (fun i => (t i + w i) * s i) =
          fsum n (fun i => t i * s i) + fsum n (fun i => w i * s i) := by
        rw [← fsum_add]; apply fsum_congr; intro i; grind
      rw [hsplit, hts]
      have := add_le_add_left M hws; rwa [add_zero] at this
    have h2 : fsum n (fun i => (t i + w i) * s i) ≤ fsum n (fun i => B * a i) := by
      apply fsum_le_fsum; intro i
      -- `2 (B * a_i - (t_i + w_i) * s_i) = (B - (t_i+w_i))(a_i + s_i) + (B + (t_i+w_i))(a_i - s_i) ≥ 0`
      have hB1 : 0 ≤ B - (t i + w i) := sub_nonneg.mpr (hB i).2
      have hB2 : 0 ≤ B + (t i + w i) := by
        have := add_le_add_right B (hB i).1; rwa [neg_add_cancel, add_comm] at this
      have ha1 : 0 ≤ a i + s i := by
        have := add_le_add_right (a i) (hsa i).1; rwa [neg_add_cancel, add_comm] at this
      have ha2 : 0 ≤ a i - s i := sub_nonneg.mpr (hsa i).2
      have hpos : 0 ≤ (B - (t i + w i)) * (a i + s i) + (B + (t i + w i)) * (a i - s i) :=
        add_nonneg' (mul_nonneg hB1 ha1) (mul_nonneg hB2 ha2)
      have hid : (B - (t i + w i)) * (a i + s i) + (B + (t i + w i)) * (a i - s i) =
          ofNat K 2 * (B * a i - (t i + w i) * s i) := by
        have h2' : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
        grind
      rw [hid] at hpos
      exact sub_nonneg.mp (le_of_mul_two_nonneg hpos)
    rw [fsum_mul_left, hsum, mul_one] at h2
    exact le_trans h1 h2

/-- Regime 1 (`d ≥ 11`) gain polynomial: `μ(d)(1 + 2/d)² < 993 / 1000` (v1.36.0, Theorem 2). -/
theorem cswMu_regime1_d_ge_11 {d : K} (hd : ofNat K 11 ≤ d) :
    cswMu d * ((1 + ofNat K 2 / d) * (1 + ofNat K 2 / d)) <
      ofNat K 993 / ofNat K 1000 := by
  have hd4 : ofNat K 4 ≤ d := le_trans (ofNat_le_ofNat (by decide)) hd
  have ⟨hd0, _, _, hL⟩ := csw_d_ge4_aux hd4
  let x : K := d - ofNat K 11
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 11 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  have hx5 : 0 ≤ x * x * x * x * x := mul_nonneg hx4 hx
  let N : K := ofNat K 3 * (cswL d + ofNat K 2)
  let D : K := ofNat K 2 * (ofNat K 2 * cswL d + d * d - d + ofNat K 4)
  have hDpos : 0 < D := by
    have hAB := (cswABC_pos_and_order hd4).2.2.2.2
    have h2 := (cswMu_eq_AB_ratio hd4).2.1
    have hnum : 0 < ofNat K 2 * cswL d + d * d - d + ofNat K 4 := by
      have hmul : (cswA d + cswB d) * cswL d = ofNat K 2 * cswL d + d * d - d + ofNat K 4 := by
        rw [h2, div_mul_cancel (ne_of_gt hL)]
      rw [← hmul]; exact mul_pos hAB hL
    exact mul_pos (ofNat_pos (by decide)) hnum
  have hgain : ofNat K 993 * D * (d * d) -
      ofNat K 1000 * N * ((d + ofNat K 2) * (d + ofNat K 2)) =
      ofNat K 256764 + ofNat K 11271462 * x + ofNat K 4354698 * (x * x) +
      ofNat K 631158 * (x * x * x) + ofNat K 40530 * (x * x * x * x) +
      ofNat K 972 * (x * x * x * x * x) := by
    have hL_eq : cswL d = x * x * x + ofNat K 30 * (x * x) + ofNat K 299 * x + ofNat K 990 := by
      simp only [cswL]; rw [hdx]
      have h10 : ofNat K 11 - 1 = ofNat K 10 := by rw [← ofNat_one, ← ofNat_sub (by decide)]
      have h9 : ofNat K 11 - ofNat K 2 = ofNat K 9 := by rw [← ofNat_sub (by decide)]
      have h1 : x + ofNat K 11 - 1 = x + ofNat K 10 := by grind
      have h2' : x + ofNat K 11 - ofNat K 2 = x + ofNat K 9 := by grind
      rw [h1, h2']
      have c1 : ofNat K 11 + ofNat K 10 + ofNat K 9 = ofNat K 30 := by
        rw [← ofNat_add, ← ofNat_add]
      have c2 : ofNat K 11 * ofNat K 10 + ofNat K 11 * ofNat K 9 + ofNat K 10 * ofNat K 9 =
          ofNat K 299 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add]
      have c3 : ofNat K 11 * ofNat K 10 * ofNat K 9 = ofNat K 990 := by
        rw [← ofNat_mul, ← ofNat_mul]
      grind
    have hD_eq : D = ofNat K 4 * (x * x * x) + ofNat K 122 * (x * x) +
        ofNat K 1238 * x + ofNat K 4188 := by
      simp only [D]; rw [hL_eq, hdx]
      have k1 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
      have k2 : ofNat K 2 * (ofNat K 2 * ofNat K 30 + 1) = ofNat K 122 := by
        rw [← ofNat_mul, ← ofNat_one, ← ofNat_add, ← ofNat_mul]
      have k3 : ofNat K 2 * (ofNat K 2 * ofNat K 299 + (ofNat K 11 + ofNat K 11) - 1) = ofNat K 1238 := by
        have ha : ofNat K 2 * ofNat K 299 + (ofNat K 11 + ofNat K 11) = ofNat K 620 := by
          rw [← ofNat_mul, ← ofNat_add, ← ofNat_add]
        have hb : ofNat K 620 - 1 = ofNat K 619 := by rw [← ofNat_one, ← ofNat_sub (by decide)]
        have hc : ofNat K 2 * ofNat K 619 = ofNat K 1238 := by rw [← ofNat_mul]
        rw [ha, hb, hc]
      have k4 : ofNat K 2 * (ofNat K 2 * ofNat K 990 + ofNat K 11 * ofNat K 11 - ofNat K 11 + ofNat K 4) =
          ofNat K 4188 := by
        have ha : ofNat K 2 * ofNat K 990 + ofNat K 11 * ofNat K 11 = ofNat K 2101 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add]
        have hb : ofNat K 2101 - ofNat K 11 = ofNat K 2090 := by rw [← ofNat_sub (by decide)]
        have hc : ofNat K 2090 + ofNat K 4 = ofNat K 2094 := by rw [← ofNat_add]
        have hd' : ofNat K 2 * ofNat K 2094 = ofNat K 4188 := by rw [← ofNat_mul]
        rw [ha, hb, hc, hd']
      rw [← k1, ← k2, ← k3, ← k4]
      grind
    have hN_eq : N = ofNat K 3 * (x * x * x) + ofNat K 90 * (x * x) +
        ofNat K 897 * x + ofNat K 2976 := by
      simp only [N]; rw [hL_eq]
      have k1 : ofNat K 3 * ofNat K 30 = ofNat K 90 := by rw [← ofNat_mul]
      have k2 : ofNat K 3 * ofNat K 299 = ofNat K 897 := by rw [← ofNat_mul]
      have k3 : ofNat K 3 * (ofNat K 990 + ofNat K 2) = ofNat K 2976 := by
        rw [← ofNat_add, ← ofNat_mul]
      rw [← k1, ← k2, ← k3]
      grind
    have h13 : d + ofNat K 2 = x + ofNat K 13 := by
      have h13' : ofNat K 11 + ofNat K 2 = ofNat K 13 := by rw [← ofNat_add]
      rw [hdx, ← h13']; grind
    have p11 : d * d = x * x + ofNat K 22 * x + ofNat K 121 := by
      have h22 : ofNat K 11 + ofNat K 11 = ofNat K 22 := by rw [← ofNat_add]
      have h121 : ofNat K 11 * ofNat K 11 = ofNat K 121 := by rw [← ofNat_mul]
      rw [hdx, ← h22, ← h121]; grind
    have p13 : (d + ofNat K 2) * (d + ofNat K 2) = x * x + ofNat K 26 * x + ofNat K 169 := by
      have h26 : ofNat K 13 + ofNat K 13 = ofNat K 26 := by rw [← ofNat_add]
      have h169 : ofNat K 13 * ofNat K 13 = ofNat K 169 := by rw [← ofNat_mul]
      rw [h13, ← h26, ← h169]; grind
    rw [hD_eq, hN_eq, p11, p13]
    have c5 : ofNat K 993 * ofNat K 4 - ofNat K 1000 * ofNat K 3 = ofNat K 972 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
    have c4 : ofNat K 993 * (ofNat K 4 * ofNat K 22 + ofNat K 122) -
        ofNat K 1000 * (ofNat K 3 * ofNat K 26 + ofNat K 90) = ofNat K 40530 := by
      rw [← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul,
        ← ofNat_sub (by decide)]
    have c3 : ofNat K 993 * (ofNat K 4 * ofNat K 121 + ofNat K 122 * ofNat K 22 + ofNat K 1238) -
        ofNat K 1000 * (ofNat K 3 * ofNat K 169 + ofNat K 90 * ofNat K 26 + ofNat K 897) =
        ofNat K 631158 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul,
        ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul, ← ofNat_sub (by decide)]
    have c2 : ofNat K 993 * (ofNat K 122 * ofNat K 121 + ofNat K 1238 * ofNat K 22 + ofNat K 4188) -
        ofNat K 1000 * (ofNat K 90 * ofNat K 169 + ofNat K 897 * ofNat K 26 + ofNat K 2976) =
        ofNat K 4354698 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul,
        ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, ← ofNat_mul, ← ofNat_sub (by decide)]
    have c1 : ofNat K 993 * (ofNat K 1238 * ofNat K 121 + ofNat K 4188 * ofNat K 22) -
        ofNat K 1000 * (ofNat K 897 * ofNat K 169 + ofNat K 2976 * ofNat K 26) =
        ofNat K 11271462 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul,
        ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_sub (by decide)]
    have c0 : ofNat K 993 * (ofNat K 4188 * ofNat K 121) -
        ofNat K 1000 * (ofNat K 2976 * ofNat K 169) = ofNat K 256764 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
    rw [← c5, ← c4, ← c3, ← c2, ← c1, ← c0]
    grind
  have hgain_pos : 0 < ofNat K 993 * D * (d * d) -
      ofNat K 1000 * N * ((d + ofNat K 2) * (d + ofNat K 2)) := by
    rw [hgain]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg'
            (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 11271462) hx))
            (mul_nonneg (ofNat_nonneg 4354698) hx2))
          (mul_nonneg (ofNat_nonneg 631158) hx3))
        (mul_nonneg (ofNat_nonneg 40530) hx4))
      (mul_nonneg (ofNat_nonneg 972) hx5)
  have hdne : d ≠ 0 := ne_of_gt hd0
  have h12 : (1 : K) + ofNat K 2 / d = (d + ofNat K 2) / d := by
    rw [show (1 : K) = d / d by rw [div_self hdne], ← add_div]
  rw [h12, cswMu, div_mul_div _ _ _ _ hdne hdne,
    div_mul_div _ _ _ _ (ne_of_gt hDpos) (mul_ne_zero hdne hdne)]
  rw [div_lt_iff (mul_pos hDpos (mul_pos hd0 hd0)), div_mul_eq_mul_div,
    lt_div_iff (ofNat_pos (by decide))]
  have hlt := sub_pos.mp hgain_pos
  have hl : N * ((d + ofNat K 2) * (d + ofNat K 2)) * ofNat K 1000 =
      ofNat K 1000 * N * ((d + ofNat K 2) * (d + ofNat K 2)) := by grind
  have hr : ofNat K 993 * (D * (d * d)) = ofNat K 993 * D * (d * d) := by grind
  rwa [hl, hr]

/-- Regime 1 (`d ≥ 11`) tail bound: `(3/4)^m + (993/1000)^m < 25/27` for all `m ≥ 14`,
and mid-range splice `(1 + (13/11)^n) / 128 < 25/27` for all `n ≤ 27` (v1.36.0, Theorem 2). -/
theorem regime1_tail_and_mid_bounds :
    (∀ m : Nat, 14 ≤ m →
      fpow (ofNat K 3 / ofNat K 4) m + fpow (ofNat K 993 / ofNat K 1000) m <
        ofNat K 25 / ofNat K 27) ∧
    (∀ n : Nat, n ≤ 27 →
      (1 + fpow (ofNat K 13 / ofNat K 11) n) / ofNat K 128 <
        ofNat K 25 / ofNat K 27) := by
  constructor
  · intro m hm
    have h34_le : ofNat K 3 / ofNat K 4 ≤ 1 :=
      (div_le_iff (ofNat_pos (by decide))).mpr (by rw [one_mul']; exact ofNat_le_ofNat (by decide))
    have h993_le : ofNat K 993 / ofNat K 1000 ≤ 1 :=
      (div_le_iff (ofNat_pos (by decide))).mpr (by rw [one_mul']; exact ofNat_le_ofNat (by decide))
    have hmono : fpow (ofNat K 3 / ofNat K 4) m + fpow (ofNat K 993 / ofNat K 1000) m ≤
        fpow (ofNat K 3 / ofNat K 4) 14 + fpow (ofNat K 993 / ofNat K 1000) 14 :=
      add_le_add
        (fpow_anti_of_le_one' (div_nonneg (ofNat_nonneg 3) (ofNat_pos (by decide))) h34_le hm)
        (fpow_anti_of_le_one' (div_nonneg (ofNat_nonneg 993) (ofNat_pos (by decide))) h993_le hm)
    refine lt_of_le_of_lt hmono ?_
    rw [fpow_div_ofNat 3 4 (by decide) 14, fpow_div_ofNat 993 1000 (by decide) 14]
    rw [div_add_div _ _ _ _ (ofNat_ne_zero (by decide)) (ofNat_ne_zero (by decide))]
    rw [div_lt_iff (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))),
      div_mul_eq_mul_div, lt_div_iff (ofNat_pos (by decide))]
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  · intro n hn
    have h13_ge : (1 : K) ≤ ofNat K 13 / ofNat K 11 :=
      (le_div_iff (ofNat_pos (by decide))).mpr (by rw [one_mul']; exact ofNat_le_ofNat (by decide))
    have hmono : (1 + fpow (ofNat K 13 / ofNat K 11) n) / ofNat K 128 ≤
        (1 + fpow (ofNat K 13 / ofNat K 11) 27) / ofNat K 128 :=
      div_le_div_of_nonneg_right (add_le_add_left 1 (fpow_mono_of_one_le' h13_ge hn))
        (ofNat_pos (by decide))
    refine lt_of_le_of_lt hmono ?_
    rw [fpow_div_ofNat 13 11 (by decide) 27]
    rw [show (1 : K) = ofNat K (11 ^ 27) / ofNat K (11 ^ 27) by rw [div_self (ofNat_ne_zero (by decide))]]
    rw [← add_div, div_div _ _ _ (ofNat_ne_zero (by decide)) (ofNat_ne_zero (by decide))]
    rw [div_lt_iff (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))),
      div_mul_eq_mul_div, lt_div_iff (ofNat_pos (by decide))]
    rw [← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

/-- Exact sum-of-squares bound `(1 - 1/d)(1 + 2/d) ≤ 9/8` for all `d ≥ 4`
(v1.36.0, Theorem 2 Regime 2). -/
theorem nonqubit_product_le_nine_eighths {d : K} (hd : ofNat K 4 ≤ d) :
    (1 - 1 / d) * (1 + ofNat K 2 / d) ≤ ofNat K 9 / ofNat K 8 := by
  have hd0 : 0 < d := (csw_d_ge4_aux hd).1
  have hdne : d ≠ 0 := ne_of_gt hd0
  have h1 : (1 - 1 / d) = (d - 1) / d := by rw [show (1 : K) = d / d by rw [div_self hdne], ← sub_div]
  have h2 : (1 + ofNat K 2 / d) = (d + ofNat K 2) / d := by
    rw [show (1 : K) = d / d by rw [div_self hdne], ← add_div]
  rw [h1, h2, div_mul_div _ _ _ _ hdne hdne]
  rw [div_le_iff (mul_pos hd0 hd0), div_mul_eq_mul_div, le_div_iff (ofNat_pos (by decide))]
  apply sub_nonneg.mp
  have hnum : ofNat K 9 * (d * d) - (d - 1) * (d + ofNat K 2) * ofNat K 8 =
      (d - ofNat K 4) * (d - ofNat K 4) := by
    have h2' : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
    have h4' : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
    have h8' : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
    have h9' : ofNat K 9 = ofNat K 8 + 1 := by rw [← ofNat_one, ← ofNat_add]
    grind
  rw [hnum]
  exact sq_nonneg (d - ofNat K 4)

/-- Regime 2 (qutrit-rich, `k ≥ 4j + 6`): full all-`(j, k)` induction proving
`3^(k/2) * 2^(k%2) / (1 + (5/3)^k * (9/8)^j) > 27/25` (v1.36.0, Theorem 2). -/
theorem regime2_qutrit_rich_gap :
    ∀ j k : Nat, 4 * j + 6 ≤ k →
      ofNat K 27 / ofNat K 25 <
        (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2)) /
          (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by
  have h53_pos : (0 : K) < ofNat K 5 / ofNat K 3 :=
    div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  have h98_pos : (0 : K) < ofNat K 9 / ofNat K 8 :=
    div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  suffices hmain : ∀ j k : Nat, 4 * j + 6 ≤ k →
      ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) <
        ofNat K 25 * (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2)) by
    intro j k hjk
    have hden_pos : 0 < 1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j :=
      add_pos' zero_lt_one (mul_pos (fpow_pos' h53_pos k) (fpow_pos' h98_pos j))
    rw [lt_div_iff hden_pos, div_mul_eq_mul_div, div_lt_iff (ofNat_pos (by decide))]
    have hcomm : (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2)) * ofNat K 25 =
        ofNat K 25 * (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2)) := mul_comm _ _
    rw [hcomm]
    exact hmain j k hjk
  have hstep_k : fpow (ofNat K 5 / ofNat K 3) 2 < ofNat K 3 := by
    rw [fpow_div_ofNat 5 3 (by decide) 2, div_lt_iff (ofNat_pos (by decide)), ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  have hstep_j : fpow (ofNat K 5 / ofNat K 3) 4 * (ofNat K 9 / ofNat K 8) < ofNat K 9 := by
    rw [fpow_div_ofNat 5 3 (by decide) 4,
      div_mul_div _ _ _ _ (ofNat_ne_zero (by decide)) (ofNat_ne_zero (by decide)),
      div_lt_iff (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))),
      ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  have hbase6 : ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) 6 * fpow (ofNat K 9 / ofNat K 8) 0) <
      ofNat K 25 * (fpow (ofNat K 3) (6 / 2) * fpow (ofNat K 2) (6 % 2)) := by
    rw [fpow_div_ofNat 5 3 (by decide) 6]
    have hrhs : ofNat K 25 * (fpow (ofNat K 3) (6 / 2) * fpow (ofNat K 2) (6 % 2)) = ofNat K 675 := by
      simp only [fpow, one_mul', mul_one, ← ofNat_mul]
    rw [hrhs, show fpow (ofNat K 9 / ofNat K 8) 0 = 1 from rfl, mul_one]
    rw [show (1 : K) = ofNat K (3 ^ 6) / ofNat K (3 ^ 6) by rw [div_self (ofNat_ne_zero (by decide))],
      ← add_div, mul_div_assoc, div_lt_iff (ofNat_pos (by decide)),
      ← ofNat_add, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  have hbase7 : ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) 7 * fpow (ofNat K 9 / ofNat K 8) 0) <
      ofNat K 25 * (fpow (ofNat K 3) (7 / 2) * fpow (ofNat K 2) (7 % 2)) := by
    rw [fpow_div_ofNat 5 3 (by decide) 7]
    have hrhs : ofNat K 25 * (fpow (ofNat K 3) (7 / 2) * fpow (ofNat K 2) (7 % 2)) = ofNat K 1350 := by
      simp only [fpow, one_mul', ← ofNat_mul]
    rw [hrhs, show fpow (ofNat K 9 / ofNat K 8) 0 = 1 from rfl, mul_one]
    rw [show (1 : K) = ofNat K (3 ^ 7) / ofNat K (3 ^ 7) by rw [div_self (ofNat_ne_zero (by decide))],
      ← add_div, mul_div_assoc, div_lt_iff (ofNat_pos (by decide)),
      ← ofNat_add, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  have hstep2 : ∀ j k : Nat,
      ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) <
        ofNat K 25 * (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2)) →
      ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) (k + 2) * fpow (ofNat K 9 / ofNat K 8) j) <
        ofNat K 25 * (fpow (ofNat K 3) ((k + 2) / 2) * fpow (ofNat K 2) ((k + 2) % 2)) := by
    intro j k ih
    have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
    have hmod : (k + 2) % 2 = k % 2 := by omega
    rw [hdiv, hmod, fpow_add' _ k 2]
    have h1 : 1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 5 / ofNat K 3) 2 *
        fpow (ofNat K 9 / ofNat K 8) j <
        ofNat K 3 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by
      have ha : (1 : K) < ofNat K 3 := by rw [← ofNat_one]; exact ofNat_lt_ofNat (by decide)
      have hb : fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 5 / ofNat K 3) 2 *
          fpow (ofNat K 9 / ofNat K 8) j <
          ofNat K 3 * (fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by
        have hpos := mul_pos (fpow_pos' h53_pos k) (fpow_pos' h98_pos j)
        have hmul := mul_lt_mul_of_pos_right hstep_k hpos
        have hl : fpow (ofNat K 5 / ofNat K 3) 2 *
            (fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) =
            fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 5 / ofNat K 3) 2 *
            fpow (ofNat K 9 / ofNat K 8) j := by grind
        rwa [hl] at hmul
      have hsum := lt_trans (add_lt_add_right _ ha) (add_lt_add_left _ hb)
      have hr : ofNat K 3 + ofNat K 3 * (fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) =
          ofNat K 3 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by grind
      rwa [hr] at hsum
    have h2 := mul_lt_mul_of_pos_left h1 (ofNat_pos (K := K) (n := 27) (by decide))
    have h3 := mul_lt_mul_of_pos_left ih (ofNat_pos (K := K) (n := 3) (by decide))
    have hl : ofNat K 27 * (ofNat K 3 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j)) =
        ofNat K 3 * (ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j)) := by grind
    have hr : ofNat K 3 * (ofNat K 25 * (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2))) =
        ofNat K 25 * (fpow (ofNat K 3) (k / 2 + 1) * fpow (ofNat K 2) (k % 2)) := by
      simp only [fpow]; grind
    rw [hl] at h2; rw [hr] at h3
    exact lt_trans h2 h3
  have hstep4 : ∀ j k : Nat,
      ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) <
        ofNat K 25 * (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2)) →
      ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) (k + 4) * fpow (ofNat K 9 / ofNat K 8) (j + 1)) <
        ofNat K 25 * (fpow (ofNat K 3) ((k + 4) / 2) * fpow (ofNat K 2) ((k + 4) % 2)) := by
    intro j k ih
    have hdiv : (k + 4) / 2 = k / 2 + 2 := by omega
    have hmod : (k + 4) % 2 = k % 2 := by omega
    rw [hdiv, hmod, fpow_add' (ofNat K 3) (k / 2) 2, fpow_add' _ k 4]
    have h3sq : fpow (ofNat K 3) 2 = ofNat K 9 := by
      simp only [fpow, one_mul', ← ofNat_mul]
    rw [h3sq]
    have h1 : 1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 5 / ofNat K 3) 4 *
        fpow (ofNat K 9 / ofNat K 8) (j + 1) <
        ofNat K 9 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by
      have ha : (1 : K) < ofNat K 9 := by rw [← ofNat_one]; exact ofNat_lt_ofNat (by decide)
      have hb : fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 5 / ofNat K 3) 4 *
          fpow (ofNat K 9 / ofNat K 8) (j + 1) <
          ofNat K 9 * (fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by
        have hpos := mul_pos (fpow_pos' h53_pos k) (fpow_pos' h98_pos j)
        have hmul := mul_lt_mul_of_pos_right hstep_j hpos
        have hl : (fpow (ofNat K 5 / ofNat K 3) 4 * (ofNat K 9 / ofNat K 8)) *
            (fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) =
            fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 5 / ofNat K 3) 4 *
            fpow (ofNat K 9 / ofNat K 8) (j + 1) := by
          simp only [fpow]; grind
        rwa [hl] at hmul
      have hsum := lt_trans (add_lt_add_right _ ha) (add_lt_add_left _ hb)
      have hr : ofNat K 9 + ofNat K 9 * (fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) =
          ofNat K 9 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j) := by grind
      rwa [hr] at hsum
    have h2 := mul_lt_mul_of_pos_left h1 (ofNat_pos (K := K) (n := 27) (by decide))
    have h3 := mul_lt_mul_of_pos_left ih (ofNat_pos (K := K) (n := 9) (by decide))
    have hl : ofNat K 27 * (ofNat K 9 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j)) =
        ofNat K 9 * (ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) k * fpow (ofNat K 9 / ofNat K 8) j)) := by grind
    have hr : ofNat K 9 * (ofNat K 25 * (fpow (ofNat K 3) (k / 2) * fpow (ofNat K 2) (k % 2))) =
        ofNat K 25 * (fpow (ofNat K 3) (k / 2) * ofNat K 9 * fpow (ofNat K 2) (k % 2)) := by grind
    rw [hl] at h2; rw [hr] at h3
    exact lt_trans h2 h3
  have hj0 : ∀ m : Nat,
      ofNat K 27 * (1 + fpow (ofNat K 5 / ofNat K 3) (6 + m) * fpow (ofNat K 9 / ofNat K 8) 0) <
        ofNat K 25 * (fpow (ofNat K 3) ((6 + m) / 2) * fpow (ofNat K 2) ((6 + m) % 2)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => exact hbase6
      | 1 => exact hbase7
      | n + 2 =>
        have hprev := ih n (by omega)
        exact hstep2 0 (6 + n) hprev
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hj0 m
  | succ j ih =>
    intro k hk
    have hk4 : 4 * j + 6 ≤ k - 4 := by omega
    have hkeq : k = (k - 4) + 4 := by omega
    rw [hkeq]
    exact hstep4 j (k - 4) (ih (k - 4) hk4)

end FinitePurityV136

end WHTensorNorm
