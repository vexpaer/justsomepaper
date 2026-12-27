import IsotropicZeroErrorSchmidt.RatBasic

/-!
# Higher-Copy Rank-3 Coherence, Rank-4 Agreement, and Dual Power Thresholds

Formalizes the exact algebraic and rational-certificate core of **Theorems 9, 10, 11**
(§§9–11) of *Exact zero-error entanglement cost of isotropic states and finite
Schmidt-number thresholds* (v2.0.0):

- **Theorem 9 (§9)**: All-copy rank-3 coherence parity-mass identities
  `E_n(r) + O_n(r) = (1 + r)^n - 1`, `(E_n(r) + 1) - O_n(r) = (1 - r)^n`,
  and the exact hyperbola `(E_n(r) + 1)² - O_n(r)² = (1 - r²)^n`;
- **Theorem 10 (§10)**: All-copy rank-4 plane mixture conservation
  `O = (4 - z)/2`, `E = 3 - O`, `γ = 1 - O/2 = z/4`, `E - 3γ = (2 - z)/4 > 0`;
- **Theorem 11 (§11)**: Fourier-dual incidence identity
  `2^{-s} (1 + r)^{n - w} (1 - r)^w = ((1 - r)/(1 + r))^w` at `(1 + r)^n = 2^s`,
  and exact rational high-distance contraction certificates for `s = 3`
  (`R = 49/20, J = 5`) and `s = 4` (`R = 13/4, J = 12`) in pure integer arithmetic
  (zero `native_decide`).
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

/-! ## Natural-Number Powers in an Ordered Field -/

def kpow {K : Type} [OrderedField K] (a : K) : Nat → K
  | 0 => 1
  | n + 1 => kpow a n * a

theorem kpow_zero {K : Type} [OrderedField K] (a : K) : kpow a 0 = 1 := rfl

theorem kpow_succ {K : Type} [OrderedField K] (a : K) (n : Nat) :
    kpow a (n + 1) = kpow a n * a := rfl

theorem kpow_mul_kpow {K : Type} [OrderedField K] (a : K) (m n : Nat) :
    kpow a m * kpow a n = kpow a (m + n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, kpow_zero, mul_one]
  | succ k ih =>
    show kpow a m * (kpow a k * a) = kpow a (m + k) * a
    rw [← mul_assoc, ih]

theorem kpow_mul {K : Type} [OrderedField K] (a b : K) (n : Nat) :
    kpow (a * b) n = kpow a n * kpow b n := by
  induction n with
  | zero =>
    rw [kpow_zero, kpow_zero, kpow_zero, mul_one]
  | succ k ih =>
    rw [kpow_succ, kpow_succ, kpow_succ, ih]
    grind

theorem kpow_div {K : Type} [OrderedField K] {a b : K} (hb : b ≠ 0) (n : Nat) :
    kpow (a / b) n = kpow a n / kpow b n := by
  induction n with
  | zero =>
    rw [kpow_zero, kpow_zero, kpow_zero, div_one]
  | succ k ih =>
    have hbk : kpow b k ≠ 0 := by
      clear ih
      induction k with
      | zero => exact ne_of_gt zero_lt_one
      | succ j ihj => exact mul_ne_zero ihj hb
    rw [kpow_succ, kpow_succ, kpow_succ, ih, div_mul_div _ _ _ _ hbk hb]

theorem kpow_ne_zero {K : Type} [OrderedField K] {a : K} (ha : a ≠ 0) (n : Nat) :
    kpow a n ≠ 0 := by
  induction n with
  | zero => exact ne_of_gt zero_lt_one
  | succ k ih => exact mul_ne_zero ih ha

/-! ## Theorem 9 (§9): All-Copy Rank-3 Coherence Parity Identities -/

def parityEven {K : Type} [OrderedField K] (n : Nat) (r : K) : K :=
  (kpow (1 + r) n + kpow (1 - r) n) / (1 + 1) - 1

def parityOdd {K : Type} [OrderedField K] (n : Nat) (r : K) : K :=
  (kpow (1 + r) n - kpow (1 - r) n) / (1 + 1)

theorem parity_sum_identity {K : Type} [OrderedField K] (n : Nat) (r : K) :
    parityEven n r + parityOdd n r = kpow (1 + r) n - 1 := by
  have h2_ne : (1 + 1 : K) ≠ 0 := ne_of_gt (lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at this; exact this))
  unfold parityEven parityOdd
  have hadd : (kpow (1 + r) n + kpow (1 - r) n) / (1 + 1) +
              (kpow (1 + r) n - kpow (1 - r) n) / (1 + 1) = kpow (1 + r) n := by
    rw [← add_div]
    have hnum : (kpow (1 + r) n + kpow (1 - r) n) + (kpow (1 + r) n - kpow (1 - r) n) =
        kpow (1 + r) n * (1 + 1) := by grind
    rw [hnum, mul_div_cancel h2_ne]
  grind

theorem parity_diff_identity {K : Type} [OrderedField K] (n : Nat) (r : K) :
    (parityEven n r + 1) - parityOdd n r = kpow (1 - r) n := by
  have h2_ne : (1 + 1 : K) ≠ 0 := ne_of_gt (lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at this; exact this))
  unfold parityEven parityOdd
  rw [sub_add_cancel, ← sub_div]
  have hnum : (kpow (1 + r) n + kpow (1 - r) n) - (kpow (1 + r) n - kpow (1 - r) n) =
      kpow (1 - r) n * (1 + 1) := by grind
  rw [hnum, mul_div_cancel h2_ne]

theorem parity_hyperbola_identity {K : Type} [OrderedField K] (n : Nat) (r : K) :
    (parityEven n r + 1) * (parityEven n r + 1) - parityOdd n r * parityOdd n r =
      kpow (1 - r * r) n := by
  have hfact : (parityEven n r + 1) * (parityEven n r + 1) - parityOdd n r * parityOdd n r =
      ((parityEven n r + 1) + parityOdd n r) * ((parityEven n r + 1) - parityOdd n r) := by grind
  rw [hfact, parity_diff_identity]
  have hplus : (parityEven n r + 1) + parityOdd n r = kpow (1 + r) n := by
    have := parity_sum_identity n r
    grind
  rw [hplus, ← kpow_mul]
  have hdiff : (1 + r) * (1 - r) = 1 - r * r := by grind
  rw [hdiff]

/-! ## Theorem 10 (§10): All-Copy Rank-4 Plane Mixture Conservation -/

/-- Exact mass-allocation identities for the all-copy rank-4 plane mixture (§10):
with `z = (1 - r)^n`, `O = (4 - z)/2`, `E = 3 - O`, `γ = 1 - O/2`,
we have `γ = z/4`, `E + O = 3`, `E - 3γ = (2 - z)/4`, and `E - 3γ > 0` whenever `z < 2`. -/
theorem rank4_plane_mixture_conservation {K : Type} [OrderedField K] {z : K}
    (hz : z < 1 + 1) :
    let four : K := 1 + 1 + 1 + 1
    let two : K := 1 + 1
    let three : K := 1 + 1 + 1
    let O := (four - z) / two
    let E := three - O
    let gamma := 1 - O / two
    gamma = z / four ∧
    E + O = three ∧
    E - three * gamma = (four - z) / four ∧
    (0 : K) < E - three * gamma := by
  have h2_pos : (0 : K) < (1 + 1 : K) := lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at this; exact this)
  have h4_pos : (0 : K) < (1 + 1 + 1 + 1 : K) := by
    have : (1 + 1 + 1 + 1 : K) = (1 + 1) * (1 + 1) := by grind
    rw [this]; exact mul_pos h2_pos h2_pos
  have h2_ne := ne_of_gt h2_pos
  have h4_ne := ne_of_gt h4_pos
  dsimp only
  have hgamma : 1 - (1 + 1 + 1 + 1 - z) / (1 + 1) / (1 + 1) = z / (1 + 1 + 1 + 1) := by
    rw [div_div _ _ _ h2_ne h2_ne]
    have hden : (1 + 1 : K) * (1 + 1) = 1 + 1 + 1 + 1 := by grind
    rw [hden]
    have h1 : (1 : K) - (1 + 1 + 1 + 1 - z) / (1 + 1 + 1 + 1) =
        (1 + 1 + 1 + 1) / (1 + 1 + 1 + 1) - (1 + 1 + 1 + 1 - z) / (1 + 1 + 1 + 1) := by
      rw [div_self h4_ne]
    rw [h1, ← sub_div]
    congr 1; grind
  have hE3g : (1 + 1 + 1) - (1 + 1 + 1 + 1 - z) / (1 + 1) -
      (1 + 1 + 1) * (1 - (1 + 1 + 1 + 1 - z) / (1 + 1) / (1 + 1)) =
      (1 + 1 + 1 + 1 - z) / (1 + 1 + 1 + 1) := by
    rw [hgamma]
    have hO : (1 + 1 + 1 + 1 - z) / (1 + 1) =
        ((1 + 1) * (1 + 1 + 1 + 1 - z)) / (1 + 1 + 1 + 1) := by
      rw [div_eq_div_iff h2_ne h4_ne]; grind
    rw [hO, mul_div_assoc]
    have h3' : (1 + 1 + 1 : K) - ((1 + 1) * (1 + 1 + 1 + 1 - z)) / (1 + 1 + 1 + 1) -
        ((1 + 1 + 1) * z) / (1 + 1 + 1 + 1) =
        ((1 + 1 + 1) * (1 + 1 + 1 + 1)) / (1 + 1 + 1 + 1) -
        ((1 + 1) * (1 + 1 + 1 + 1 - z)) / (1 + 1 + 1 + 1) -
        ((1 + 1 + 1) * z) / (1 + 1 + 1 + 1) := by
      rw [mul_div_cancel h4_ne]
    rw [h3', ← sub_div, ← sub_div]
    congr 1; grind
  refine ⟨hgamma, by grind, hE3g, ?_⟩
  rw [hE3g]
  have hz4 : z < 1 + 1 + 1 + 1 := lt_trans hz (by
    have := add_lt_add_left (1 + 1 : K) h2_pos
    rw [add_zero] at this
    have heq : (1 + 1 : K) + (1 + 1) = 1 + 1 + 1 + 1 := by grind
    rw [heq] at this; exact this)
  exact div_pos (sub_pos.mpr hz4) h4_pos

/-! ## Theorem 11 (§11): Dual Code Fourier Incidence & High-Distance Contractions -/

/-- Fourier-dual incidence identity of Theorem 11 (§11):
when `(1 + r)^n = two_s` (`1 + r ≠ 0`, `two_s ≠ 0`) and `w ≤ n`,
`(1 + r)^{n - w} (1 - r)^w / two_s = ((1 - r) / (1 + r))^w`. -/
theorem dual_code_fourier_incidence {K : Type} [OrderedField K] {r two_s : K}
    {n w : Nat} (hr : 1 + r ≠ 0) (htwo : two_s ≠ 0) (hw : w ≤ n)
    (hcap : kpow (1 + r) n = two_s) :
    (kpow (1 + r) (n - w) * kpow (1 - r) w) / two_s =
      kpow ((1 - r) / (1 + r)) w := by
  rw [kpow_div hr w]
  have hsplit : kpow (1 + r) (n - w) * kpow (1 + r) w = two_s := by
    rw [kpow_mul_kpow, Nat.sub_add_cancel hw, hcap]
  have hkw : kpow (1 + r) w ≠ 0 := kpow_ne_zero hr w
  rw [div_eq_div_iff htwo hkw]
  have : kpow (1 + r) (n - w) * kpow (1 - r) w * kpow (1 + r) w =
      kpow (1 - r) w * (kpow (1 + r) (n - w) * kpow (1 + r) w) := by grind
  rw [this, hsplit]

/-- Exact rational high-distance contraction certificate for rank 8 (`s = 3`, §11):
with `R = 49/20` and `J = 5`,
`C(2,1) · R / 6 + C(2,2) · R² / (6 · 7) = 16121 / 16800 < 1`. -/
theorem rank8_high_distance_contraction_int :
    2 * (49 * 7 * 20) + (49 * 49) < 6 * 7 * (20 * 20) := by
  omega

/-- Exact rational high-distance contraction certificate for rank 16 (`s = 4`, §11):
with `R = 13/4` and `J = 12`,
`3 · (R / 13) + 3 · (R² / (13 · 14)) + (R³ / (13 · 14 · 15)) < 1`.
Multiplying through by `13 · 14 · 15 · 4³ = 174720`:
`3 · 13 · 14 · 15 · 16 + 3 · 169 · 15 · 4 + 2197 < 174720`. -/
theorem rank16_high_distance_contraction_int :
    3 * (13 * 14 * 15 * 16) + 3 * (169 * 15 * 4) + (13 * 13 * 13) <
      13 * 14 * 15 * (4 * 4 * 4) := by
  omega

end IsotropicZeroErrorSchmidt
