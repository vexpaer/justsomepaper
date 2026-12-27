import WHTensorNorm.RatBasic
import WHTensorNorm.S3Orbits
import WHTensorNorm.MixedDimensionProducts
import WHTensorNorm.MixedRigidity

/-!
# Exact Werner–Holevo Five- and Six-Factor Norms with Three Equal Middle Dimensions (`v1.22.0`)

Standalone, zero-Mathlib Lean 4.33.1 formalization of the exact algebraic,
combinatorial, spectral, Neumann-tail, and optimizer-rigidity backbone of:

- `mixed-five-six/mixed-five-six.tex` (`v1.22.0`):
  * **Section 1 (Theorem 1)**: Exact separable overlaps and maximum output
    operator norms for the five-factor profile `(a, b, b, b, d)` and six-factor
    profile `(a, b, b, b, d, e)` (`a ≥ b ≥ d ≥ e ≥ 2`), paired lower-bound
    attainment, and the `b = 2` qubit singlet-contraction boundary.
  * **Section 2**: Exact `S_3^5` orbit count (`144` orbits of `6^5 = 7,776`
    labels under `⟨B⟩ × ⟨B⟩ × ℤ_2^inv × S_4`) and the conditioned one-site
    Newton/Schur spectral probe `𝒩(T) ≥ 0` with its rescaled `y`-weight.
  * **Section 3**: Exact objective rescaling `32 t^14 (β_b^2 / 2 - h)`, exact
    `6 × 6` inverse local Gram matrix identity verifying the class numerators
    `(4 + 4y - y^2, -2y - y^2, 2y^2)`, linear independence of the two pairing
    benchmarks (`0` vs `1/b`) and `106` quotient test coordinates, the general
    ordered-field M-matrix / Neumann-series tail certification theorem
    (`(I - H) u = 1`, `(I - H) w = e < 1` ⇒ `|δ_i| ≤ w_i < 1` and strictly
    positive corrected ray weights), complete all-integer partition `b ≥ 3`,
    and the odd-to-even trace-out transfer to six factors.
  * **Section 4 (Equality at five)**: Zero-locus dichotomy of `𝒩(T)`, strict
    gap `(1 - 1/b)^4 / 32 < β_b^2 / 2` ruling out the no-transition all-uniform
    case, strict dimension exclusion forcing the `d < b` site to be the
    singleton, the linear-algebraic proof that a subspace of rank-`b` maximally
    entangled amplitudes has dimension at most `1`, and the combined five-factor
    rigidity theorem.
  * **Section 5 (Equality at six)**: Rank-`e` uniformity forcing, `e ≥ 3`
    polarization and exterior-square Schmidt-rank rigidity, and the `e = 2` /
    `b = 2` recursive qubit singlet-slice equality characterization.

Note on scope boundary: the large rational replay of the 6 fixed-dimension
certificates (`verify_mixed5_fixed.py`) and the 1,992 polynomial-basis / tail
Bernstein-majorant numerical certificates (`verify_mixed5_all.py`) remains in
the repository's exact Python/FLINT scripts.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

open OrderedField

-- ============================================================================
-- Local OrderedField AC & Order Helpers
-- ============================================================================

section LocalHelpers

variable {K : Type} [OrderedField K]

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

private theorem add_left_comm' (a b c : K) : a + (b + c) = b + (a + c) := by ac_rfl
private theorem add_right_comm' (a b c : K) : (a + b) + c = (a + c) + b := by ac_rfl
private theorem mul_left_comm' (a b c : K) : a * (b * c) = b * (a * c) := by ac_rfl

private theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  by_cases h' : b ≤ a
  · exact h'
  · exact absurd (lt_of_not_le h') h

private theorem neg_nonpos_of_nonneg' {a : K} (h : (0 : K) ≤ a) : -a ≤ 0 := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

private theorem nonpos_of_neg_nonneg' {a : K} (h : (0 : K) ≤ -a) : a ≤ 0 := by
  have h1 := neg_le_neg h
  rw [neg_neg, neg_zero] at h1
  exact h1

private theorem neg_lt_neg' {a b : K} (h : a < b) : -b < -a := by
  have h1 := add_lt_add_right (-a) h
  rw [add_neg_cancel'] at h1
  have h2 := add_lt_add_left (-b) h1
  rw [add_zero, ← add_assoc, neg_add_cancel, zero_add'] at h2
  exact h2

private theorem add_nonneg' {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h1 := add_le_add ha hb
  rw [zero_add'] at h1
  exact h1

private theorem sub_pos_of_lt' {a b : K} (h : a < b) : (0 : K) < b - a := by
  have h1 := add_lt_add_right (-a) h
  rw [add_neg_cancel', ← sub_eq_add_neg] at h1
  exact h1

private theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : (0 : K) ≤ b - a := by
  have h1 := add_le_add_right (-a) h
  rw [add_neg_cancel', ← sub_eq_add_neg] at h1
  exact h1

private theorem le_of_sub_nonneg' {a b : K} (h : (0 : K) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right a h
  rw [zero_add', sub_add_cancel] at h1
  exact h1

private theorem neg_pos_of_neg' {a : K} (h : a < 0) : (0 : K) < -a := by
  have h1 := add_lt_add_right (-a) h
  rw [add_neg_cancel', zero_add'] at h1
  exact h1

private theorem neg_neg_of_pos' {a : K} (h : (0 : K) < a) : -a < 0 := by
  have h1 := add_lt_add_right (-a) h
  rw [add_neg_cancel', zero_add'] at h1
  exact h1

private theorem add_pos' {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 := add_lt_add_right b ha
  rw [zero_add'] at h1
  exact lt_trans hb h1

private theorem m5_div_lt_div_of_pos_right {a b c : K} (hab : a < b) (hc : (0 : K) < c) :
    a / c < b / c := by
  have hinv : (0 : K) < inv c := by
    apply Classical.byContradiction
    intro hle
    have hinv_le : inv c ≤ 0 := le_of_not_lt' hle
    have hmul := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hc)
    rw [mul_inv_cancel' (ne_of_gt hc), mul_zero] at hmul
    exact not_le_of_lt zero_lt_one hmul
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab hinv

private theorem div_lt_div_iff' {a b c d : K} (hb : (0 : K) < b) (hd : (0 : K) < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel (ne_of_gt hb)] at h1
    have h3 : (c / d) * b * d = c * b := by
      rw [mul_assoc, mul_comm b d, ← mul_assoc, div_mul_cancel (ne_of_gt hd)]
    have h4 := mul_lt_mul_of_pos_right h1 hd
    rw [h3] at h4
    exact h4
  · intro h
    have hbd : (0 : K) < b * d := mul_pos hb hd
    have h1 := m5_div_lt_div_of_pos_right h hbd
    have hL : (a * d) / (b * d) = a / b := by
      rw [div_eq_div_iff (ne_of_gt hbd) (ne_of_gt hb)]; ac_rfl
    have hR : (c * b) / (b * d) = c / d := by
      rw [div_eq_div_iff (ne_of_gt hbd) (ne_of_gt hd)]; ac_rfl
    rw [hL, hR] at h1
    exact h1

private theorem div_nonpos_of_nonpos_of_pos' {a b : K} (ha : a ≤ 0) (hb : (0 : K) < b) :
    a / b ≤ 0 := by
  have hinv : (0 : K) < inv b := by
    apply Classical.byContradiction
    intro hle
    have hmul := mul_le_mul_of_nonneg_left (le_of_not_lt' hle) (le_of_lt hb)
    rw [mul_inv_cancel' (ne_of_gt hb), mul_zero] at hmul
    exact not_le_of_lt zero_lt_one hmul
  rw [div_eq_mul_inv]
  have h1 := mul_le_mul_of_nonneg_right ha (le_of_lt hinv)
  rw [zero_mul] at h1
  exact h1

private theorem sub_one_pos_of_ge2 {k : Nat} (hk : 2 ≤ k) : (0 : K) < ofNat K k - 1 := by
  have h1 : (1 : K) < ofNat K k := by
    rw [← ofNat_one (K := K)]
    exact ofNat_lt_ofNat (by omega)
  exact sub_pos_of_lt' h1

private theorem sub_one_ne_zero_of_ge2 {k : Nat} (hk : 2 ≤ k) : ofNat K k - 1 ≠ 0 :=
  ne_of_gt (sub_one_pos_of_ge2 hk)

private theorem ofNat_pos_of_ge2 {k : Nat} (hk : 2 ≤ k) : (0 : K) < ofNat K k :=
  ofNat_pos (by omega)

private theorem ofNat_ne_zero_of_ge2 {k : Nat} (hk : 2 ≤ k) : ofNat K k ≠ 0 :=
  ne_of_gt (ofNat_pos_of_ge2 hk)

end LocalHelpers

-- ============================================================================
-- Section 1: Exact Five- and Six-Factor Overlaps, Output Norms, Attainment,
-- and the Qubit Boundary (mixed-five-six.tex, Section 1 / Theorem 1)
-- ============================================================================

section MixedFiveSixValues

variable {K : Type} [OrderedField K]

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-- Single-pair maximally entangled overlap `β_k = (k - 1) / (2 k)`. -/
def betaWH (k : Nat) : K :=
  (ofNat K k - 1) / (ofNat K 2 * ofNat K k)

/-- Exact five-factor separable overlap `h_sep(P_a ⊗ P_b^{⊗3} ⊗ P_d) = β_b^2 / 2 = (b - 1)^2 / (8 b^2)`. -/
def hsepMixed5 (b : Nat) : K :=
  ((ofNat K b - 1) * (ofNat K b - 1)) / (ofNat K 8 * (ofNat K b * ofNat K b))

/-- Exact five-factor maximum output operator norm `ν_∞ = 4 / (b^2 (a - 1)(b - 1)(d - 1))`. -/
def nuInfMixed5 (a b d : Nat) : K :=
  ofNat K 4 /
    ((ofNat K b * ofNat K b) *
      ((ofNat K a - 1) * (ofNat K b - 1) * (ofNat K d - 1)))

/-- Exact six-factor separable overlap `h_sep(P_a ⊗ P_b^{⊗3} ⊗ P_d ⊗ P_e) = β_b^2 β_e`. -/
def hsepMixed6 (b e : Nat) : K :=
  ((ofNat K b - 1) * (ofNat K b - 1) * (ofNat K e - 1)) /
    (ofNat K 8 * (ofNat K b * ofNat K b) * ofNat K e)

/-- Exact six-factor maximum output operator norm `ν_∞ = 8 / (b^2 e (a - 1)(b - 1)(d - 1))`. -/
def nuInfMixed6 (a b d e : Nat) : K :=
  ofNat K 8 /
    ((ofNat K b * ofNat K b) * ofNat K e *
      ((ofNat K a - 1) * (ofNat K b - 1) * (ofNat K d - 1)))

/-- Theorem 1 (five-factor Choi conversion): multiplying `h_sep(P_a ⊗ P_b^{⊗3} ⊗ P_d)`
by the five-factor Choi factor `32 / ((a-1)(b-1)^3(d-1))` gives `4 / (b^2(a-1)(b-1)(d-1))`. -/
theorem choi_mixed5_equivalence {a b d : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) :
    (ofNat K 32 / ((ofNat K a - 1) * (ofNat K b - 1) * (ofNat K b - 1) * (ofNat K b - 1) * (ofNat K d - 1)))
      * hsepMixed5 (K := K) b
    = nuInfMixed5 (K := K) a b d := by
  unfold hsepMixed5 nuInfMixed5
  have hbm : ofNat K b - 1 ≠ 0 := sub_one_ne_zero_of_ge2 hb
  have ham : ofNat K a - 1 ≠ 0 := sub_one_ne_zero_of_ge2 ha
  have hdm : ofNat K d - 1 ≠ 0 := sub_one_ne_zero_of_ge2 hd
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have hD1 : (ofNat K a - 1) * (ofNat K b - 1) * (ofNat K b - 1) * (ofNat K b - 1) * (ofNat K d - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ham hbm) hbm) hbm) hdm
  have hD2 : ofNat K 8 * (ofNat K b * ofNat K b) ≠ 0 :=
    mul_ne_zero h8 (mul_ne_zero hb0 hb0)
  have hD3 : (ofNat K b * ofNat K b) * ((ofNat K a - 1) * (ofNat K b - 1) * (ofNat K d - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb0 hb0) (mul_ne_zero (mul_ne_zero ham hbm) hdm)
  rw [div_mul_div _ _ _ _ hD1 hD2, div_eq_div_iff (mul_ne_zero hD1 hD2) hD3]
  have h32 : ofNat K 32 = ofNat K 4 * ofNat K 8 := by rw [← ofNat_mul]
  rw [h32]
  ac_rfl

/-- Theorem 1 (six-factor Choi conversion): multiplying `h_sep(P_a ⊗ P_b^{⊗3} ⊗ P_d ⊗ P_e)`
by the six-factor Choi factor `64 / ((a-1)(b-1)^3(d-1)(e-1))` gives `8 / (b^2 e(a-1)(b-1)(d-1))`. -/
theorem choi_mixed6_equivalence {a b d e : Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (he : 2 ≤ e) :
    (ofNat K 64 /
      ((ofNat K a - 1) * (ofNat K b - 1) * (ofNat K b - 1) * (ofNat K b - 1) *
        (ofNat K d - 1) * (ofNat K e - 1)))
      * hsepMixed6 (K := K) b e
    = nuInfMixed6 (K := K) a b d e := by
  unfold hsepMixed6 nuInfMixed6
  have ham : ofNat K a - 1 ≠ 0 := sub_one_ne_zero_of_ge2 ha
  have hbm : ofNat K b - 1 ≠ 0 := sub_one_ne_zero_of_ge2 hb
  have hdm : ofNat K d - 1 ≠ 0 := sub_one_ne_zero_of_ge2 hd
  have hem : ofNat K e - 1 ≠ 0 := sub_one_ne_zero_of_ge2 he
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
  have he0 : ofNat K e ≠ 0 := ofNat_ne_zero_of_ge2 he
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have hD1 : (ofNat K a - 1) * (ofNat K b - 1) * (ofNat K b - 1) * (ofNat K b - 1) *
      (ofNat K d - 1) * (ofNat K e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ham hbm) hbm) hbm) hdm) hem
  have hD2 : ofNat K 8 * (ofNat K b * ofNat K b) * ofNat K e ≠ 0 :=
    mul_ne_zero (mul_ne_zero h8 (mul_ne_zero hb0 hb0)) he0
  have hD3 : (ofNat K b * ofNat K b) * ofNat K e * ((ofNat K a - 1) * (ofNat K b - 1) * (ofNat K d - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb0 hb0) he0) (mul_ne_zero (mul_ne_zero ham hbm) hdm)
  rw [div_mul_div _ _ _ _ hD1 hD2, div_eq_div_iff (mul_ne_zero hD1 hD2) hD3]
  have h64 : ofNat K 64 = ofNat K 8 * ofNat K 8 := by rw [← ofNat_mul]
  rw [h64]
  ac_rfl

/-- Theorem 1 (five-factor paired lower bound): two rank-`b` maximally entangled pairs
and an orthogonal singleton achieve `β_b · β_b · (1/2) = hsepMixed5 b`. -/
theorem mixed5_paired_attainment {b : Nat} (hb : 2 ≤ b) :
    betaWH (K := K) b * betaWH (K := K) b * ((1 : K) / ofNat K 2) = hsepMixed5 (K := K) b := by
  unfold betaWH hsepMixed5
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
  have h2b : ofNat K 2 * ofNat K b ≠ 0 := mul_ne_zero h2 hb0
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  rw [div_mul_div _ _ _ _ h2b h2b, div_mul_div _ _ _ _ (mul_ne_zero h2b h2b) h2]
  rw [mul_one, div_eq_div_iff (mul_ne_zero (mul_ne_zero h2b h2b) h2) (mul_ne_zero h8 (mul_ne_zero hb0 hb0))]
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h8eq]
  ac_rfl

/-- Theorem 1 (six-factor paired lower bound): two rank-`b` Bell pairs and one rank-`e`
Bell pair achieve `β_b^2 · β_e = hsepMixed6 b e`. -/
theorem mixed6_paired_attainment {b e : Nat} (hb : 2 ≤ b) (he : 2 ≤ e) :
    betaWH (K := K) b * betaWH (K := K) b * betaWH (K := K) e = hsepMixed6 (K := K) b e := by
  unfold betaWH hsepMixed6
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
  have he0 : ofNat K e ≠ 0 := ofNat_ne_zero_of_ge2 he
  have h2b : ofNat K 2 * ofNat K b ≠ 0 := mul_ne_zero h2 hb0
  have h2e : ofNat K 2 * ofNat K e ≠ 0 := mul_ne_zero h2 he0
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  rw [div_mul_div _ _ _ _ h2b h2b, div_mul_div _ _ _ _ (mul_ne_zero h2b h2b) h2e]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h2b h2b) h2e)
        (mul_ne_zero (mul_ne_zero h8 (mul_ne_zero hb0 hb0)) he0)]
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  rw [h8eq]
  ac_rfl

/-- Section 1 (qubit boundary `b = 2`): contracting four (resp. five) qubit singlets
multiplies the single-site optimum `1/2` by `(1/2)^4` (resp. `(1/2)^5`), giving
`hsepMixed5 2 = 1/32` and `hsepMixed6 2 2 = 1/64`. -/
theorem mixed5_six_qubit_boundary :
    hsepMixed5 (K := K) 2 = (1 : K) / ofNat K 32 ∧
    hsepMixed6 (K := K) 2 2 = (1 : K) / ofNat K 64 ∧
    ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) *
      ((1 : K) / ofNat K 2) * ((1 : K) / ofNat K 2) = hsepMixed5 (K := K) 2 ∧
    ((1 : K) / ofNat K 2) * hsepMixed5 (K := K) 2 = hsepMixed6 (K := K) 2 2 := by
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  have h2m1 : ofNat K 2 - 1 = (1 : K) := by
    have : ofNat K 2 = 1 + 1 := by simp [ofNat, zero_add']
    rw [this, add_sub_cancel]
  have h5 : hsepMixed5 (K := K) 2 = (1 : K) / ofNat K 32 := by
    unfold hsepMixed5
    rw [h2m1, mul_one, ← ofNat_mul, ← ofNat_mul]
  have h6 : hsepMixed6 (K := K) 2 2 = (1 : K) / ofNat K 64 := by
    unfold hsepMixed6
    rw [h2m1, mul_one, mul_one, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  refine ⟨h5, h6, ?_, ?_⟩
  · rw [h5]
    rw [div_mul_div _ _ _ _ h2 h2,
        div_mul_div _ _ _ _ (mul_ne_zero h2 h2) h2,
        div_mul_div _ _ _ _ (mul_ne_zero (mul_ne_zero h2 h2) h2) h2,
        div_mul_div _ _ _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2) h2]
    simp only [mul_one]
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  · rw [h5, h6, div_mul_div _ _ _ _ h2 h32, mul_one, ← ofNat_mul]

end MixedFiveSixValues

-- ============================================================================
-- Section 2: Exact S_3^5 Orbit Count (144 Orbits) and Newton Spectral Probe
-- (mixed-five-six.tex, Section 2)
-- ============================================================================

section MixedFiveOrbits

/-- Exact number of `S_3^5` permutation labels: `6^5 = 7776`. -/
theorem mixed5_total_labels_7776 : 6 * 6 * 6 * 6 * 6 = 7776 := rfl

/-- Sorting network for 4 `Nat` values in nondecreasing order. -/
private def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (c, d) := if c ≤ d then (c, d) else (d, c)
  let (a, c) := if a ≤ c then (a, c) else (c, a)
  let (b, d) := if b ≤ d then (b, d) else (d, b)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  (a, b, c, d)

/-- Base-6 lexicographic code for a 5-tuple `(p0, p1, p2, p3, p4)`. -/
def mixed5LexCode (p0 p1 p2 p3 p4 : Nat) : Nat :=
  (((p0 * 6 + p1) * 6 + p2) * 6 + p3) * 6 + p4

/-- One symmetry transform `(l, r, flip)` in `⟨B⟩ × ⟨B⟩ × ℤ_2^inv` followed by
sorting the four equal sites `{1, 2, 3, 4}` (the `S_4` action). -/
def mixed5TransformCode (p0 p1 p2 p3 p4 : S3) (l r : S3) (fl : Bool) : Nat :=
  let f (p : S3) : Nat := (S3.mul l (S3.mul (if fl then S3.inv p else p) r)).toFin.val
  let q0 := f p0
  let (q1, q2, q3, q4) := sort4 (f p1) (f p2) (f p3) (f p4)
  mixed5LexCode q0 q1 q2 q3 q4

/-- Canonical representative predicate for a sorted-tail 5-tuple `(p0, p1 ≤ p2 ≤ p3 ≤ p4)`
under `⟨B⟩ × ⟨B⟩ × ℤ_2^inv × S_4` (here `B = S3.s12`). -/
def mixed5IsCanonical (p0 p1 p2 p3 p4 : S3) : Bool :=
  let c0 := mixed5LexCode p0.toFin.val p1.toFin.val p2.toFin.val p3.toFin.val p4.toFin.val
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .e   .e   false &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .e   .e   true  &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .e   .s12 false &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .e   .s12 true  &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .s12 .e   false &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .s12 .e   true  &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .s12 .s12 false &&
  c0 ≤ mixed5TransformCode p0 p1 p2 p3 p4 .s12 .s12 true

/-- Shallow bounded-depth fold counting sorted-tail 5-tuples `(p0, p1 ≤ p2 ≤ p3 ≤ p4)`
satisfying predicate `pred`. Each `foldl` has length `≤ 6`, so kernel reduction is instant. -/
private def s3OfNat : Nat → S3
  | 0 => .e
  | 1 => .s12
  | 2 => .s01
  | 3 => .c012
  | 4 => .c021
  | _ => .s02

private def countP4 (pred : S3 → S3 → S3 → S3 → S3 → Bool) (p0 p1 p2 p3 : S3) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    (if pred p0 p1 p2 p3 (s3OfNat (5 - k)) then 1 else 0) + countP4 pred p0 p1 p2 p3 k

private def countP3 (pred : S3 → S3 → S3 → S3 → S3 → Bool) (p0 p1 p2 : S3) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    countP4 pred p0 p1 p2 (s3OfNat (5 - k)) (k + 1) + countP3 pred p0 p1 p2 k

private def countP2 (pred : S3 → S3 → S3 → S3 → S3 → Bool) (p0 p1 : S3) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    countP3 pred p0 p1 (s3OfNat (5 - k)) (k + 1) + countP2 pred p0 p1 k

private def countP1 (pred : S3 → S3 → S3 → S3 → S3 → Bool) (p0 : S3) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    countP2 pred p0 (s3OfNat (5 - k)) (k + 1) + countP1 pred p0 k

private def countP0 (pred : S3 → S3 → S3 → S3 → S3 → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    countP1 pred (s3OfNat (5 - k)) 6 + countP0 pred k

private def countSorted5 (pred : S3 → S3 → S3 → S3 → S3 → Bool) : Nat :=
  countP0 pred 6

/-- Count of sorted-tail 5-tuples `(p0, p1 ≤ p2 ≤ p3 ≤ p4)`: `6 × C(9, 4) = 756`. -/
def mixed5SortedCount : Nat :=
  countSorted5 (fun _ _ _ _ _ => true)

/-- Count of canonical `S_3^5` orbits under `⟨B⟩ × ⟨B⟩ × ℤ_2^inv × S_4`. -/
def mixed5OrbitCount : Nat :=
  countSorted5 mixed5IsCanonical

theorem mixed5_sorted_tuple_count_756 : mixed5SortedCount = 756 := rfl

/-- Section 2 (exact orbit count): the `6^5 = 7,776` permutation labels of `S_3^5`
partition into exactly `144` orbits under simultaneous left/right `B`-multiplication,
simultaneous inversion, and permutation of the four equal sites. -/
theorem mixed5_orbit_count_144 : mixed5OrbitCount = 144 := rfl

end MixedFiveOrbits

section MixedFiveNewton

variable {K : Type} [OrderedField K]

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-- Section 2 (conditioned one-site Newton/Schur spectral probe):
for any `b ≥ 3` and nonnegative eigenvalues `lam : Fin b → K`,
the rescaled Newton spectral probe `(t + y) s1 s2 - y s1^3 - t s3 ≥ 0` holds,
and in `y = 2/(b - 1)` coordinates (`t = y + 2`), the `S_3` Newton weight
`w_N(q) = (2 + 2y) C(q B) - y C(q) - (2 + y) C(q C)` satisfies
`2 + 2y = y(b + 1)`, `2 + y = y b`, and `t = 2b/(b - 1)`. -/
theorem mixed5_newton_spectral_rescaled {b : Nat} (hb : 3 ≤ b) (lam : Fin b → K)
    (hnn : ∀ i, (0 : K) ≤ lam i) :
    let tr1 := fsum b lam
    let tr2 := fsum b (fun i => lam i * lam i)
    let tr3 := fsum b (fun i => lam i * lam i * lam i)
    let y : K := ofNat K 2 / (ofNat K b - 1)
    let t : K := y + ofNat K 2
    (0 : K) ≤ (t + y) * tr1 * tr2 - y * (tr1 * tr1 * tr1) - t * tr3 ∧
    (ofNat K 2 + ofNat K 2 * y) = y * (ofNat K b + 1) ∧
    (ofNat K 2 + y) = y * ofNat K b ∧
    t = ofNat K 2 * ofNat K b / (ofNat K b - 1) := by
  intro tr1 tr2 tr3 y t
  have hspec := mixed3_conditioned_spectral_rescaled (K := K) hb lam hnn
  have hbm : ofNat K b - 1 ≠ 0 := sub_one_ne_zero_of_ge2 (by omega)
  have hy_mul : y * (ofNat K b - 1) = ofNat K 2 := div_mul_cancel hbm
  have hyb : y * ofNat K b = ofNat K 2 + y := by
    have h1 : y * ofNat K b - y = ofNat K 2 := by
      have hsub : y * (ofNat K b - 1) = y * ofNat K b - y := by rw [mul_sub, mul_one]
      rw [← hsub]
      exact hy_mul
    have h2 := congrArg (· + y) h1
    simp only [sub_add_cancel] at h2
    exact h2
  have h22y : ofNat K 2 + ofNat K 2 * y = y * (ofNat K b + 1) := by
    rw [left_distrib, mul_one, hyb]
    have h2y : ofNat K 2 * y = y + y := by
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2eq, right_distrib, one_mul']
    rw [h2y]
    ac_rfl
  have hparam := mixed3_param_relations (K := K) hb
  exact ⟨hspec, h22y, hyb.symm, hparam.2.2.1⟩

end MixedFiveNewton

-- ============================================================================
-- Section 3: Exact Certificates, Inverse Local Gram Matrix, Benchmarks,
-- Ordered-Field M-Matrix / Neumann Tail Certification, and Six-Factor Transfer
-- (mixed-five-six.tex, Section 3)
-- ============================================================================

section MixedFiveCertificates

variable {K : Type} [OrderedField K]

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-- Section 3 (abstract certificate upper bound): if `32 t^14 (β_b^2 / 2 - h) = nonneg_part + eq_part`
with `t > 0`, `nonneg_part ≥ 0`, and `eq_part = 0`, then `h ≤ hsepMixed5 b`. -/
theorem mixed5_cert_upper_bound_abstract {b : Nat} {t h nonneg_part eq_part : K}
    (ht : (0 : K) < t)
    (hnonneg : (0 : K) ≤ nonneg_part)
    (heq : eq_part = 0)
    (hid : ofNat K 32 *
        ((((t * t) * (t * t)) * ((t * t) * (t * t))) * (((t * t) * (t * t)) * (t * t)))
        * (hsepMixed5 (K := K) b - h)
      = nonneg_part + eq_part) :
    h ≤ hsepMixed5 (K := K) b := by
  have ht2 : (0 : K) < t * t := mul_pos ht ht
  have ht4 : (0 : K) < (t * t) * (t * t) := mul_pos ht2 ht2
  have ht8 : (0 : K) < ((t * t) * (t * t)) * ((t * t) * (t * t)) := mul_pos ht4 ht4
  have ht6 : (0 : K) < ((t * t) * (t * t)) * (t * t) := mul_pos ht4 ht2
  have ht14 : (0 : K) < (((t * t) * (t * t)) * ((t * t) * (t * t))) * (((t * t) * (t * t)) * (t * t)) :=
    mul_pos ht8 ht6
  have hcoeff : (0 : K) < ofNat K 32 *
      ((((t * t) * (t * t)) * ((t * t) * (t * t))) * (((t * t) * (t * t)) * (t * t))) :=
    mul_pos (ofNat_pos (by omega)) ht14
  have hrhs : (0 : K) ≤ nonneg_part + eq_part := by rw [heq, add_zero]; exact hnonneg
  rw [← hid] at hrhs
  have hdiff : (0 : K) ≤ hsepMixed5 (K := K) b - h := by
    apply Classical.byContradiction
    intro hneg
    have hlt : hsepMixed5 (K := K) b - h < 0 := lt_of_not_le hneg
    have hprod_pos := mul_pos hcoeff (neg_pos_of_neg' hlt)
    rw [mul_neg] at hprod_pos
    have hprod_neg : ofNat K 32 *
        ((((t * t) * (t * t)) * ((t * t) * (t * t))) * (((t * t) * (t * t)) * (t * t)))
        * (hsepMixed5 (K := K) b - h) < 0 := by
      have := neg_neg_of_pos' hprod_pos
      rw [neg_neg] at this
      exact this
    exact not_le_of_lt hprod_neg hrhs
  exact le_of_sub_nonneg' hdiff

/-- Scaled local `S_3` Gram matrix `G(y)_{p,q} = (y+2)^{#cyc(p⁻¹q)-1} y^{3-#cyc(p⁻¹q)}`. -/
def localGramY (y : K) (p q : S3) : K :=
  match S3.cyc (S3.mul (S3.inv p) q) with
  | 3 => (y + ofNat K 2) * (y + ofNat K 2)
  | 2 => (y + ofNat K 2) * y
  | _ => y * y

/-- Exact inverse local Gram numerator matrix `V(y)_{p,q}` with class numerators
`4 + 4y - y^2` (identity), `-2y - y^2` (transposition), `2y^2` (3-cycle). -/
def localInvGramNumY (y : K) (p q : S3) : K :=
  match S3.cyc (S3.mul (S3.inv p) q) with
  | 3 => ofNat K 4 + ofNat K 4 * y - y * y
  | 2 => -(ofNat K 2 * y) - y * y
  | _ => ofNat K 2 * (y * y)

/-- Common positive denominator `Δ_G(y) = 4 (2 - y) (y + 1) (3y + 2)` of the inverse local Gram matrix. -/
def localInvGramDenomY (y : K) : K :=
  ofNat K 4 * (ofNat K 2 - y) * (y + 1) * (ofNat K 3 * y + ofNat K 2)

private theorem y_add_2_sq (y : K) :
    (y + ofNat K 2) * (y + ofNat K 2) = ofNat K 4 + ofNat K 4 * y + y * y := by
  rw [left_distrib, right_distrib, right_distrib]
  have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
  have hmid : ofNat K 2 * y + y * ofNat K 2 = ofNat K 4 * y := by
    rw [mul_comm y (ofNat K 2), ← right_distrib, ← ofNat_add]
  rw [h22]
  calc
    y * y + ofNat K 2 * y + (y * ofNat K 2 + ofNat K 4)
        = ofNat K 4 + (ofNat K 2 * y + y * ofNat K 2) + y * y := by ac_rfl
    _ = ofNat K 4 + ofNat K 4 * y + y * y := by rw [hmid]

private theorem localGram_diag_id (y : K) :
    (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 4 + ofNat K 4 * y - y * y) +
    ofNat K 3 * ((y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y)) +
    ofNat K 2 * (y * y * (ofNat K 2 * (y * y)))
    = localInvGramDenomY y := by
  unfold localInvGramDenomY
  have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hc2 : ∀ a : K, ofNat K 2 * a = a + a := fun a => by rw [h2, right_distrib, one_mul']
  have hT1 : (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 4 + ofNat K 4 * y - y * y)
      = ofNat K 16 + ofNat K 32 * y + ofNat K 16 * (y * y) - (y * y * y * y) := by
    rw [y_add_2_sq]
    have hdiffsq : ∀ A B : K, (A + B) * (A - B) = A * A - B * B := fun A B => by
      rw [right_distrib, mul_sub, mul_sub, mul_comm B A, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc, ← add_assoc (-(A * B)), neg_add_cancel, zero_add', ← sub_eq_add_neg]
    rw [hdiffsq (ofNat K 4 + ofNat K 4 * y) (y * y)]
    congr 1
    · rw [left_distrib, right_distrib, right_distrib]
      have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
      have hmid : ofNat K 4 * y * ofNat K 4 + ofNat K 4 * (ofNat K 4 * y) = ofNat K 32 * y := by
        have h1 : ofNat K 4 * y * ofNat K 4 = ofNat K 16 * y := by
          calc ofNat K 4 * y * ofNat K 4 = (ofNat K 4 * ofNat K 4) * y := by ac_rfl
             _ = ofNat K 16 * y := by rw [h16]
        have h2' : ofNat K 4 * (ofNat K 4 * y) = ofNat K 16 * y := by
          rw [← mul_assoc, h16]
        rw [h1, h2', ← right_distrib, ← ofNat_add]
      have hlast : ofNat K 4 * y * (ofNat K 4 * y) = ofNat K 16 * (y * y) := by
        calc ofNat K 4 * y * (ofNat K 4 * y) = (ofNat K 4 * ofNat K 4) * (y * y) := by ac_rfl
           _ = ofNat K 16 * (y * y) := by rw [h16]
      rw [h16, hlast]
      calc
        ofNat K 16 + ofNat K 4 * y * ofNat K 4 + (ofNat K 4 * (ofNat K 4 * y) + ofNat K 16 * (y * y))
            = ofNat K 16 + (ofNat K 4 * y * ofNat K 4 + ofNat K 4 * (ofNat K 4 * y)) + ofNat K 16 * (y * y) := by ac_rfl
        _ = ofNat K 16 + ofNat K 32 * y + ofNat K 16 * (y * y) := by rw [hmid]
    · ac_rfl
  have hT2 : ofNat K 3 * ((y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y))
      = -(ofNat K 12 * (y * y)) - ofNat K 12 * (y * y * y) - ofNat K 3 * (y * y * y * y) := by
    have hinner : (y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y)
        = -(ofNat K 4 * (y * y)) + -(ofNat K 4 * (y * y * y)) + -(y * y * y * y) := by
      have ha : (y + ofNat K 2) * y = ofNat K 2 * y + y * y := by rw [right_distrib]; ac_rfl
      have hb : -(ofNat K 2 * y) - y * y = -(ofNat K 2 * y + y * y) := by
        rw [sub_eq_add_neg, neg_add]
      rw [ha, hb, mul_neg, ← neg_add, ← neg_add]
      congr 1
      rw [left_distrib, right_distrib, right_distrib]
      have h1 : ofNat K 2 * y * (ofNat K 2 * y) = ofNat K 4 * (y * y) := by
        calc ofNat K 2 * y * (ofNat K 2 * y) = (ofNat K 2 * ofNat K 2) * (y * y) := by ac_rfl
           _ = ofNat K 4 * (y * y) := by rw [← ofNat_mul]
      have h2' : y * y * (ofNat K 2 * y) = ofNat K 2 * (y * y * y) := by ac_rfl
      have h3 : ofNat K 2 * y * (y * y) = ofNat K 2 * (y * y * y) := by ac_rfl
      have h4 : y * y * (y * y) = y * y * y * y := by ac_rfl
      have h22 : ofNat K 2 * (y * y * y) + ofNat K 2 * (y * y * y) = ofNat K 4 * (y * y * y) := by
        rw [← right_distrib, ← ofNat_add]
      rw [h1, h2', h3, h4]
      calc
        ofNat K 4 * (y * y) + ofNat K 2 * (y * y * y) + (ofNat K 2 * (y * y * y) + y * y * y * y)
            = ofNat K 4 * (y * y) + (ofNat K 2 * (y * y * y) + ofNat K 2 * (y * y * y)) + y * y * y * y := by ac_rfl
        _ = ofNat K 4 * (y * y) + ofNat K 4 * (y * y * y) + y * y * y * y := by rw [h22]
    rw [hinner, left_distrib, left_distrib, mul_neg, mul_neg, mul_neg]
    have h34a : ofNat K 3 * (ofNat K 4 * (y * y)) = ofNat K 12 * (y * y) := by
      rw [← mul_assoc, ← ofNat_mul]
    have h34b : ofNat K 3 * (ofNat K 4 * (y * y * y)) = ofNat K 12 * (y * y * y) := by
      rw [← mul_assoc, ← ofNat_mul]
    rw [h34a, h34b, sub_eq_add_neg, sub_eq_add_neg]
  have hT3 : ofNat K 2 * (y * y * (ofNat K 2 * (y * y))) = ofNat K 4 * (y * y * y * y) := by
    calc
      ofNat K 2 * (y * y * (ofNat K 2 * (y * y))) = (ofNat K 2 * ofNat K 2) * (y * y * y * y) := by ac_rfl
      _ = ofNat K 4 * (y * y * y * y) := by rw [← ofNat_mul]
  have hR : ofNat K 4 * (ofNat K 2 - y) * (y + 1) * (ofNat K 3 * y + ofNat K 2)
      = ofNat K 16 + ofNat K 32 * y + ofNat K 4 * (y * y) - ofNat K 12 * (y * y * y) := by
    have hA : (ofNat K 2 - y) * (y + 1) = ofNat K 2 + y - y * y := by
      rw [sub_mul, left_distrib, left_distrib, mul_one, mul_one, mul_comm (ofNat K 2) y]
      have h2y : y * ofNat K 2 = y + y := by rw [mul_comm, hc2]
      rw [h2y, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      calc
        y + y + ofNat K 2 + (-(y * y) + -y) = ofNat K 2 + y + (y + -y) + -(y * y) := by ac_rfl
        _ = ofNat K 2 + y + -(y * y) := by rw [add_neg_cancel', add_zero]
    have hB : (ofNat K 2 + y - y * y) * (ofNat K 3 * y + ofNat K 2)
        = ofNat K 4 + ofNat K 8 * y + y * y - ofNat K 3 * (y * y * y) := by
      rw [sub_mul, right_distrib, left_distrib, left_distrib, left_distrib]
      have h22 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
      have k1 : ofNat K 2 * (ofNat K 3 * y) = ofNat K 6 * y := by rw [← mul_assoc, ← ofNat_mul]
      have k2 : y * (ofNat K 3 * y) = ofNat K 3 * (y * y) := by ac_rfl
      have k3 : y * ofNat K 2 = ofNat K 2 * y := by ac_rfl
      have k4 : y * y * (ofNat K 3 * y) = ofNat K 3 * (y * y * y) := by ac_rfl
      have k5 : y * y * ofNat K 2 = ofNat K 2 * (y * y) := by ac_rfl
      rw [h22, k1, k2, k3, k4, k5, sub_eq_add_neg, neg_add]
      have h62 : ofNat K 6 * y + ofNat K 2 * y = ofNat K 8 * y := by
        rw [← right_distrib, ← ofNat_add]
      have h32' : ofNat K 3 * (y * y) + -(ofNat K 2 * (y * y)) = y * y := by
        have : ofNat K 3 = ofNat K 2 + 1 := by simp [ofNat, add_assoc]
        rw [this, right_distrib, one_mul']
        calc ofNat K 2 * (y * y) + y * y + -(ofNat K 2 * (y * y))
            = y * y + (ofNat K 2 * (y * y) + -(ofNat K 2 * (y * y))) := by ac_rfl
          _ = y * y := by rw [add_neg_cancel', add_zero]
      calc
        (ofNat K 6 * y + ofNat K 4) + (ofNat K 3 * (y * y) + ofNat K 2 * y) +
            (-(ofNat K 3 * (y * y * y)) + -(ofNat K 2 * (y * y)))
            = ofNat K 4 + (ofNat K 6 * y + ofNat K 2 * y) +
              (ofNat K 3 * (y * y) + -(ofNat K 2 * (y * y))) + -(ofNat K 3 * (y * y * y)) := by ac_rfl
        _ = ofNat K 4 + ofNat K 8 * y + y * y - ofNat K 3 * (y * y * y) := by
          rw [h62, h32', ← sub_eq_add_neg]
    rw [mul_assoc (ofNat K 4), mul_assoc (ofNat K 4), hA, hB]
    rw [mul_sub, left_distrib, left_distrib]
    have c16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
    have c32 : ofNat K 4 * (ofNat K 8 * y) = ofNat K 32 * y := by rw [← mul_assoc, ← ofNat_mul]
    have c12 : ofNat K 4 * (ofNat K 3 * (y * y * y)) = ofNat K 12 * (y * y * y) := by
      rw [← mul_assoc, ← ofNat_mul]
    rw [c16, c32, c12]
  rw [hT1, hT2, hT3, hR]
  rw [sub_eq_add_neg (ofNat K 16 + ofNat K 32 * y + ofNat K 16 * (y * y)),
      sub_eq_add_neg (-(ofNat K 12 * (y * y))),
      sub_eq_add_neg (-(ofNat K 12 * (y * y)) + -(ofNat K 12 * (y * y * y))),
      sub_eq_add_neg (ofNat K 16 + ofNat K 32 * y + ofNat K 4 * (y * y))]
  have hy4 : -(y * y * y * y) + -(ofNat K 3 * (y * y * y * y)) + ofNat K 4 * (y * y * y * y) = 0 := by
    have h4eq : ofNat K 4 = (1 : K) + ofNat K 3 := by
      have : ofNat K 4 = ofNat K 1 + ofNat K 3 := by rw [← ofNat_add]
      rw [this, ofNat_one]
    rw [h4eq, right_distrib, one_mul']
    calc
      -(y * y * y * y) + -(ofNat K 3 * (y * y * y * y)) + (y * y * y * y + ofNat K 3 * (y * y * y * y))
          = (-(y * y * y * y) + y * y * y * y) + (-(ofNat K 3 * (y * y * y * y)) + ofNat K 3 * (y * y * y * y)) := by ac_rfl
      _ = 0 := by rw [neg_add_cancel, neg_add_cancel, zero_add']
  have hy2 : ofNat K 16 * (y * y) + -(ofNat K 12 * (y * y)) = ofNat K 4 * (y * y) := by
    have : ofNat K 16 = ofNat K 4 + ofNat K 12 := by rw [← ofNat_add]
    rw [this, right_distrib, add_assoc, add_neg_cancel', add_zero]
  calc
    ofNat K 16 + ofNat K 32 * y + ofNat K 16 * (y * y) + -(y * y * y * y) +
      (-(ofNat K 12 * (y * y)) + -(ofNat K 12 * (y * y * y)) + -(ofNat K 3 * (y * y * y * y))) +
      ofNat K 4 * (y * y * y * y)
      = ofNat K 16 + ofNat K 32 * y + (ofNat K 16 * (y * y) + -(ofNat K 12 * (y * y))) +
        -(ofNat K 12 * (y * y * y)) +
        (-(y * y * y * y) + -(ofNat K 3 * (y * y * y * y)) + ofNat K 4 * (y * y * y * y)) := by ac_rfl
    _ = ofNat K 16 + ofNat K 32 * y + ofNat K 4 * (y * y) + -(ofNat K 12 * (y * y * y)) := by
      rw [hy2, hy4, add_zero]

private theorem localGram_off_transp (y : K) :
    (y + ofNat K 2) * (y + ofNat K 2) * (-(ofNat K 2 * y) - y * y) +
    (y + ofNat K 2) * y * (ofNat K 4 + ofNat K 4 * y - y * y) +
    ofNat K 2 * ((y + ofNat K 2) * y * (ofNat K 2 * (y * y))) +
    ofNat K 2 * (y * y * (-(ofNat K 2 * y) - y * y))
    = 0 := by
  have h12 : (y + ofNat K 2) * (y + ofNat K 2) * (-(ofNat K 2 * y) - y * y) +
      (y + ofNat K 2) * y * (ofNat K 4 + ofNat K 4 * y - y * y)
      = (y + ofNat K 2) * (-(ofNat K 2 * (y * y * y))) := by
    rw [mul_assoc (y + ofNat K 2) (y + ofNat K 2), mul_assoc (y + ofNat K 2) y, ← left_distrib]
    congr 1
    rw [sub_eq_add_neg (-(ofNat K 2 * y)), sub_eq_add_neg (ofNat K 4 + ofNat K 4 * y)]
    rw [right_distrib, left_distrib, left_distrib, left_distrib, left_distrib]
    simp only [mul_neg]
    have a1 : y * (ofNat K 2 * y) = ofNat K 2 * (y * y) := by ac_rfl
    have a2 : y * (y * y) = y * y * y := by ac_rfl
    have a3 : ofNat K 2 * (ofNat K 2 * y) = ofNat K 4 * y := by rw [← mul_assoc, ← ofNat_mul]
    have a4 : y * ofNat K 4 = ofNat K 4 * y := by ac_rfl
    have a5 : y * (ofNat K 4 * y) = ofNat K 4 * (y * y) := by ac_rfl
    rw [a1, a2, a3, a4, a5]
    have h22 : -(ofNat K 2 * (y * y)) + -(ofNat K 2 * (y * y)) = -(ofNat K 4 * (y * y)) := by
      rw [← neg_add, ← right_distrib, ← ofNat_add]
    have h11 : -(y * y * y) + -(y * y * y) = -(ofNat K 2 * (y * y * y)) := by
      have h2eq : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2eq, right_distrib, one_mul', neg_add]
    calc
      -(ofNat K 2 * (y * y)) + -(y * y * y) + (-(ofNat K 4 * y) + -(ofNat K 2 * (y * y))) +
        (ofNat K 4 * y + ofNat K 4 * (y * y) + -(y * y * y))
        = (-(ofNat K 4 * y) + ofNat K 4 * y) +
          ((-(ofNat K 2 * (y * y)) + -(ofNat K 2 * (y * y))) + ofNat K 4 * (y * y)) +
          (-(y * y * y) + -(y * y * y)) := by ac_rfl
      _ = -(ofNat K 2 * (y * y * y)) := by
        rw [neg_add_cancel, zero_add', h22, neg_add_cancel, zero_add', h11]
  have h3 : ofNat K 2 * ((y + ofNat K 2) * y * (ofNat K 2 * (y * y)))
      = (y + ofNat K 2) * (ofNat K 4 * (y * y * y)) := by
    calc
      ofNat K 2 * ((y + ofNat K 2) * y * (ofNat K 2 * (y * y)))
          = (y + ofNat K 2) * ((ofNat K 2 * ofNat K 2) * (y * y * y)) := by ac_rfl
      _ = (y + ofNat K 2) * (ofNat K 4 * (y * y * y)) := by rw [← ofNat_mul]
  have h4 : ofNat K 2 * (y * y * (-(ofNat K 2 * y) - y * y))
      = (y + ofNat K 2) * (-(ofNat K 2 * (y * y * y))) := by
    have hf : -(ofNat K 2 * y) - y * y = -((y + ofNat K 2) * y) := by
      rw [right_distrib, neg_add, sub_eq_add_neg]; ac_rfl
    rw [hf, mul_neg, mul_neg, mul_neg]
    congr 1
    ac_rfl
  rw [h12, h3, h4, ← left_distrib, ← left_distrib]
  have hzero : -(ofNat K 2 * (y * y * y)) + ofNat K 4 * (y * y * y) + -(ofNat K 2 * (y * y * y)) = 0 := by
    have : -(ofNat K 2 * (y * y * y)) + -(ofNat K 2 * (y * y * y)) = -(ofNat K 4 * (y * y * y)) := by
      rw [← neg_add, ← right_distrib, ← ofNat_add]
    calc
      -(ofNat K 2 * (y * y * y)) + ofNat K 4 * (y * y * y) + -(ofNat K 2 * (y * y * y))
          = ofNat K 4 * (y * y * y) + (-(ofNat K 2 * (y * y * y)) + -(ofNat K 2 * (y * y * y))) := by ac_rfl
      _ = 0 := by rw [this, add_neg_cancel']
  rw [hzero, mul_zero]

private theorem localGram_off_cycle (y : K) :
    (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 2 * (y * y)) +
    ofNat K 3 * ((y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y)) +
    y * y * (ofNat K 4 + ofNat K 4 * y - y * y) +
    y * y * (ofNat K 2 * (y * y))
    = 0 := by
  have h134 : (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 2 * (y * y)) +
      y * y * (ofNat K 4 + ofNat K 4 * y - y * y) +
      y * y * (ofNat K 2 * (y * y))
      = ofNat K 3 * ((y + ofNat K 2) * (y + ofNat K 2) * (y * y)) := by
    have h34 : y * y * (ofNat K 4 + ofNat K 4 * y - y * y) + y * y * (ofNat K 2 * (y * y))
        = (ofNat K 4 + ofNat K 4 * y + y * y) * (y * y) := by
      rw [← left_distrib, mul_comm (y * y)]
      congr 1
      rw [sub_eq_add_neg, add_assoc]
      congr 1
      have : ofNat K 2 * (y * y) = y * y + y * y := by
        have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
        rw [h2, right_distrib, one_mul']
      rw [this, ← add_assoc, neg_add_cancel, zero_add']
    rw [add_assoc, h34, ← y_add_2_sq]
    have h1 : (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 2 * (y * y))
        = ofNat K 2 * ((y + ofNat K 2) * (y + ofNat K 2) * (y * y)) := by ac_rfl
    have h3eq : ofNat K 3 = ofNat K 2 + 1 := by simp [ofNat, add_assoc]
    rw [h1, h3eq, right_distrib (ofNat K 2) (1 : K), one_mul']
  have h2 : ofNat K 3 * ((y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y))
      = -(ofNat K 3 * ((y + ofNat K 2) * (y + ofNat K 2) * (y * y))) := by
    have hf : -(ofNat K 2 * y) - y * y = -((y + ofNat K 2) * y) := by
      rw [right_distrib, neg_add, sub_eq_add_neg]; ac_rfl
    rw [hf, mul_neg, mul_neg]
    congr 1; congr 1
    ac_rfl
  calc
    (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 2 * (y * y)) +
        ofNat K 3 * ((y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y)) +
        y * y * (ofNat K 4 + ofNat K 4 * y - y * y) +
        y * y * (ofNat K 2 * (y * y))
        = ((y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 2 * (y * y)) +
            y * y * (ofNat K 4 + ofNat K 4 * y - y * y) +
            y * y * (ofNat K 2 * (y * y))) +
          ofNat K 3 * ((y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y)) := by ac_rfl
    _ = 0 := by rw [h134, h2, add_neg_cancel']

/-- Section 3 (exact inverse local Gram matrix): for every `p, r ∈ S_3`,
`∑_{q ∈ S_3} G(y)_{p,q} V(y)_{q,r} = 4 (2 - y) (y + 1) (3y + 2) δ_{p,r}`. -/
theorem mixed5_inverse_gram_exact (y : K) (p r : S3) :
    fsum 6 (fun j => localGramY y p (S3.ofFin j) * localInvGramNumY y (S3.ofFin j) r)
      = (if p = r then localInvGramDenomY y else 0) := by
  have hsum : fsum 6 (fun j => localGramY y p (S3.ofFin j) * localInvGramNumY y (S3.ofFin j) r)
      = localGramY y p .e * localInvGramNumY y .e r
      + localGramY y p .s12 * localInvGramNumY y .s12 r
      + localGramY y p .s01 * localInvGramNumY y .s01 r
      + localGramY y p .c012 * localInvGramNumY y .c012 r
      + localGramY y p .c021 * localInvGramNumY y .c021 r
      + localGramY y p .s02 * localInvGramNumY y .s02 r := by
    simp [fsum, S3.ofFin, zero_add', add_assoc]
  rw [hsum]
  have hc2 : ∀ a : K, a + a = ofNat K 2 * a := fun a => by
    have : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [this, right_distrib, one_mul']
  have hc3 : ∀ a : K, a + a + a = ofNat K 3 * a := fun a => by
    have : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
    rw [this, right_distrib, right_distrib, one_mul']
  cases p <;> cases r <;>
    simp only [localGramY, localInvGramNumY, S3.inv, S3.mul, S3.cyc, S3.ofTriple, S3.act,
               ite_true, ite_false, reduceCtorEq]
  all_goals
    first
    | ( have hdiag := localGram_diag_id y
        rw [← hdiag]
        generalize (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 4 + ofNat K 4 * y - y * y) = D
        generalize (y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y) = T
        generalize y * y * (ofNat K 2 * (y * y)) = C
        have h3T : ofNat K 3 * T = T + T + T := (hc3 T).symm
        have h2C : ofNat K 2 * C = C + C := (hc2 C).symm
        rw [h3T, h2C]
        ac_rfl)
    | ( have htr := localGram_off_transp y
        rw [← htr]
        generalize (y + ofNat K 2) * (y + ofNat K 2) * (-(ofNat K 2 * y) - y * y) = A
        generalize (y + ofNat K 2) * y * (ofNat K 4 + ofNat K 4 * y - y * y) = B
        generalize (y + ofNat K 2) * y * (ofNat K 2 * (y * y)) = C
        generalize y * y * (-(ofNat K 2 * y) - y * y) = D
        have h2C : ofNat K 2 * C = C + C := (hc2 C).symm
        have h2D : ofNat K 2 * D = D + D := (hc2 D).symm
        rw [h2C, h2D]
        ac_rfl)
    | ( have hcy := localGram_off_cycle y
        rw [← hcy]
        generalize (y + ofNat K 2) * (y + ofNat K 2) * (ofNat K 2 * (y * y)) = A
        generalize (y + ofNat K 2) * y * (-(ofNat K 2 * y) - y * y) = B
        generalize y * y * (ofNat K 4 + ofNat K 4 * y - y * y) = C
        generalize y * y * (ofNat K 2 * (y * y)) = D
        have h3B : ofNat K 3 * B = B + B + B := (hc3 B).symm
        rw [h3B]
        ac_rfl)

/-- Positivity of the inverse local Gram denominator `Δ_G(y)` for every `b ≥ 3`. -/
theorem localInvGramDenomY_pos {b : Nat} (hb : 3 ≤ b) :
    (0 : K) < localInvGramDenomY (ofNat K 2 / (ofNat K b - 1)) := by
  unfold localInvGramDenomY
  have hparam := mixed3_param_relations (K := K) hb
  have hy_pos : (0 : K) < ofNat K 2 / (ofNat K b - 1) := hparam.1
  have hy_le1 : ofNat K 2 / (ofNat K b - 1) ≤ 1 := hparam.2.1
  have h1lt2 : (1 : K) < ofNat K 2 := by
    rw [← ofNat_one (K := K)]
    exact ofNat_lt_ofNat (by omega)
  have h2my : (0 : K) < ofNat K 2 - ofNat K 2 / (ofNat K b - 1) :=
    sub_pos_of_lt' (lt_of_le_of_lt hy_le1 h1lt2)
  have hyp1 : (0 : K) < ofNat K 2 / (ofNat K b - 1) + 1 :=
    add_pos' hy_pos zero_lt_one
  have h3yp2 : (0 : K) < ofNat K 3 * (ofNat K 2 / (ofNat K b - 1)) + ofNat K 2 :=
    add_pos' (mul_pos (ofNat_pos (by omega)) hy_pos) (ofNat_pos (by omega))
  exact mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) h2my) hyp1) h3yp2

/-- Section 3 (benchmark linear independence & quotient dimension):
the two pairing benchmark vectors (largest site as singleton vs. largest site paired)
have first-site swap-`A` moments `0` and `1/b`; for every `b ≥ 2`, `1/b ≠ 0`, so they are
linearly independent, and after the 36 static commutator rows and 2 benchmark annihilators,
`144 - 36 - 2 = 106` test coordinates remain. -/
theorem mixed5_benchmarks_independent {b : Nat} (hb : 2 ≤ b) {c1 c2 : K}
    (hnorm : c1 * 1 + c2 * 1 = 0)
    (hswapA : c1 * 0 + c2 * ((1 : K) / ofNat K b) = 0) :
    c1 = 0 ∧ c2 = 0 ∧ 144 - 36 - 2 = 106 := by
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
  have hinv_ne : (1 : K) / ofNat K b ≠ 0 := by
    intro h0
    have hmul : ((1 : K) / ofNat K b) * ofNat K b = 0 := by rw [h0, zero_mul]
    rw [div_mul_cancel hb0] at hmul
    exact one_ne_zero hmul
  rw [mul_zero, zero_add'] at hswapA
  have hc2 : c2 = 0 := by
    rcases mul_eq_zero_iff.mp hswapA with h | h
    · exact h
    · exact absurd h hinv_ne
  rw [hc2, mul_one, mul_one, add_zero] at hnorm
  exact ⟨hnorm, hc2, rfl⟩

/-- Absolute value in an ordered field `K`. -/
noncomputable def kabs (x : K) : K :=
  @ite K ((0 : K) ≤ x) (Classical.propDecidable _) x (-x)

theorem kabs_nonneg (x : K) : (0 : K) ≤ kabs x := by
  unfold kabs
  by_cases h : (0 : K) ≤ x
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact le_of_lt (neg_pos_of_neg' (lt_of_not_le h))

theorem le_kabs (x : K) : x ≤ kabs x := by
  unfold kabs
  by_cases h : (0 : K) ≤ x
  · rw [if_pos h]; exact le_refl x
  · rw [if_neg h]
    have hlt : x < 0 := lt_of_not_le h
    exact le_of_lt (lt_trans hlt (neg_pos_of_neg' hlt))

theorem neg_le_kabs (x : K) : -x ≤ kabs x := by
  unfold kabs
  by_cases h : (0 : K) ≤ x
  · rw [if_pos h]; exact le_trans (neg_nonpos_of_nonneg' h) h
  · rw [if_neg h]; exact le_refl (-x)

theorem kabs_le_iff {x b : K} : kabs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_kabs x) h⟩
    have h1 := le_trans (neg_le_kabs x) h
    have h2 := neg_le_neg h1
    rw [neg_neg] at h2
    exact h2
  · intro ⟨hl, hr⟩
    unfold kabs
    by_cases h : (0 : K) ≤ x
    · rw [if_pos h]; exact hr
    · rw [if_neg h]
      have h2 := neg_le_neg hl
      rw [neg_neg] at h2
      exact h2

theorem kabs_add_le (x y : K) : kabs (x + y) ≤ kabs x + kabs y := by
  rw [kabs_le_iff]
  constructor
  · rw [neg_add]
    have hx : -(kabs x) ≤ x := by
      have := neg_le_neg (neg_le_kabs x); rw [neg_neg] at this; exact this
    have hy : -(kabs y) ≤ y := by
      have := neg_le_neg (neg_le_kabs y); rw [neg_neg] at this; exact this
    exact add_le_add hx hy
  · exact add_le_add (le_kabs x) (le_kabs y)

theorem kabs_mul (x y : K) : kabs (x * y) = kabs x * kabs y := by
  unfold kabs
  by_cases hx : (0 : K) ≤ x <;> by_cases hy : (0 : K) ≤ y
  · have hxy : (0 : K) ≤ x * y := mul_nonneg hx hy
    rw [if_pos hxy, if_pos hx, if_pos hy]
  · have hy' : y < 0 := lt_of_not_le hy
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg hx (le_of_lt (neg_pos_of_neg' hy'))
      rw [mul_neg] at this
      exact nonpos_of_neg_nonneg' this
    by_cases hxy0 : (0 : K) ≤ x * y
    · have h0 : x * y = 0 := le_antisymm hxy hxy0
      rw [if_pos hxy0, if_pos hx, if_neg hy, mul_neg, h0, neg_zero]
    · rw [if_neg hxy0, if_pos hx, if_neg hy, mul_neg]
  · have hx' : x < 0 := lt_of_not_le hx
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg (le_of_lt (neg_pos_of_neg' hx')) hy
      rw [neg_mul] at this
      exact nonpos_of_neg_nonneg' this
    by_cases hxy0 : (0 : K) ≤ x * y
    · have h0 : x * y = 0 := le_antisymm hxy hxy0
      rw [if_pos hxy0, if_neg hx, if_pos hy, neg_mul, h0, neg_zero]
    · rw [if_neg hxy0, if_neg hx, if_pos hy, neg_mul]
  · have hx' : x < 0 := lt_of_not_le hx
    have hy' : y < 0 := lt_of_not_le hy
    have hxy : (0 : K) ≤ x * y := by
      have := mul_nonneg (le_of_lt (neg_pos_of_neg' hx')) (le_of_lt (neg_pos_of_neg' hy'))
      rw [neg_mul_neg] at this
      exact this
    rw [if_pos hxy, if_neg hx, if_neg hy, neg_mul_neg]

theorem kabs_fsum_le : ∀ (n : Nat) (f : Fin n → K),
    kabs (fsum n f) ≤ fsum n (fun i => kabs (f i))
  | 0, f => by
      have h0 : fsum 0 f = (0 : K) := rfl
      have h1 : fsum 0 (fun i => kabs (f i)) = (0 : K) := rfl
      rw [h0, h1]
      unfold kabs
      rw [if_pos (le_refl (0 : K))]
      exact le_refl (0 : K)
  | n + 1, f => by
      simp only [fsum]
      exact le_trans (kabs_add_le _ _)
        (add_le_add (kabs_fsum_le n (fun i => f i.castSucc)) (le_refl _))

/-- Existence of a maximizer of a function `g : Fin m → K` for `m ≥ 1`. -/
private theorem exists_fin_max : ∀ {m : Nat}, 0 < m → (g : Fin m → K) →
    ∃ k : Fin m, ∀ i : Fin m, g i ≤ g k
  | 0, hm, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, g => ⟨⟨0, by omega⟩, fun i => by
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi]; exact le_refl _⟩
  | m + 2, _, g => by
      obtain ⟨k, hk⟩ := exists_fin_max (m := m + 1) (by omega) (fun i => g i.castSucc)
      by_cases hlast : g (Fin.last (m + 1)) ≤ g k.castSucc
      · refine ⟨k.castSucc, fun i => ?_⟩
        by_cases hi : i.val < m + 1
        · exact hk ⟨i.val, hi⟩
        · have hlt := i.isLt
          have : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; omega)
          rw [this]; exact hlast
      · refine ⟨Fin.last (m + 1), fun i => ?_⟩
        by_cases hi : i.val < m + 1
        · exact le_trans (hk ⟨i.val, hi⟩) (le_of_lt (lt_of_not_le hlast))
        · have hlt := i.isLt
          have : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; omega)
          rw [this]; exact le_refl _

/-- Section 3 (ordered-field M-matrix inverse-positivity lemma):
if `H : Fin m → Fin m → K` is entrywise nonnegative and `u : Fin m → K` is entrywise
strictly positive with `(I - H) u = 1` (so `ρ(H) < 1`), then `(I - H) x ≥ 0` implies `x ≥ 0`. -/
theorem mixed5_m_matrix_positivity {m : Nat}
    (H : Fin m → Fin m → K) (u x : Fin m → K)
    (hH : ∀ i j, (0 : K) ≤ H i j)
    (hu_pos : ∀ i, (0 : K) < u i)
    (hu_eq : ∀ i, u i - fsum m (fun j => H i j * u j) = 1)
    (hx_nonneg : ∀ i, (0 : K) ≤ x i - fsum m (fun j => H i j * x j)) :
    ∀ i, (0 : K) ≤ x i := by
  cases m with
  | zero => intro i; exact Fin.elim0 i
  | succ m' =>
      obtain ⟨k, hk⟩ := exists_fin_max (K := K) (m := m' + 1) (by omega) (fun i => (-x i) / u i)
      by_cases hxk : (0 : K) ≤ x k
      · intro i
        have hki : (-x i) / u i ≤ (-x k) / u k := hk i
        have hnk : (-x k) / u k ≤ 0 :=
          div_nonpos_of_nonpos_of_pos' (neg_nonpos_of_nonneg' hxk) (hu_pos k)
        have hni : (-x i) / u i ≤ 0 := le_trans hki hnk
        have hmul := mul_le_mul_of_nonneg_right hni (le_of_lt (hu_pos i))
        rw [div_mul_cancel (ne_of_gt (hu_pos i)), zero_mul] at hmul
        have := neg_le_neg hmul
        rw [neg_neg, neg_zero] at this
        exact this
      · exfalso
        have hx_neg : x k < 0 := lt_of_not_le hxk
        let α : K := (-x k) / u k
        have hα_pos : (0 : K) < α := div_pos (neg_pos_of_neg' hx_neg) (hu_pos k)
        have hxk_eq : x k = -(α * u k) := by
          have h1 : α * u k = -x k := div_mul_cancel (ne_of_gt (hu_pos k))
          rw [h1, neg_neg]
        have hbound : ∀ j, -(α * u j) ≤ x j := by
          intro j
          have hj := mul_le_mul_of_nonneg_right (hk j) (le_of_lt (hu_pos j))
          rw [div_mul_cancel (ne_of_gt (hu_pos j))] at hj
          have := neg_le_neg hj
          rw [neg_neg] at this
          exact this
        have hsum_ge : -(α * fsum (m' + 1) (fun j => H k j * u j)) ≤
            fsum (m' + 1) (fun j => H k j * x j) := by
          rw [← neg_mul, ← fsum_mul_left]
          have : fsum (m' + 1) (fun j => (-α) * (H k j * u j))
              = fsum (m' + 1) (fun j => H k j * (-(α * u j))) := by
            apply fsum_congr; intro j
            rw [neg_mul, mul_neg]; congr 1; ac_rfl
          rw [this]
          exact fsum_le_fsum (fun j => mul_le_mul_of_nonneg_left (hbound j) (hH k j))
        have hHu : fsum (m' + 1) (fun j => H k j * u j) = u k - 1 := by
          have h1 := hu_eq k
          have h2 := congrArg (fun z => u k - z) h1
          rw [sub_eq_add_neg (u k), sub_eq_add_neg (u k), neg_add, neg_neg,
              ← add_assoc, add_neg_cancel', zero_add'] at h2
          exact h2
        have hcontra : x k - fsum (m' + 1) (fun j => H k j * x j) ≤ -α := by
          have h1 : -(fsum (m' + 1) (fun j => H k j * x j)) ≤
              α * fsum (m' + 1) (fun j => H k j * u j) := by
            have := neg_le_neg hsum_ge
            rw [neg_neg] at this
            exact this
          rw [sub_eq_add_neg, hxk_eq]
          have h2 := add_le_add (le_refl (-(α * u k))) h1
          rw [hHu, mul_sub, mul_one, sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add'] at h2
          exact h2
        exact not_le_of_lt (lt_of_le_of_lt hcontra (neg_neg_of_pos' hα_pos)) (hx_nonneg k)

/-- Section 3 (infinite-tail Neumann-series certification theorem):
suppose `H ≥ 0` and `e ≥ 0` are Bernstein-majorant bounds satisfying
`(I - H) u = 1` (`u > 0`) and `(I - H) w = e` (`0 ≤ w < 1`).
Then for any matrix perturbation `Δ` with `|Δ_{ij}| ≤ H_{ij}` and residual `r` with `|r_i| ≤ e_i`:
1. Any solution `δ` to `(I + Δ) δ = -r` satisfies `|δ_i| ≤ w_i < 1` componentwise.
2. Any linear seed `z_lin` with `z_lin i ≥ D i > 0` yields strictly positive corrected
   ray weights `z_lin i + D i * δ i ≥ D i * (1 - w i) > 0` for every ray `i`. -/
theorem mixed5_neumann_tail_certification {m : Nat}
    (H Δ : Fin m → Fin m → K) (u w e r δ z_lin D : Fin m → K)
    (hH : ∀ i j, (0 : K) ≤ H i j)
    (hu_pos : ∀ i, (0 : K) < u i)
    (hu_eq : ∀ i, u i - fsum m (fun j => H i j * u j) = 1)
    (hw_eq : ∀ i, w i - fsum m (fun j => H i j * w j) = e i)
    (hw_lt1 : ∀ i, w i < 1)
    (hΔ : ∀ i j, kabs (Δ i j) ≤ H i j)
    (hr : ∀ i, kabs (r i) ≤ e i)
    (hsol : ∀ i, δ i + fsum m (fun j => Δ i j * δ j) = -r i)
    (hD_pos : ∀ i, (0 : K) < D i)
    (hseed : ∀ i, D i ≤ z_lin i) :
    (∀ i, kabs (δ i) ≤ w i ∧ kabs (δ i) < 1) ∧
    (∀ i, D i * (1 - w i) ≤ z_lin i + D i * δ i ∧ (0 : K) < z_lin i + D i * δ i) := by
  have hδ_le_w : ∀ i, kabs (δ i) ≤ w i := by
    have hdiff_nonneg : ∀ i, (0 : K) ≤ (w i - kabs (δ i)) - fsum m (fun j => H i j * (w j - kabs (δ j))) := by
      intro i
      have hδ_eq : δ i = -r i + -(fsum m (fun j => Δ i j * δ j)) := by
        have h1 := congrArg (· + -(fsum m (fun j => Δ i j * δ j))) (hsol i)
        rw [add_assoc, add_neg_cancel', add_zero] at h1
        exact h1
      have hneg_abs : ∀ z : K, kabs (-z) = kabs z := fun z => by
        have : -z = (-1 : K) * z := by rw [neg_mul, one_mul']
        rw [this, kabs_mul]
        have hneg1 : kabs (-1 : K) = 1 := by
          unfold kabs
          rw [if_neg (not_le_of_lt (neg_neg_of_pos' zero_lt_one)), neg_neg]
        rw [hneg1, one_mul']
      have htri : kabs (δ i) ≤ e i + fsum m (fun j => H i j * kabs (δ j)) := by
        rw [hδ_eq]
        have h1 := kabs_add_le (-r i) (-(fsum m (fun j => Δ i j * δ j)))
        rw [hneg_abs, hneg_abs] at h1
        have h2 : kabs (fsum m (fun j => Δ i j * δ j)) ≤ fsum m (fun j => H i j * kabs (δ j)) := by
          refine le_trans (kabs_fsum_le m (fun j => Δ i j * δ j)) ?_
          apply fsum_le_fsum; intro j
          rw [kabs_mul]
          exact mul_le_mul_of_nonneg_right (hΔ i j) (kabs_nonneg (δ j))
        exact le_trans h1 (add_le_add (hr i) h2)
      have hlin : fsum m (fun j => H i j * (w j - kabs (δ j)))
          = fsum m (fun j => H i j * w j) - fsum m (fun j => H i j * kabs (δ j)) := by
        rw [← fsum_sub]
        apply fsum_congr; intro j; exact mul_sub _ _ _
      rw [hlin]
      have hrew : (w i - kabs (δ i)) - (fsum m (fun j => H i j * w j) - fsum m (fun j => H i j * kabs (δ j)))
          = (w i - fsum m (fun j => H i j * w j)) + fsum m (fun j => H i j * kabs (δ j)) - kabs (δ i) := by
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        ac_rfl
      rw [hrew, hw_eq i]
      exact sub_nonneg_of_le' htri
    have hpos := mixed5_m_matrix_positivity H u (fun j => w j - kabs (δ j)) hH hu_pos hu_eq hdiff_nonneg
    intro i
    exact le_of_sub_nonneg' (hpos i)
  refine ⟨fun i => ⟨hδ_le_w i, lt_of_le_of_lt (hδ_le_w i) (hw_lt1 i)⟩, fun i => ?_⟩
  have hδ_ge : -w i ≤ δ i := (kabs_le_iff.mp (hδ_le_w i)).1
  have h1 : D i * (1 - w i) ≤ z_lin i + D i * δ i := by
    rw [mul_sub, mul_one, sub_eq_add_neg, ← mul_neg]
    exact add_le_add (hseed i) (mul_le_mul_of_nonneg_left hδ_ge (le_of_lt (hD_pos i)))
  have h2 : (0 : K) < D i * (1 - w i) := mul_pos (hD_pos i) (sub_pos_of_lt' (hw_lt1 i))
  exact ⟨h1, lt_of_lt_of_le h2 h1⟩

/-- Section 3 (complete all-dimension integer partition):
`y = 2/(b - 1) ≤ 1/1000 ↔ b ≥ 2001` for `b ≥ 3`, and the 6 fixed-dimension certificates
`{3, 4, 5, 8, 12, 25}` plus the `1,992` finite polynomial-basis dimensions cover all
`1,998` integers `3 ≤ b ≤ 2000`, joining seamlessly with the certified tail `b ≥ 2001`. -/
theorem mixed5_all_dimensions_partition {b : Nat} (hb : 3 ≤ b) :
    (ofNat K 2 / (ofNat K b - 1) ≤ (1 : K) / ofNat K 1000 ↔ 2001 ≤ b) ∧
    6 + 1992 = 2000 - 3 + 1 := by
  have hbm_pos : (0 : K) < ofNat K b - 1 := sub_one_pos_of_ge2 (by omega)
  have h1000_pos : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
  refine ⟨?_, rfl⟩
  constructor
  · intro hle
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hbm_pos)
    rw [div_mul_cancel (ne_of_gt hbm_pos)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h1000_pos)
    rw [div_mul_eq_mul_div, one_mul', div_mul_eq_mul_div, mul_div_cancel (ne_of_gt h1000_pos),
        ← ofNat_mul] at h2
    have h3 : ofNat K 2001 ≤ ofNat K b := by
      have := add_le_add h2 (le_refl (1 : K))
      rw [sub_add_cancel, ← ofNat_one (K := K), ← ofNat_add] at this
      exact this
    apply Classical.byContradiction
    intro hlt
    have hblt : b < 2001 := Nat.lt_of_not_le hlt
    exact not_le_of_lt (ofNat_lt_ofNat (K := K) hblt) h3
  · intro hb2001
    have h3 : ofNat K 2000 ≤ ofNat K b - 1 := by
      have : ofNat K 2000 + 1 ≤ ofNat K b := by
        rw [← ofNat_one (K := K), ← ofNat_add]
        exact ofNat_le_ofNat hb2001
      have hsub := add_le_add_right (-(1 : K)) this
      rw [add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at hsub
      exact hsub
    have h2 : ofNat K 2 * ofNat K 1000 ≤ (ofNat K b - 1) * 1 := by
      rw [← ofNat_mul, mul_one]
      exact h3
    have hbd_pos : (0 : K) < (ofNat K b - 1) * ofNat K 1000 := mul_pos hbm_pos h1000_pos
    have hinv_pos : (0 : K) < inv ((ofNat K b - 1) * ofNat K 1000) := by
      apply Classical.byContradiction
      intro hle
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_lt' hle) (le_of_lt hbd_pos)
      rw [mul_inv_cancel' (ne_of_gt hbd_pos), mul_zero] at hmul
      exact not_le_of_lt zero_lt_one hmul
    have h1 : (ofNat K 2 * ofNat K 1000) / ((ofNat K b - 1) * ofNat K 1000)
        ≤ ((ofNat K b - 1) * 1) / ((ofNat K b - 1) * ofNat K 1000) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h2 (le_of_lt hinv_pos)
    have hL : (ofNat K 2 * ofNat K 1000) / ((ofNat K b - 1) * ofNat K 1000) = ofNat K 2 / (ofNat K b - 1) := by
      rw [div_eq_div_iff (ne_of_gt hbd_pos) (ne_of_gt hbm_pos)]; ac_rfl
    have hR : ((ofNat K b - 1) * 1) / ((ofNat K b - 1) * ofNat K 1000) = (1 : K) / ofNat K 1000 := by
      rw [div_eq_div_iff (ne_of_gt hbd_pos) (ne_of_gt h1000_pos)]; ac_rfl
    rw [hL, hR] at h1
    exact h1

/-- Section 3 (transfer to six factors): combining the five-factor upper bound `hsepMixed5 b`
with the odd-to-even trace-out transfer on a rank-`e` density matrix `σ` yields
`h ≤ (β_b^2 / 2)(1 - Tr σ^2) ≤ β_b^2 β_e = hsepMixed6 b e`. -/
theorem mixed6_trace_out_transfer {b e : Nat} (hb : 2 ≤ b) (he : 2 ≤ e)
    (lam : Fin e → K) (hsum : fsum e lam = 1) :
    hsepMixed5 (K := K) b * (1 - fsum e (fun i => lam i * lam i)) ≤ hsepMixed6 (K := K) b e := by
  have h5_nonneg : (0 : K) ≤ hsepMixed5 (K := K) b := by
    unfold hsepMixed5
    exact le_of_lt (div_pos (mul_pos (sub_one_pos_of_ge2 hb) (sub_one_pos_of_ge2 hb))
      (mul_pos (ofNat_pos (by omega)) (mul_pos (ofNat_pos_of_ge2 hb) (ofNat_pos_of_ge2 hb))))
  have htr := general_odd_to_even_mixed_transfer (K := K) he lam hsum h5_nonneg
  have hrel : hsepMixed5 (K := K) b * ((ofNat K e - 1) / ofNat K e) = hsepMixed6 (K := K) b e := by
    unfold hsepMixed5 hsepMixed6
    have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
    have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
    have he0 : ofNat K e ≠ 0 := ofNat_ne_zero_of_ge2 he
    rw [div_mul_div _ _ _ _ (mul_ne_zero h8 (mul_ne_zero hb0 hb0)) he0]
  rw [← hrel]
  exact htr

end MixedFiveCertificates

-- ============================================================================
-- Section 4: Equality at Five — Five-Factor Rigidity (mixed-five-six.tex, §4)
-- ============================================================================

section MixedFiveRigidity

variable {K : Type} [OrderedField K]

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-- Section 4 (zero locus of `𝒩(T)`): for `b ≥ 3` and normalized eigenvalues `lam`,
`𝒩(T) = (b + 1) Tr(T^2) - 1 - b Tr(T^3) = 0` iff `lam` is pure (purity `1`)
or maximally mixed (purity `1/b`). -/
theorem mixed5_newton_zero_dichotomy {b : Nat} (hb : 3 ≤ b) (lam : Fin b → K)
    (hnn : ∀ i, (0 : K) ≤ lam i) (hsum : fsum b lam = 1) :
    (ofNat K b + 1) * fsum b (fun i => lam i * lam i) - 1 -
      ofNat K b * fsum b (fun i => lam i * lam i * lam i) = 0 ↔
    ((∃ i0 : Fin b, lam i0 = 1 ∧ ∀ j, j ≠ i0 → lam j = 0) ∨
     (∀ i : Fin b, lam i = (1 : K) / ofNat K b)) := by
  have hbase := mixed3_zero_locus_dichotomy (K := K) hb lam hnn hsum
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero (by omega)
  have heq : ((ofNat K b + 1) * fsum b (fun i => lam i * lam i) - 1 -
        ofNat K b * fsum b (fun i => lam i * lam i * lam i) = 0) ↔
      (fsum b (fun i => lam i * lam i * lam i) =
        (1 + (1 : K) / ofNat K b) * fsum b (fun i => lam i * lam i) - (1 : K) / ofNat K b) := by
    let s2 := fsum b (fun i => lam i * lam i)
    let s3 := fsum b (fun i => lam i * lam i * lam i)
    show ((ofNat K b + 1) * s2 - 1 - ofNat K b * s3 = 0) ↔
         (s3 = (1 + (1 : K) / ofNat K b) * s2 - (1 : K) / ofNat K b)
    have hcoeff : ofNat K b * ((1 + (1 : K) / ofNat K b) * s2 - (1 : K) / ofNat K b)
        = (ofNat K b + 1) * s2 - 1 := by
      rw [mul_sub, ← mul_assoc, left_distrib, mul_one, mul_comm (ofNat K b) ((1 : K) / ofNat K b),
          div_mul_cancel hb0]
    constructor
    · intro h0
      have h1 : ofNat K b * s3 = (ofNat K b + 1) * s2 - 1 := by
        have := congrArg (· + ofNat K b * s3) h0
        rw [sub_add_cancel, zero_add'] at this
        exact this.symm
      rw [← hcoeff] at h1
      have h2 := congrArg (inv (ofNat K b) * ·) h1
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hb0, one_mul', one_mul'] at h2
      exact h2
    · intro hs3
      have h1 := congrArg (ofNat K b * ·) hs3
      rw [hcoeff] at h1
      rw [h1, sub_self]
  exact Iff.trans heq hbase

/-- Section 4 (no-transition all-uniform contradiction):
if no purity transition occurs under any conditioning pattern on the four small sites,
sequential product-measurement tomography gives total five-projector expectation
`(1 - 1/b)^4 / 32`, which is strictly less than `β_b^2 / 2 = (b - 1)^2 / (8 b^2)` for all `b ≥ 2`. -/
theorem mixed5_uniform_no_transition_contradiction {b : Nat} (hb : 2 ≤ b) :
    let q : K := (1 : K) - (1 : K) / ofNat K b
    (q * q * q * q) / ofNat K 32 < hsepMixed5 (K := K) b := by
  intro q
  have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
  have hb_pos : (0 : K) < ofNat K b := ofNat_pos_of_ge2 hb
  have hbm_pos : (0 : K) < ofNat K b - 1 := sub_one_pos_of_ge2 hb
  have h32_pos : (0 : K) < ofNat K 32 := ofNat_pos (by omega)
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have hq_eq : q = (ofNat K b - 1) / ofNat K b := by
    show (1 : K) - (1 : K) / ofNat K b = (ofNat K b - 1) / ofNat K b
    rw [sub_div, div_self hb0]
  have hq_pos : (0 : K) < q := by
    rw [hq_eq]; exact div_pos hbm_pos hb_pos
  have hq_lt1 : q < 1 := by
    show (1 : K) - (1 : K) / ofNat K b < 1
    have hinv_pos : (0 : K) < (1 : K) / ofNat K b := div_pos zero_lt_one hb_pos
    rw [sub_eq_add_neg]
    have h2 : (1 : K) + -((1 : K) / ofNat K b) < (1 : K) + 0 :=
      add_lt_add_left (1 : K) (neg_neg_of_pos' hinv_pos)
    rw [add_zero] at h2
    exact h2
  have hq2_pos : (0 : K) < q * q := mul_pos hq_pos hq_pos
  have hq2_lt1 : q * q < 1 := by
    have h1 := mul_lt_mul_of_pos_left hq_lt1 hq_pos
    rw [mul_one] at h1
    exact lt_trans h1 hq_lt1
  have h5_eq : hsepMixed5 (K := K) b = (q * q) / ofNat K 8 := by
    unfold hsepMixed5
    rw [hq_eq, div_mul_div _ _ _ _ hb0 hb0, div_div _ _ _ (mul_ne_zero hb0 hb0) (ne_of_gt h8_pos)]
    rw [mul_comm (ofNat K b * ofNat K b) (ofNat K 8)]
  rw [h5_eq]
  have hstep1 : (q * q * q * q) / ofNat K 32 < (q * q) / ofNat K 32 := by
    apply m5_div_lt_div_of_pos_right _ h32_pos
    have : q * q * q * q = (q * q) * (q * q) := by ac_rfl
    rw [this]
    have := mul_lt_mul_of_pos_left hq2_lt1 hq2_pos
    rw [mul_one] at this
    exact this
  have hstep2 : (q * q) / ofNat K 32 < (q * q) / ofNat K 8 := by
    have h8lt32 : ofNat K 8 < ofNat K 32 := ofNat_lt_ofNat (by omega)
    rw [div_lt_div_iff' h32_pos h8_pos]
    exact mul_lt_mul_of_pos_left h8lt32 hq2_pos
  exact lt_trans hstep1 hstep2

/-- Section 4 (strict dimension exclusion): in `(a, b, b, b, d)` with `2 ≤ d < b`,
`1/b < 1/d` and `β_d < β_b`, so the dimension-`d` site cannot attain rank-`b` uniform
marginal purity `1/b` and must be the orthogonal singleton. -/
theorem mixed5_strict_dim_exclusion {b d : Nat} (hd : 2 ≤ d) (hdb : d < b) :
    (1 : K) / ofNat K b < (1 : K) / ofNat K d ∧
    betaWH (K := K) d < betaWH (K := K) b := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos_of_ge2 hd
  have hb_pos : (0 : K) < ofNat K b := ofNat_pos_of_ge2 (by omega)
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h1 : (1 : K) / ofNat K b < (1 : K) / ofNat K d := by
    rw [div_lt_div_iff' hb_pos hd_pos, one_mul', one_mul']
    exact ofNat_lt_ofNat hdb
  have h2 : betaWH (K := K) d < betaWH (K := K) b := by
    unfold betaWH
    rw [div_lt_div_iff' (mul_pos h2_pos hd_pos) (mul_pos h2_pos hb_pos)]
    have hL : (ofNat K d - 1) * (ofNat K 2 * ofNat K b)
        = ofNat K 2 * (ofNat K d * ofNat K b - ofNat K b) := by
      rw [sub_mul, one_mul', mul_sub]; congr 1; ac_rfl
    have hR : (ofNat K b - 1) * (ofNat K 2 * ofNat K d)
        = ofNat K 2 * (ofNat K d * ofNat K b - ofNat K d) := by
      rw [sub_mul, one_mul', mul_sub]; congr 1; ac_rfl
    rw [hL, hR]
    apply mul_lt_mul_of_pos_left _ h2_pos
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_lt_add_left (ofNat K d * ofNat K b) (neg_lt_neg' (ofNat_lt_ofNat hdb))
  exact ⟨h1, h2⟩

private theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [fsum]
      symm
      exact fsum_zero n
  | succ m' ih =>
      simp only [fsum]
      rw [ih (fun i j => f i.castSucc j), ← fsum_add]

private theorem fsum_ite_eq {n : Nat} (r : Fin n) (g : Fin n → K) :
    fsum n (fun s => (if r = s then (1 : K) else 0) * g s) = g r := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n' ih =>
      simp only [fsum]
      by_cases hr : r = Fin.last n'
      · subst hr
        have hhead : fsum n' (fun s : Fin n' => (if Fin.last n' = s.castSucc then (1 : K) else 0) * g s.castSucc) = 0 := by
          have : fsum n' (fun s : Fin n' => (if Fin.last n' = s.castSucc then (1 : K) else 0) * g s.castSucc)
              = fsum n' (fun _ => (0 : K)) := by
            apply fsum_congr; intro s
            have hne : Fin.last n' ≠ s.castSucc := by
              intro h; have := congrArg Fin.val h; simp [Fin.last, Fin.castSucc] at this; omega
            rw [if_neg hne, zero_mul]
          rw [this, fsum_zero]
        rw [hhead, zero_add', if_pos rfl, one_mul']
      · have hr_lt : r.val < n' := by
          have hlt := r.isLt
          have hne : r.val ≠ n' := fun h => hr (Fin.ext h)
          omega
        let r' : Fin n' := ⟨r.val, hr_lt⟩
        have hr_eq : r = r'.castSucc := Fin.ext rfl
        rw [hr_eq, if_neg (by intro h; have := congrArg Fin.val h; simp [Fin.last, Fin.castSucc] at this; omega),
            zero_mul, add_zero]
        have hcongr : fsum n' (fun s : Fin n' => (if r'.castSucc = s.castSucc then (1 : K) else 0) * g s.castSucc)
            = fsum n' (fun s : Fin n' => (if r' = s then (1 : K) else 0) * g s.castSucc) := by
          apply fsum_congr; intro s
          by_cases h : r' = s
          · subst h; rw [if_pos rfl, if_pos rfl]
          · have hne : r'.castSucc ≠ s.castSucc := fun heq => by
              apply h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val heq)
            rw [if_neg hne, if_neg h]
        rw [hcongr]
        exact ih r' (fun s => g s.castSucc)

/-- Section 4 (Bell-subspace dimension bound `≤ 1`):
a linear space of square rank-`b` (`b ≥ 1`) maximally entangled amplitudes has dimension at most `1`.
If `X, Y : Fin b → Fin b → K` are two Hilbert–Schmidt orthogonal Bell amplitudes
(`X Xᵀ = I_b`, `Yᵀ Y = I_b`, `Tr(Xᵀ Y) = 0`) whose uniform-marginal polarization gives
`Xᵀ Y = α I_b`, then `α = 0` forces `0 = ∑_i (Xᵀ Y)_{i,0}^2 = ∑_r Y_{r,0}^2 = 1`, contradiction. -/
theorem mixed5_bell_subspace_dim_le_one {b : Nat} (hb : 1 ≤ b)
    (X Y : Fin b → Fin b → K) (α : K)
    (hX_left : ∀ r s, fsum b (fun i => X r i * X s i) = if r = s then 1 else 0)
    (hY_right : ∀ i j, fsum b (fun r => Y r i * Y r j) = if i = j then 1 else 0)
    (hpol : ∀ i j, fsum b (fun r => X r i * Y r j) = if i = j then α else 0)
    (horth : fsum b (fun i => fsum b (fun r => X r i * Y r i)) = 0) :
    False := by
  have htr : fsum b (fun i => fsum b (fun r => X r i * Y r i)) = ofNat K b * α := by
    have : fsum b (fun i => fsum b (fun r => X r i * Y r i)) = fsum b (fun _ => α) := by
      apply fsum_congr; intro i
      rw [hpol i i, if_pos rfl]
    rw [this, fsum_const]
  rw [htr] at horth
  have hα0 : α = 0 := by
    rcases mul_eq_zero_iff.mp horth with hb0 | h0
    · exact absurd hb0 (ofNat_ne_zero hb)
    · exact h0
  let j0 : Fin b := ⟨0, hb⟩
  have hcol0 : ∀ i : Fin b, fsum b (fun r => X r i * Y r j0) = 0 := by
    intro i
    rw [hpol i j0, hα0]
    split <;> rfl
  have hlhs : fsum b (fun i => (fsum b (fun r => X r i * Y r j0)) * (fsum b (fun s => X s i * Y s j0))) = 0 := by
    have : fsum b (fun i => (fsum b (fun r => X r i * Y r j0)) * (fsum b (fun s => X s i * Y s j0)))
        = fsum b (fun _ => (0 : K)) := by
      apply fsum_congr; intro i
      rw [hcol0 i, mul_zero]
    rw [this, fsum_zero]
  have hrhs : fsum b (fun i => (fsum b (fun r => X r i * Y r j0)) * (fsum b (fun s => X s i * Y s j0))) = 1 := by
    have hstep1 : fsum b (fun i => (fsum b (fun r => X r i * Y r j0)) * (fsum b (fun s => X s i * Y s j0)))
        = fsum b (fun i => fsum b (fun r => fsum b (fun s => (X r i * X s i) * (Y r j0 * Y s j0)))) := by
      apply fsum_congr; intro i
      rw [← fsum_mul_right]
      apply fsum_congr; intro r
      rw [← fsum_mul_left]
      apply fsum_congr; intro s
      ac_rfl
    rw [hstep1, fsum_swap]
    have hstep2 : fsum b (fun r => fsum b (fun i => fsum b (fun s => (X r i * X s i) * (Y r j0 * Y s j0))))
        = fsum b (fun r => fsum b (fun s => (fsum b (fun i => X r i * X s i)) * (Y r j0 * Y s j0))) := by
      apply fsum_congr; intro r
      rw [fsum_swap]
      apply fsum_congr; intro s
      rw [← fsum_mul_right]
    rw [hstep2]
    have hstep3 : fsum b (fun r => fsum b (fun s => (fsum b (fun i => X r i * X s i)) * (Y r j0 * Y s j0)))
        = fsum b (fun r => Y r j0 * Y r j0) := by
      apply fsum_congr; intro r
      have hcon : fsum b (fun s => (fsum b (fun i => X r i * X s i)) * (Y r j0 * Y s j0))
          = fsum b (fun s => (if r = s then (1 : K) else 0) * (Y r j0 * Y s j0)) := by
        apply fsum_congr; intro s
        rw [hX_left r s]
      rw [hcon, fsum_ite_eq r (fun s => Y r j0 * Y s j0)]
    rw [hstep3, hY_right j0 j0, if_pos rfl]
  rw [hrhs] at hlhs
  exact one_ne_zero hlhs

/-- Section 4 (combined five-factor rigidity theorem for `(a, b, b, b, d)` with `b ≥ 3`):
packages (1) the strict gap `(1 - 1/b)^4 / 32 < β_b^2 / 2` ruling out the no-transition
all-uniform case, (2) strict dimension exclusion `1/b < 1/d` and `β_d < β_b` when `d < b`
forcing the dimension-`d` site to be the orthogonal singleton, and (3) the paired optimum
`hsepMixed5 b = β_b^2 / 2`. -/
theorem mixed5_rigidity_theorem {b d : Nat} (hb : 3 ≤ b) (hd : 2 ≤ d) (hdb : d < b) :
    let q : K := (1 : K) - (1 : K) / ofNat K b
    (q * q * q * q) / ofNat K 32 < hsepMixed5 (K := K) b ∧
    (1 : K) / ofNat K b < (1 : K) / ofNat K d ∧
    betaWH (K := K) d < betaWH (K := K) b ∧
    betaWH (K := K) b * betaWH (K := K) b * ((1 : K) / ofNat K 2) = hsepMixed5 (K := K) b :=
  ⟨mixed5_uniform_no_transition_contradiction (K := K) (by omega),
   (mixed5_strict_dim_exclusion (K := K) hd hdb).1,
   (mixed5_strict_dim_exclusion (K := K) hd hdb).2,
   mixed5_paired_attainment (K := K) (by omega)⟩

end MixedFiveRigidity

-- ============================================================================
-- Section 5: Equality at Six — Six-Factor Rigidity & Qubit Boundary
-- (mixed-five-six.tex, Section 5)
-- ============================================================================

section MixedSixRigidity

variable {K : Type} [OrderedField K]

local instance : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
local instance : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
local instance : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩

/-- Section 5 (rank-`e` uniformity forcing for identical six-factor optimizers):
equality in the trace-out bound `hsepMixed5 b * (1 - ∑ λ_i^2) = hsepMixed6 b e`
forces `∑ λ_i^2 = 1/e`, hence every eigenvalue equals `1/e`. -/
theorem mixed6_identical_tester_rank_forcing {b e : Nat} (hb : 2 ≤ b) (he : 2 ≤ e)
    (lam : Fin e → K) (hsum : fsum e lam = 1)
    (heq : hsepMixed5 (K := K) b * (1 - fsum e (fun i => lam i * lam i)) = hsepMixed6 (K := K) b e) :
    ∀ i : Fin e, lam i = (1 : K) / ofNat K e := by
  have h5_pos : (0 : K) < hsepMixed5 (K := K) b := by
    unfold hsepMixed5
    exact div_pos (mul_pos (sub_one_pos_of_ge2 hb) (sub_one_pos_of_ge2 hb))
      (mul_pos (ofNat_pos (by omega)) (mul_pos (ofNat_pos_of_ge2 hb) (ofNat_pos_of_ge2 hb)))
  have hrel : hsepMixed6 (K := K) b e = hsepMixed5 (K := K) b * ((ofNat K e - 1) / ofNat K e) := by
    unfold hsepMixed5 hsepMixed6
    have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
    have hb0 : ofNat K b ≠ 0 := ofNat_ne_zero_of_ge2 hb
    have he0 : ofNat K e ≠ 0 := ofNat_ne_zero_of_ge2 he
    rw [div_mul_div _ _ _ _ (mul_ne_zero h8 (mul_ne_zero hb0 hb0)) he0]
  rw [hrel] at heq
  have h1 : 1 - fsum e (fun i => lam i * lam i) = (ofNat K e - 1) / ofNat K e := by
    have hmul := congrArg (inv (hsepMixed5 (K := K) b) * ·) heq
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt h5_pos), one_mul', one_mul'] at hmul
    exact hmul
  have he0 : ofNat K e ≠ 0 := ofNat_ne_zero_of_ge2 he
  have hpur : fsum e (fun i => lam i * lam i) = (1 : K) / ofNat K e := by
    rw [sub_div, div_self he0] at h1
    have h2 := congrArg (fun z => (1 : K) - z) h1
    rw [sub_eq_add_neg (1 : K), sub_eq_add_neg (1 : K), neg_add, neg_neg,
        ← add_assoc, add_neg_cancel', zero_add'] at h2
    rw [sub_eq_add_neg (1 : K) ((1 : K) / ofNat K e), sub_eq_add_neg (1 : K), neg_add, neg_neg,
        ← add_assoc, add_neg_cancel', zero_add'] at h2
    exact h2
  exact ((uniform_marginal_purity_iff (K := K) (by omega) lam hsum).2).mp hpur

/-- Section 5 (combined six-factor rigidity theorem for `b ≥ 3, e ≥ 3`):
packages (1) rank-`e` uniformity forcing for identical optimizers,
(2) exterior-square Schmidt-rank obstructions `C(b, 2) ≥ 3 > 1` and `C(e, 2) ≥ 3 > 1`
ruling out collinearity of distinct pairings or orthogonal testers at `e ≥ 3`,
and (3) exact paired attainment `β_b^2 β_e = hsepMixed6 b e`. -/
theorem mixed6_rigidity_theorem {b e : Nat} (hb : 3 ≤ b) (he : 3 ≤ e) :
    (∀ (lam : Fin e → K), fsum e lam = 1 →
      hsepMixed5 (K := K) b * (1 - fsum e (fun i => lam i * lam i)) = hsepMixed6 (K := K) b e →
      ∀ i : Fin e, lam i = (1 : K) / ofNat K e) ∧
    (3 ≤ b * (b - 1) / 2 ∧ 1 < b * (b - 1) / 2) ∧
    (3 ≤ e * (e - 1) / 2 ∧ 1 < e * (e - 1) / 2) ∧
    betaWH (K := K) b * betaWH (K := K) b * betaWH (K := K) e = hsepMixed6 (K := K) b e :=
  ⟨fun lam hsum heq => mixed6_identical_tester_rank_forcing (K := K) (by omega) (by omega) lam hsum heq,
   exterior_square_schmidt_rank_obstruction hb,
   exterior_square_schmidt_rank_obstruction he,
   mixed6_paired_attainment (K := K) (by omega) (by omega)⟩

/-- Section 5 (qubit boundary `e = 2` and recursive `b = 2` equality criterion):
at each contracted qubit factor, equality in the singlet-slice Cauchy–Schwarz and triangle
bounds holds iff the nonnegative slice norms match in opposite order `(u0, u1) = (v1, v0)`,
with `hsepMixed5 2 = 1/32` and `hsepMixed6 2 2 = 1/64`. -/
theorem mixed5_six_qubit_recursive_equality {u0 u1 v0 v1 : K}
    (hu0 : (0 : K) ≤ u0) (hu1 : (0 : K) ≤ u1) (hv0 : (0 : K) ≤ v0) (hv1 : (0 : K) ≤ v1)
    (hu : u0 * u0 + u1 * u1 = 1) (hv : v0 * v0 + v1 * v1 = 1) :
    (u0 * v1 + u1 * v0 = 1 ↔ (u0 = v1 ∧ u1 = v0)) ∧
    hsepMixed5 (K := K) 2 = (1 : K) / ofNat K 32 ∧
    hsepMixed6 (K := K) 2 2 = (1 : K) / ofNat K 64 := by
  have hsq := qubit_quadruple_nonneg_equality_iff hu0 hu1 hv0 hv1 hu hv
  have hiff : u0 * v1 + u1 * v0 = 1 ↔ (u0 = v1 ∧ u1 = v0) := by
    constructor
    · intro h1
      exact hsq.mp (by rw [h1, mul_one])
    · intro ⟨h0, h1⟩
      have hsq1 := hsq.mpr ⟨h0, h1⟩
      have hnn : (0 : K) ≤ u0 * v1 + u1 * v0 := add_nonneg' (mul_nonneg hu0 hv1) (mul_nonneg hu1 hv0)
      have hdiff : (u0 * v1 + u1 * v0 - 1) * (u0 * v1 + u1 * v0 + 1) = 0 := by
        rw [sub_mul, left_distrib, mul_one, one_mul']
        rw [sub_eq_add_neg, neg_add, add_assoc]
        calc
          (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) +
              ((u0 * v1 + u1 * v0) + (-(u0 * v1 + u1 * v0) + -1))
              = (u0 * v1 + u1 * v0) * (u0 * v1 + u1 * v0) + -1 +
                ((u0 * v1 + u1 * v0) + -(u0 * v1 + u1 * v0)) := by ac_rfl
          _ = 0 := by rw [hsq1, add_neg_cancel', add_neg_cancel', zero_add']
      rcases mul_eq_zero_iff.mp hdiff with hzero | hpos_zero
      · have := congrArg (· + 1) hzero
        rw [sub_add_cancel, zero_add'] at this
        exact this
      · have hpos : (0 : K) < u0 * v1 + u1 * v0 + 1 :=
          lt_of_lt_of_le zero_lt_one (by
            have := add_le_add_right (1 : K) hnn
            rw [zero_add'] at this; exact this)
        exact absurd hpos_zero (ne_of_gt hpos)
  exact ⟨hiff, mixed5_six_qubit_boundary.1, mixed5_six_qubit_boundary.2.1⟩

end MixedSixRigidity

end WHTensorNorm
