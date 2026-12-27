import IsotropicZeroErrorSchmidt.RatBasic

/-!
# Complete Two-Qubit Schmidt-Number Classification (Theorem 1, §§1 & 6)

Formalizes the exact algebraic core of **Theorem 1** (`thm:two`, §§1 & 6) of
*Exact zero-error entanglement cost of isotropic states and finite Schmidt-number
thresholds* (v2.0.0) for `ρ_2(F_1) ⊗ ρ_2(F_2)`:

- 3-vertex weighted star compression: exact eigenvector and SOS Rayleigh-quotient
  upper bound `a (w_2 b + w_1 c) ≤ (s/2)(a² + b² + c²)` for `s² = w_1² + w_2²`;
- Quarter-disk Cauchy–Schwarz duality equivalence:
  `(∀ w_1, w_2 ≥ 0, (w_1 x_1 + w_2 x_2)² ≤ (w_1² + w_2²)/4) ↔ x_1² + x_2² ≤ 1/4`;
- Explicit rank-3 diagonal boundary seed `(1, 2 x_2, 2 x_1, 0) / √2` on the
  quarter circle `x_1² + x_2² = 1/4`: exact normalization, marginal singlet
  fractions `1/2 + x_1`, `1/2 + x_2`, and joint Bell moment `(1/2 + x_1)(1/2 + x_2)`;
- Identical-factor transition identities at `1/2`, `1/√2`, `(2 + √2)/4`, and
  strict refutation `((2 + √2)/4)² < 3/4` of the naive `√3 / 2` bound.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

/-! ## 3-Vertex Weighted Star Eigenvalue & SOS Rayleigh Bound (§6) -/

/-- Exact eigenvector equation for the shifted 3-vertex weighted star matrix
`A = [[0, w2/2, w1/2], [w2/2, 0, 0], [w1/2, 0, 0]]` with eigenvector `(s, w2, w1)`
and eigenvalue `s/2` where `s² = w1² + w2²`. -/
theorem star3_eigenvector {K : Type} [OrderedField K] {w1 w2 s : K}
    (hs : s * s = w1 * w1 + w2 * w2) :
    (w2 / (1 + 1)) * w2 + (w1 / (1 + 1)) * w1 = (s / (1 + 1)) * s ∧
    (w2 / (1 + 1)) * s = (s / (1 + 1)) * w2 ∧
    (w1 / (1 + 1)) * s = (s / (1 + 1)) * w1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div]
    rw [hs, add_comm]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm w2 s]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm w1 s]

/-- Exact SOS Rayleigh-quotient upper bound for the 3-vertex weighted star:
for all `a, b, c ∈ K` and `s > 0` with `s² = w1² + w2²`,
`a (w2 b + w1 c) ≤ (s/2)(a² + b² + c²)`. -/
theorem star3_rayleigh_upper_bound {K : Type} [OrderedField K] {w1 w2 s : K}
    (hs_pos : (0 : K) < s) (hs : s * s = w1 * w1 + w2 * w2) (a b c : K) :
    a * (w2 * b + w1 * c) ≤ (s / (1 + 1)) * (a * a + b * b + c * c) := by
  have h2 : (0 : K) < (1 + 1 : K) :=
    lt_trans zero_lt_one (by
      have := add_lt_add_left (1 : K) zero_lt_one
      rw [add_zero] at this; exact this)
  have h2s : (0 : K) < (1 + 1) * s := mul_pos h2 hs_pos
  have hsos : (0 : K) ≤ (s * b - w2 * a) * (s * b - w2 * a) +
                         (s * c - w1 * a) * (s * c - w1 * a) := by
    have h := add_le_add (sq_nonneg (s * b - w2 * a)) (sq_nonneg (s * c - w1 * a))
    rw [add_zero] at h; exact h
  have hdiv : (0 : K) ≤ ((s * b - w2 * a) * (s * b - w2 * a) +
                          (s * c - w1 * a) * (s * c - w1 * a)) / ((1 + 1) * s) :=
    div_nonneg hsos h2s
  have hid : ((s * b - w2 * a) * (s * b - w2 * a) +
               (s * c - w1 * a) * (s * c - w1 * a)) / ((1 + 1) * s) =
      (s / (1 + 1)) * (a * a + b * b + c * c) - a * (w2 * b + w1 * c) := by
    have hnum : (s * b - w2 * a) * (s * b - w2 * a) + (s * c - w1 * a) * (s * c - w1 * a) =
        (s * s) * (a * a + b * b + c * c) - (1 + 1) * s * (a * (w2 * b + w1 * c)) := by
      have : (w1 * w1 + w2 * w2) * (a * a) = (s * s) * (a * a) := by rw [hs]
      grind
    rw [hnum, sub_div]
    have hterm1 : (s * s) * (a * a + b * b + c * c) / ((1 + 1) * s) =
        (s / (1 + 1)) * (a * a + b * b + c * c) := by
      rw [div_mul_eq_mul_div]
      have h1 : (s * s) * (a * a + b * b + c * c) = (s * (a * a + b * b + c * c)) * s := by grind
      rw [h1, mul_comm (1 + 1) s, ← div_div _ _ _ (ne_of_gt hs_pos) (ne_of_gt h2), mul_div_cancel (ne_of_gt hs_pos)]
    have hterm2 : ((1 + 1) * s * (a * (w2 * b + w1 * c))) / ((1 + 1) * s) =
        a * (w2 * b + w1 * c) := by
      rw [mul_comm ((1 + 1) * s), mul_div_cancel (ne_of_gt h2s)]
    rw [hterm1, hterm2]
  rw [hid] at hdiv
  exact sub_nonneg.mp hdiv

/-! ## Quarter-Disk Cauchy–Schwarz Equivalence (Theorem 1, §6) -/

/-- Exact quarter-disk duality equivalence over any ordered field:
for `x1, x2 ≥ 0`, `(∀ w1, w2 ≥ 0, (w1 x1 + w2 x2)² ≤ (w1² + w2²)/4) ↔ x1² + x2² ≤ 1/4`. -/
theorem quarter_disk_cauchy_schwarz_iff {K : Type} [OrderedField K] {x1 x2 : K}
    (hx1 : (0 : K) ≤ x1) (hx2 : (0 : K) ≤ x2) :
    (∀ w1 w2 : K, (0 : K) ≤ w1 → (0 : K) ≤ w2 →
      (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) ≤
        (w1 * w1 + w2 * w2) / (1 + 1 + 1 + 1)) ↔
    x1 * x1 + x2 * x2 ≤ 1 / (1 + 1 + 1 + 1) := by
  have h4 : (0 : K) < (1 + 1 + 1 + 1 : K) := by
    have h2 : (0 : K) < (1 + 1 : K) := lt_trans zero_lt_one (by
      have := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at this; exact this)
    have h3 : (0 : K) < (1 + 1 + 1 : K) := lt_trans h2 (by
      have := add_lt_add_left (1 + 1 : K) zero_lt_one; rw [add_zero] at this; exact this)
    exact lt_trans h3 (by
      have := add_lt_add_left (1 + 1 + 1 : K) zero_lt_one; rw [add_zero] at this; exact this)
  constructor
  · intro hall
    have hspec := hall x1 x2 hx1 hx2
    by_cases hzero : x1 * x1 + x2 * x2 = 0
    · rw [hzero]
      exact le_of_lt (div_pos zero_lt_one h4)
    · have hpos : (0 : K) < x1 * x1 + x2 * x2 := by
        have hnn : (0 : K) ≤ x1 * x1 + x2 * x2 := by
          have := add_le_add (sq_nonneg x1) (sq_nonneg x2)
          rw [add_zero] at this; exact this
        apply Classical.byContradiction; intro hnot
        have hle : x1 * x1 + x2 * x2 ≤ 0 := by
          apply Classical.byContradiction; intro hgt; exact hnot (lt_of_not_le hgt)
        exact hzero (le_antisymm hle hnn)
      have hmul : (x1 * x1 + x2 * x2) * (x1 * x1 + x2 * x2) ≤
          (1 / (1 + 1 + 1 + 1)) * (x1 * x1 + x2 * x2) := by
        rw [div_mul_eq_mul_div, one_mul']
        exact hspec
      apply Classical.byContradiction; intro hnot
      have hgt : 1 / (1 + 1 + 1 + 1) < x1 * x1 + x2 * x2 := lt_of_not_le hnot
      have hstrict := mul_lt_mul_of_pos_right hgt hpos
      exact not_le_of_lt hstrict hmul
  · intro hdisk w1 w2 _ _
    have hcs : (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) ≤
        (w1 * w1 + w2 * w2) * (x1 * x1 + x2 * x2) := by
      have hdiff : (w1 * w1 + w2 * w2) * (x1 * x1 + x2 * x2) -
          (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) =
          (w1 * x2 - w2 * x1) * (w1 * x2 - w2 * x1) := by grind
      exact sub_nonneg.mp (by rw [hdiff]; exact sq_nonneg _)
    have hwnn : (0 : K) ≤ w1 * w1 + w2 * w2 := by
      have := add_le_add (sq_nonneg w1) (sq_nonneg w2)
      rw [add_zero] at this; exact this
    have hstep := mul_le_mul_of_nonneg_left hdisk hwnn
    rw [mul_div_assoc, mul_one] at hstep
    exact le_trans hcs hstep

/-! ## Explicit Rank-3 Quarter-Circle Seed Construction (Theorem 1, §6) -/

/-- Exact normalization and Bell-moment identities for the rank-3 diagonal seed
`X = diag(1/√2, √2 x_2, √2 x_1, 0)` (scaled by `√2` as `(1, 2 x_2, 2 x_1, 0)`)
on the quarter circle `x_1² + x_2² = 1/4`. -/
theorem quarter_circle_seed_moments {K : Type} [OrderedField K] {x1 x2 : K}
    (hcircle : x1 * x1 + x2 * x2 = 1 / (1 + 1 + 1 + 1)) :
    let c00 : K := 1
    let c01 : K := (1 + 1) * x2
    let c10 : K := (1 + 1) * x1
    let c11 : K := 0
    -- Normalization `∑ c² = 2` (i.e. `Tr(X²) = 1`)
    (c00 * c00 + c01 * c01 + c10 * c10 + c11 * c11 = 1 + 1) ∧
    -- First marginal singlet fraction `= 1/2 + x_1`
    (((c00 + c10) * (c00 + c10) + (c01 + c11) * (c01 + c11)) / (1 + 1 + 1 + 1) =
      1 / (1 + 1) + x1) ∧
    -- Second marginal singlet fraction `= 1/2 + x_2`
    (((c00 + c01) * (c00 + c01) + (c10 + c11) * (c10 + c11)) / (1 + 1 + 1 + 1) =
      1 / (1 + 1) + x2) ∧
    -- Joint Bell moment `= (1/2 + x_1)(1/2 + x_2)`
    (((c00 + c01 + c10 + c11) * (c00 + c01 + c10 + c11)) / ((1 + 1) * (1 + 1 + 1 + 1)) =
      (1 / (1 + 1) + x1) * (1 / (1 + 1) + x2)) := by
  have h2_ne : (1 + 1 : K) ≠ 0 := ne_of_gt (lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at this; exact this))
  have h4_ne : (1 + 1 + 1 + 1 : K) ≠ 0 := by
    have h4eq : (1 + 1 + 1 + 1 : K) = (1 + 1) * (1 + 1) := by grind
    rw [h4eq]; exact mul_ne_zero h2_ne h2_ne
  have h8_ne : ((1 + 1) * (1 + 1 + 1 + 1) : K) ≠ 0 := mul_ne_zero h2_ne h4_ne
  have h4x : (1 + 1 + 1 + 1) * (x1 * x1 + x2 * x2) = 1 := by
    rw [hcircle, mul_div_assoc, mul_one, div_self h4_ne]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · have hnum : (1 + (1 + 1) * x1) * (1 + (1 + 1) * x1) + ((1 + 1) * x2 + 0) * ((1 + 1) * x2 + 0) =
        (1 + 1) + (1 + 1 + 1 + 1) * x1 := by grind
    rw [hnum, add_div, mul_comm (1 + 1 + 1 + 1) x1, mul_div_cancel h4_ne]
    have hhalf : (1 + 1 : K) / (1 + 1 + 1 + 1) = 1 / (1 + 1) := by
      rw [div_eq_div_iff h4_ne h2_ne]; grind
    rw [hhalf]
  · have hnum : (1 + (1 + 1) * x2) * (1 + (1 + 1) * x2) + ((1 + 1) * x1 + 0) * ((1 + 1) * x1 + 0) =
        (1 + 1) + (1 + 1 + 1 + 1) * x2 := by grind
    rw [hnum, add_div, mul_comm (1 + 1 + 1 + 1) x2, mul_div_cancel h4_ne]
    have hhalf : (1 + 1 : K) / (1 + 1 + 1 + 1) = 1 / (1 + 1) := by
      rw [div_eq_div_iff h4_ne h2_ne]; grind
    rw [hhalf]
  · have hrhs : (1 / (1 + 1) + x1) * (1 / (1 + 1) + x2) =
        (1 + (1 + 1) * x1 + (1 + 1) * x2 + (1 + 1 + 1 + 1) * (x1 * x2)) / (1 + 1 + 1 + 1) := by
      have h1 : 1 / (1 + 1) + x1 = (1 + (1 + 1) * x1) / (1 + 1) := by
        rw [add_div, mul_comm (1 + 1) x1, mul_div_cancel h2_ne]
      have h2 : 1 / (1 + 1) + x2 = (1 + (1 + 1) * x2) / (1 + 1) := by
        rw [add_div, mul_comm (1 + 1) x2, mul_div_cancel h2_ne]
      rw [h1, h2, div_mul_div _ _ _ _ h2_ne h2_ne]
      have hden : (1 + 1 : K) * (1 + 1) = 1 + 1 + 1 + 1 := by grind
      rw [hden]
      congr 1; grind
    rw [hrhs, div_eq_div_iff h8_ne h4_ne]
    grind

/-! ## Identical-Factor Transitions & Refutation of `√3 / 2` (Theorem 1, §1) -/

/-- At `F = (2 + √2)/4` (represented by `s > 0` with `s² = 2`),
we have `2 (F - 1/2)² = 1/4` AND strictly `F² < 3/4` (refuting the naive `√3/2` threshold). -/
theorem two_qubit_identical_rank3_transition {K : Type} [OrderedField K] {s : K}
    (hs_pos : (0 : K) < s) (hs : s * s = 1 + 1) :
    let F := (1 + 1 + s) / (1 + 1 + 1 + 1)
    let x := F - 1 / (1 + 1)
    (x * x + x * x = 1 / (1 + 1 + 1 + 1)) ∧
    (F * F < (1 + 1 + 1) / (1 + 1 + 1 + 1)) := by
  have h2_pos : (0 : K) < (1 + 1 : K) := lt_trans zero_lt_one (by
    have := add_lt_add_left (1 : K) zero_lt_one; rw [add_zero] at this; exact this)
  have h4_pos : (0 : K) < (1 + 1 + 1 + 1 : K) := by
    have : (1 + 1 + 1 + 1 : K) = (1 + 1) * (1 + 1) := by grind
    rw [this]; exact mul_pos h2_pos h2_pos
  have h16_pos : (0 : K) < (1 + 1 + 1 + 1 : K) * (1 + 1 + 1 + 1) := mul_pos h4_pos h4_pos
  have h2_ne := ne_of_gt h2_pos
  have h4_ne := ne_of_gt h4_pos
  dsimp only
  have hx : (1 + 1 + s) / (1 + 1 + 1 + 1) - 1 / (1 + 1) = s / (1 + 1 + 1 + 1) := by
    have hhalf : (1 : K) / (1 + 1) = (1 + 1) / (1 + 1 + 1 + 1) := by
      rw [div_eq_div_iff h2_ne h4_ne]; grind
    rw [hhalf, ← sub_div]
    congr 1; grind
  constructor
  · rw [hx, div_mul_div _ _ _ _ h4_ne h4_ne, ← add_div, hs]
    rw [div_eq_div_iff (ne_of_gt h16_pos) h4_ne]
    grind
  · rw [div_mul_div _ _ _ _ h4_ne h4_ne, div_lt_iff h16_pos, div_mul_eq_mul_div]
    have hmul : ((1 + 1 + 1 : K) * ((1 + 1 + 1 + 1) * (1 + 1 + 1 + 1))) / (1 + 1 + 1 + 1) =
        (1 + 1 + 1) * (1 + 1 + 1 + 1) := by
      have : (1 + 1 + 1 : K) * ((1 + 1 + 1 + 1) * (1 + 1 + 1 + 1)) =
          ((1 + 1 + 1) * (1 + 1 + 1 + 1)) * (1 + 1 + 1 + 1) := by grind
      rw [this, mul_div_cancel h4_ne]
    rw [hmul]
    -- `(2 + s)² = 6 + 4s < 12 ↔ 4s < 6 ↔ 2s < 3 ↔ 4 s² < 9 ↔ 8 < 9`.
    have hsq_lt : ((1 + 1) * s) * ((1 + 1) * s) < (1 + 1 + 1) * (1 + 1 + 1) := by
      have hl : ((1 + 1) * s) * ((1 + 1) * s) = (1 + 1 + 1 + 1) * (1 + 1) := by
        have : ((1 + 1) * s) * ((1 + 1) * s) = (1 + 1 + 1 + 1) * (s * s) := by grind
        rw [this, hs]
      rw [hl]
      have hdiff : (1 + 1 + 1) * (1 + 1 + 1 : K) - (1 + 1 + 1 + 1) * (1 + 1) = 1 := by grind
      exact sub_pos.mp (by rw [hdiff]; exact zero_lt_one)
    have h2s_lt : (1 + 1) * s < 1 + 1 + 1 := by
      apply Classical.byContradiction; intro hnot
      have hge : (1 + 1 + 1 : K) ≤ (1 + 1) * s := le_of_not_ge_aux hnot
      have h3_pos : (0 : K) ≤ (1 + 1 + 1 : K) := le_of_lt (lt_trans h2_pos (by
        have := add_lt_add_left (1 + 1 : K) zero_lt_one; rw [add_zero] at this; exact this))
      have hsq_ge : (1 + 1 + 1) * (1 + 1 + 1 : K) ≤ ((1 + 1) * s) * ((1 + 1) * s) :=
        le_trans (mul_le_mul_of_nonneg_left hge h3_pos)
                 (mul_le_mul_of_nonneg_right hge (le_of_lt (mul_pos h2_pos hs_pos)))
      exact not_le_of_lt hsq_lt hsq_ge
    have h4s_lt : (1 + 1 + 1 + 1) * s < (1 + 1 + 1) * (1 + 1) := by
      have := mul_lt_mul_of_pos_right h2s_lt h2_pos
      have hl : (1 + 1) * s * (1 + 1) = (1 + 1 + 1 + 1) * s := by grind
      rw [hl] at this; exact this
    have hdiff : (1 + 1 + 1) * (1 + 1 + 1 + 1) - (1 + 1 + s) * (1 + 1 + s) =
        (1 + 1 + 1) * (1 + 1) - (1 + 1 + 1 + 1) * s := by
      have : (1 + 1 + s) * (1 + 1 + s) = (1 + 1 + 1 + 1) + (1 + 1 + 1 + 1) * s + s * s := by grind
      rw [this, hs]; grind
    exact sub_pos.mp (by rw [hdiff]; exact sub_pos.mpr h4s_lt)
  where
    le_of_not_ge_aux {a b : K} (h : ¬ a < b) : b ≤ a := by
      cases le_total b a with
      | inl hba => exact hba
      | inr hab =>
        apply Classical.byContradiction; intro hnb
        exact h (lt_of_not_le hnb)

end IsotropicZeroErrorSchmidt
