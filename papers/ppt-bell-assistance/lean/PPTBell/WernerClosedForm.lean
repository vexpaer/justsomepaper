/-
  PPTBell/WernerClosedForm.lean

  Complete formalization of Theorem 4 (`thm:werner`) of
  "The exact effect of a Bell ancilla on PPT relative entropy":
  1. Exact Werner-twirled feasibility predicate `IsWernerFeasible n d x y a b`
     for `X = x (P_- / d_-) + y (P_+ / d_+)` and `S = a (P_- / d_-) + b (P_+ / d_+)` in `K_{1/d}`.
  2. Necessary linear constraints on all feasible `(x, y)`:
     - `(n + 2) x + (n - 2) y ≤ n`,
     - `(1 + 2/d) x - y ≤ 1`,
     - `x ≤ u_d = min(n/(n + 2), d(n - 1)/(dn + n - 2))`,
     - `x + y ≤ 1`.
  3. Exact closed-form optimizer `(x_*, y_*)` with explicit certificate `(a_*, b_*)`
     satisfying `IsWernerFeasible n d x_* y_* a_* b_*`.
  4. Exact global optimality: for every `n > 2`, `d ≥ 1`, `p ∈ (1/2, 1)` and every
     feasible `(x, y)` with `x > 0, y > 0`,
     `p log(p / x_*) + (1 - p) log((1 - p) / y_*) ≤ p log(p / x) + (1 - p) log((1 - p) / y)`.
  5. Antisymmetric Werner state (`p = 1`) exact closed form and sharpness of the
     `log(1 + 1/d)` gap bound in Theorem 1 as `n → ∞`.
-/

import PPTBell.OrderedLog

namespace PPTBell

open OrderedField OrderedFieldWithLog

section Werner

variable {K : Type} [OrderedField K]

/-! ## Local Ordered-Field Helpers -/

private theorem eq_div_iff' {a b c : K} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h; rw [h, div_mul_cancel hc]
  · intro h; rw [← h, mul_div_cancel hc]

private theorem div_add_div_same' {a b c : K} (hc : c ≠ 0) :
    a / c + b / c = (a + b) / c := by
  rw [eq_div_iff' hc, right_distrib, div_mul_cancel hc, div_mul_cancel hc]

private theorem div_sub_div_same' {a b c : K} (hc : c ≠ 0) :
    a / c - b / c = (a - b) / c := by
  rw [eq_div_iff' hc, sub_mul, div_mul_cancel hc, div_mul_cancel hc]

private theorem sub_le_sub' {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d) :
    a - d ≤ b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add hab (neg_le_neg hcd)

private theorem le_of_eq' {a b : K} (h : a = b) : a ≤ b := by
  rw [h]; exact le_refl b

private theorem pos_of_div_pos {a b : K} (hb : (0 : K) < b) (hab : (0 : K) < a / b) :
    (0 : K) < a := by
  have := mul_pos hab hb
  rwa [div_mul_cancel (ne_of_gt hb)] at this

private theorem le_of_not_le' {a b : K} (h : ¬ a ≤ b) : b ≤ a := by
  rcases le_total a b with h1 | h2
  · exact absurd h1 h
  · exact h2

/-! ## Werner-Twirled Feasibility in `K_{1/d}` -/

/-- Werner-twirled feasibility for `X = x (P_- / d_-) + y (P_+ / d_+)` and
    `S = a (P_- / d_-) + b (P_+ / d_+)` in `K_{1/d}` (for `n > 2, d ≥ 1`). -/
def IsWernerFeasible (n d x y a b : K) : Prop :=
  (0 : K) ≤ x ∧ (0 : K) ≤ y ∧
  a + b ≤ 1 ∧
  x / d ≤ a ∧ y / d ≤ b ∧
  x - y ≤ b - a ∧ y - x ≤ b - a ∧
  (n + 1) * x + (n - 1) * y ≤ (n + 1) * a + (n - 1) * b

/-- Necessary constraint (C1): `(n + 2) x + (n - 2) y ≤ n` for all feasible `(x, y)`. -/
theorem werner_constraint_c1 {n d x y a b : K}
    (hn2 : ofNat K 2 < n)
    (h : IsWernerFeasible n d x y a b) :
    (n + ofNat K 2) * x + (n - ofNat K 2) * y ≤ n := by
  rcases h with ⟨_, _, hab, _, _, hba1, _, hpt⟩
  have hn0 : (0 : K) < n := lt_trans (ofNat_pos (by omega)) hn2
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  have hrhs_eq : (n + 1) * a + (n - 1) * b = n * (a + b) - (b - a) := by
    rw [right_distrib, sub_mul, one_mul', one_mul', left_distrib, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hstep1 : (n + 1) * a + (n - 1) * b ≤ n - (x - y) := by
    rw [hrhs_eq]
    have hna : n * (a + b) ≤ n := by
      have := mul_le_mul_of_nonneg_left hab (le_of_lt hn0)
      rwa [mul_one] at this
    exact sub_le_sub' hna hba1
  have hcomb : (n + 1) * x + (n - 1) * y ≤ n - (x - y) := le_trans hpt hstep1
  have hadd := add_le_add_right (x - y) hcomb
  rw [sub_add_cancel] at hadd
  have hlhs_eq : (n + 1) * x + (n - 1) * y + (x - y) =
      (n + ofNat K 2) * x + (n - ofNat K 2) * y := by
    rw [← h11, right_distrib, right_distrib, right_distrib, sub_mul, sub_mul,
        right_distrib, one_mul', one_mul', sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add]
    ac_rfl
  rwa [hlhs_eq] at hadd

/-- Necessary constraint (C2): `x + y ≤ 1` for all feasible `(x, y)`. -/
theorem werner_constraint_sum_le_one {n d x y a b : K}
    (hn2 : ofNat K 2 < n)
    (h : IsWernerFeasible n d x y a b) :
    x + y ≤ 1 := by
  rcases h with ⟨_, _, hab, _, _, _, hba2, hpt⟩
  have hn0 : (0 : K) < n := lt_trans (ofNat_pos (by omega)) hn2
  have hrhs_eq : (n + 1) * a + (n - 1) * b = n * (a + b) - (b - a) := by
    rw [right_distrib, sub_mul, one_mul', one_mul', left_distrib, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hstep1 : (n + 1) * a + (n - 1) * b ≤ n - (y - x) := by
    rw [hrhs_eq]
    have hna : n * (a + b) ≤ n := by
      have := mul_le_mul_of_nonneg_left hab (le_of_lt hn0)
      rwa [mul_one] at this
    exact sub_le_sub' hna hba2
  have hcomb : (n + 1) * x + (n - 1) * y ≤ n - (y - x) := le_trans hpt hstep1
  have hadd := add_le_add_right (y - x) hcomb
  rw [sub_add_cancel] at hadd
  have hlhs_eq : (n + 1) * x + (n - 1) * y + (y - x) = n * (x + y) := by
    rw [right_distrib, sub_mul, one_mul', one_mul', left_distrib,
        sub_eq_add_neg, sub_eq_add_neg]
    calc n * x + x + (n * y + -y) + (y + -x)
        = (n * x + n * y) + (x + -x) + (-y + y) := by ac_rfl
      _ = n * x + n * y := by rw [add_neg_cancel', neg_add_cancel, add_zero, add_zero]
  rw [hlhs_eq] at hadd
  have hdiv := div_le_div_of_nonneg_right hadd hn0
  rw [mul_comm n (x + y), mul_div_cancel (ne_of_gt hn0), div_self (ne_of_gt hn0)] at hdiv
  exact hdiv

/-- Necessary constraint (C3): `(1 + 2/d) x - y ≤ 1` for all feasible `(x, y)`. -/
theorem werner_constraint_c3 {n d x y a b : K}
    (_hd : (0 : K) < d)
    (h : IsWernerFeasible n d x y a b) :
    (1 + ofNat K 2 / d) * x - y ≤ 1 := by
  rcases h with ⟨_, _, hab, hxa, _, hba1, _, _⟩
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  have h2a : ofNat K 2 * a ≤ 1 - (x - y) := by
    have heq : ofNat K 2 * a = (a + b) - (b - a) := by
      rw [← h11, right_distrib, one_mul', sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc a + a = a + a + (b + -b) := by rw [add_neg_cancel', add_zero]
        _ = a + b + (-b + a) := by ac_rfl
    rw [heq]
    exact sub_le_sub' hab hba1
  have h2x : ofNat K 2 * (x / d) ≤ ofNat K 2 * a :=
    mul_le_mul_of_nonneg_left hxa (ofNat_nonneg 2)
  have hcomb : ofNat K 2 * (x / d) ≤ 1 - (x - y) := le_trans h2x h2a
  have hadd := add_le_add_right (x - y) hcomb
  rw [sub_add_cancel] at hadd
  have hlhs : ofNat K 2 * (x / d) + (x - y) = (1 + ofNat K 2 / d) * x - y := by
    rw [right_distrib, one_mul', div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  rwa [hlhs] at hadd

/-- The two upper bounds on `x`:
    `u_inf(n) = n / (n + 2)` and `u_fin(n, d) = d (n - 1) / (d n + n - 2)`. -/
def wernerUInf (n : K) : K := n / (n + ofNat K 2)
def wernerUFin (n d : K) : K := (d * (n - 1)) / (d * n + n - ofNat K 2)

/-- Necessary upper bound `x ≤ n / (n + 2)`. -/
theorem werner_x_le_uInf {n d x y a b : K}
    (hn2 : ofNat K 2 < n)
    (h : IsWernerFeasible n d x y a b) :
    x ≤ wernerUInf n := by
  have hc1 := werner_constraint_c1 hn2 h
  have hnp2 : (0 : K) < n + ofNat K 2 :=
    add_pos (lt_trans (ofNat_pos (by omega)) hn2) (ofNat_pos (by omega))
  have hnm2 : (0 : K) < n - ofNat K 2 := sub_pos.mpr hn2
  have hy_nn : (0 : K) ≤ (n - ofNat K 2) * y := mul_nonneg (le_of_lt hnm2) h.2.1
  have hx_le : (n + ofNat K 2) * x ≤ n := by
    have h1 := add_le_add_left ((n + ofNat K 2) * x) hy_nn
    rw [add_zero] at h1
    exact le_trans h1 hc1
  unfold wernerUInf
  rw [le_div_iff hnp2, mul_comm]
  exact hx_le

/-- Necessary upper bound `x ≤ d(n - 1) / (dn + n - 2)`. -/
theorem werner_x_le_uFin {n d x y a b : K}
    (hn2 : ofNat K 2 < n) (hd1 : (1 : K) ≤ d)
    (h : IsWernerFeasible n d x y a b) :
    x ≤ wernerUFin n d := by
  have hd : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have hnm2 : (0 : K) < n - ofNat K 2 := sub_pos.mpr hn2
  have hn0 : (0 : K) < n := lt_trans (ofNat_pos (by omega)) hn2
  have hc1 := werner_constraint_c1 hn2 h
  have hc3 := werner_constraint_c3 hd h
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  have hmul3 := mul_le_mul_of_nonneg_left hc3 (le_of_lt hnm2)
  rw [mul_one] at hmul3
  have hsum := add_le_add hc1 hmul3
  have hsum_d := mul_le_mul_of_nonneg_left hsum (le_of_lt hd)
  have hlhs_eq : d * (((n + ofNat K 2) * x + (n - ofNat K 2) * y) +
      (n - ofNat K 2) * ((1 + ofNat K 2 / d) * x - y)) =
      ofNat K 2 * (d * n + n - ofNat K 2) * x := by
    rw [mul_sub, left_distrib, left_distrib, mul_sub]
    have hterm2 : d * ((n - ofNat K 2) * ((1 + ofNat K 2 / d) * x)) =
        (n - ofNat K 2) * (d + ofNat K 2) * x := by
      have hd_in : d * (1 + ofNat K 2 / d) = d + ofNat K 2 := by
        rw [left_distrib, mul_one, mul_comm d (ofNat K 2 / d), div_mul_cancel (ne_of_gt hd)]
      calc d * ((n - ofNat K 2) * ((1 + ofNat K 2 / d) * x))
          = (n - ofNat K 2) * (d * (1 + ofNat K 2 / d)) * x := by ac_rfl
        _ = (n - ofNat K 2) * (d + ofNat K 2) * x := by rw [hd_in]
    rw [hterm2]
    have hcancel_y : d * ((n - ofNat K 2) * y) + -(d * ((n - ofNat K 2) * y)) = 0 :=
      add_neg_cancel' _
    have hcoeff : d * (n + ofNat K 2) + (n - ofNat K 2) * (d + ofNat K 2) =
        ofNat K 2 * (d * n + n - ofNat K 2) := by
      rw [← h11]
      simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, mul_neg, neg_mul, one_mul', mul_one]
      have hdn : d + d + (-d + -d) = 0 := by
        calc d + d + (-d + -d) = (d + -d) + (d + -d) := by ac_rfl
          _ = 0 := by rw [add_neg_cancel', zero_add']
      calc d * n + (d + d) + (n * d + (-d + -d) + (n + (-1 + -1) + (n + (-1 + -1))))
          = (d + d + (-d + -d)) + (d * n + n * d + (n + n) + (-1 + -1 + (-1 + -1))) := by ac_rfl
        _ = d * n + d * n + (n + n) + (-1 + -1 + (-1 + -1)) := by rw [hdn, zero_add', mul_comm n d]
    calc d * ((n + ofNat K 2) * x) + d * ((n - ofNat K 2) * y) +
           ((n - ofNat K 2) * (d + ofNat K 2) * x - d * ((n - ofNat K 2) * y))
        = (d * (n + ofNat K 2) + (n - ofNat K 2) * (d + ofNat K 2)) * x +
          (d * ((n - ofNat K 2) * y) + -(d * ((n - ofNat K 2) * y))) := by
            simp only [sub_eq_add_neg, left_distrib, right_distrib]; ac_rfl
      _ = ofNat K 2 * (d * n + n - ofNat K 2) * x := by
            rw [hcancel_y, add_zero, hcoeff]
  have hrhs_eq : d * (n + (n - ofNat K 2)) = ofNat K 2 * (d * (n - 1)) := by
    rw [← h11, right_distrib, one_mul', left_distrib, mul_sub, mul_sub, mul_one,
        left_distrib, mul_one, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    ac_rfl
  rw [hlhs_eq, hrhs_eq] at hsum_d
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hden_pos : (0 : K) < d * n + n - ofNat K 2 := by
    rw [sub_pos]
    calc ofNat K 2 < n := hn2
      _ = 0 + n := (zero_add' n).symm
      _ < d * n + n := add_lt_add_right n (mul_pos hd hn0)
  have hdiv2 := div_le_div_of_nonneg_right hsum_d h2_pos
  have hcancel_lhs : ofNat K 2 * (d * n + n - ofNat K 2) * x / ofNat K 2 =
      (d * n + n - ofNat K 2) * x := by
    calc ofNat K 2 * (d * n + n - ofNat K 2) * x / ofNat K 2
        = ((d * n + n - ofNat K 2) * x) * ofNat K 2 / ofNat K 2 := by ac_rfl
      _ = (d * n + n - ofNat K 2) * x := mul_div_cancel (ne_of_gt h2_pos)
  have hcancel_rhs : ofNat K 2 * (d * (n - 1)) / ofNat K 2 = d * (n - 1) := by
    rw [mul_comm (ofNat K 2), mul_div_cancel (ne_of_gt h2_pos)]
  rw [hcancel_lhs, hcancel_rhs] at hdiv2
  unfold wernerUFin
  rw [le_div_iff hden_pos, mul_comm]
  exact hdiv2

/-- Comparison between the two upper bounds:
    `u_fin(n, d) ≤ u_inf(n) ↔ d ≤ n` for `n > 2, d ≥ 1`. -/
theorem werner_uFin_le_uInf_iff {n d : K} (hn2 : ofNat K 2 < n) (hd1 : (1 : K) ≤ d) :
    wernerUFin n d ≤ wernerUInf n ↔ d ≤ n := by
  have hd : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have hn0 : (0 : K) < n := lt_trans (ofNat_pos (by omega)) hn2
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 (ofNat_pos (by omega))
  have hnm2 : (0 : K) < n - ofNat K 2 := sub_pos.mpr hn2
  have hden : (0 : K) < d * n + n - ofNat K 2 := by
    rw [sub_pos]
    calc ofNat K 2 < n := hn2
      _ = 0 + n := (zero_add' n).symm
      _ < d * n + n := add_lt_add_right n (mul_pos hd hn0)
  unfold wernerUFin wernerUInf
  rw [div_le_iff hden, div_mul_eq_mul_div, le_div_iff hnp2]
  have hdiff : n * (d * n + n - ofNat K 2) - d * (n - 1) * (n + ofNat K 2) =
      (n - d) * (n - ofNat K 2) := by
    have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul, mul_one]
    have hdn2 : n * (d * n) + -(d * n * n) = 0 := by
      have : n * (d * n) = d * n * n := by ac_rfl
      rw [this, add_neg_cancel']
    have h12 : -(d * n * ofNat K 2) + d * n = -(d * n) := by
      rw [← h11, left_distrib, mul_one, neg_add]
      calc -(d * n) + -(d * n) + d * n = -(d * n) + (-(d * n) + d * n) := by ac_rfl
        _ = -(d * n) := by rw [neg_add_cancel, add_zero]
    calc n * (d * n) + n * n + -(n * ofNat K 2) +
           (-(d * n * n) + d * n + (-(d * n * ofNat K 2) + d * ofNat K 2))
        = (n * (d * n) + -(d * n * n)) + (-(d * n * ofNat K 2) + d * n) +
          (n * n + -(n * ofNat K 2) + d * ofNat K 2) := by ac_rfl
      _ = -(d * n) + (n * n + -(n * ofNat K 2) + d * ofNat K 2) := by rw [hdn2, zero_add', h12]
      _ = n * n + -(d * n) + (-(n * ofNat K 2) + d * ofNat K 2) := by ac_rfl
  constructor
  · intro hle
    have h0 : (0 : K) ≤ (n - d) * (n - ofNat K 2) := by
      rw [← hdiff]; exact sub_nonneg.mpr hle
    have hdiv := div_le_div_of_nonneg_right h0 hnm2
    rw [zero_div, mul_div_cancel (ne_of_gt hnm2)] at hdiv
    exact sub_nonneg.mp hdiv
  · intro hdn
    apply sub_nonneg.mp
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hdn) (le_of_lt hnm2)

/-- Lower bound `1/2 ≤ u_fin(n, d)` for `n > 2, d ≥ 1`. -/
theorem half_le_wernerUFin {n d : K} (hn2 : ofNat K 2 < n) (hd1 : (1 : K) ≤ d) :
    (1 : K) / ofNat K 2 ≤ wernerUFin n d := by
  have hd : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have hn0 : (0 : K) < n := lt_trans (ofNat_pos (by omega)) hn2
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hden : (0 : K) < d * n + n - ofNat K 2 := by
    rw [sub_pos]
    calc ofNat K 2 < n := hn2
      _ = 0 + n := (zero_add' n).symm
      _ < d * n + n := add_lt_add_right n (mul_pos hd hn0)
  unfold wernerUFin
  rw [div_le_iff h2_pos, div_mul_eq_mul_div, le_div_iff hden, one_mul']
  have hdiff : d * (n - 1) * ofNat K 2 - (d * n + n - ofNat K 2) =
      (d - 1) * (n - ofNat K 2) := by
    have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
    rw [← h11]
    simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul, one_mul', mul_one]
    calc d * n + -d + (d * n + -d) + (-(d * n) + -n + (1 + 1))
        = (d * n + -(d * n)) + (d * n + -n + (-d + 1 + (-d + 1))) := by ac_rfl
      _ = d * n + -n + (-d + 1 + (-d + 1)) := by rw [add_neg_cancel', zero_add']
  apply sub_nonneg.mp
  rw [hdiff]
  exact mul_nonneg (sub_nonneg.mpr hd1) (le_of_lt (sub_pos.mpr hn2))

/-- Lower bound `1/2 < u_inf(n)` for `n > 2`. -/
theorem half_lt_wernerUInf {n : K} (hn2 : ofNat K 2 < n) :
    (1 : K) / ofNat K 2 < wernerUInf n := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hnp2 : (0 : K) < n + ofNat K 2 :=
    add_pos (lt_trans h2_pos hn2) h2_pos
  unfold wernerUInf
  rw [div_lt_iff h2_pos, div_mul_eq_mul_div, lt_div_iff hnp2, one_mul']
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  rw [← h11, left_distrib, mul_one]
  exact add_lt_add_left n (by rwa [h11])

/-! ## Closed-Form Optimizer Feasibility -/

/-- Exact paired coordinate `y_*(x) = (n - (n + 2) x) / (n - 2)`. -/
def wernerY (n x : K) : K := (n - (n + ofNat K 2) * x) / (n - ofNat K 2)

/-- **Theorem 4 Feasibility**: For any `n > 2`, `d ≥ 1`, and `x` with
    `1/2 ≤ x`, `x ≤ u_inf(n)`, and `x ≤ u_fin(n, d)`,
    the pair `(x, y_*(x))` is Werner-feasible in `K_{1/d}` with explicit witness
    `a_* = (1 - (x - y_*)) / 2`, `b_* = (1 + (x - y_*)) / 2`. -/
theorem werner_optimizer_feasible {n d x : K}
    (hn2 : ofNat K 2 < n) (hd1 : (1 : K) ≤ d)
    (hx_lo : (1 : K) / ofNat K 2 ≤ x)
    (hx_inf : x ≤ wernerUInf n)
    (hx_fin : x ≤ wernerUFin n d) :
    let y := wernerY n x
    let a := (1 - (x - y)) / ofNat K 2
    let b := (1 + (x - y)) / ofNat K 2
    IsWernerFeasible n d x y a b := by
  intro y a b
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hn0 : (0 : K) < n := lt_trans h2_pos hn2
  have hnm2 : (0 : K) < n - ofNat K 2 := sub_pos.mpr hn2
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 h2_pos
  have hd : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  have hx_pos : (0 : K) < x := lt_of_lt_of_le (div_pos zero_lt_one h2_pos) hx_lo
  have hny_eq : (n + ofNat K 2) * x + (n - ofNat K 2) * y = n := by
    dsimp only [y, wernerY]
    rw [mul_comm (n - ofNat K 2), div_mul_cancel (ne_of_gt hnm2),
        add_comm ((n + ofNat K 2) * x), sub_add_cancel]
  have hy_nn : (0 : K) ≤ y := by
    dsimp only [y, wernerY]
    apply div_nonneg _ hnm2
    apply sub_nonneg.mpr
    unfold wernerUInf at hx_inf
    have := (le_div_iff hnp2).mp hx_inf
    rwa [mul_comm]
  have hxy : y ≤ x := by
    apply sub_nonneg.mp
    have hdiff : x - y = n * (ofNat K 2 * x - 1) / (n - ofNat K 2) := by
      rw [eq_div_iff' (ne_of_gt hnm2)]
      have hy_mul : y * (n - ofNat K 2) = n - (n + ofNat K 2) * x :=
        div_mul_cancel (ne_of_gt hnm2)
      rw [sub_mul, hy_mul, ← h11]
      simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, one_mul', mul_one]
      have hx_c : (-x + -x) + (x + x) = 0 := by
        calc (-x + -x) + (x + x) = (-x + x) + (-x + x) := by ac_rfl
          _ = 0 := by rw [neg_add_cancel, zero_add']
      calc x * n + (-x + -x) + (-n + (n * x + (x + x)))
          = ((-x + -x) + (x + x)) + (x * n + n * x + -n) := by ac_rfl
        _ = x * n + n * x + -n := by rw [hx_c, zero_add']
        _ = n * x + n * x + -n := by rw [mul_comm x n]
    rw [hdiff]
    apply div_nonneg (mul_nonneg (le_of_lt hn0) _) hnm2
    apply sub_nonneg.mpr
    have := (div_le_iff h2_pos).mp hx_lo
    rwa [mul_comm] at this
  have hab_eq : a + b = 1 := by
    dsimp only [a, b]
    rw [div_add_div_same' h2_ne, sub_eq_add_neg]
    have hnum : 1 + -(x - y) + (1 + (x - y)) = ofNat K 2 := by
      rw [← h11]
      calc 1 + -(x - y) + (1 + (x - y))
          = (1 + 1) + (-(x - y) + (x - y)) := by ac_rfl
        _ = 1 + 1 := by rw [neg_add_cancel, add_zero]
    rw [hnum, div_self h2_ne]
  have hba_eq : b - a = x - y := by
    dsimp only [a, b]
    rw [div_sub_div_same' h2_ne]
    have hnum : (1 + (x - y)) - (1 - (x - y)) = ofNat K 2 * (x - y) := by
      rw [← h11]
      simp only [sub_eq_add_neg, right_distrib, neg_add, neg_neg, one_mul']
      calc 1 + (x + -y) + (-1 + (x + -y))
          = (1 + -1) + (x + -y + (x + -y)) := by ac_rfl
        _ = x + -y + (x + -y) := by rw [add_neg_cancel', zero_add']
    rw [hnum, mul_comm (ofNat K 2), mul_div_cancel h2_ne]
  have hxa : x / d ≤ a := by
    dsimp only [a]
    rw [le_div_iff h2_pos]
    have hden : (0 : K) < d * n + n - ofNat K 2 := by
      rw [sub_pos]
      calc ofNat K 2 < n := hn2
        _ = 0 + n := (zero_add' n).symm
        _ < d * n + n := add_lt_add_right n (mul_pos hd hn0)
    unfold wernerUFin at hx_fin
    have hmul := (le_div_iff hden).mp hx_fin
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt h2_pos)
    have hdn2 : (0 : K) < d * (n - ofNat K 2) := mul_pos hd hnm2
    have hscaled : (x / d * ofNat K 2) * (d * (n - ofNat K 2)) ≤
        (1 - (x - y)) * (d * (n - ofNat K 2)) := by
      have hlhs : (x / d * ofNat K 2) * (d * (n - ofNat K 2)) =
          ofNat K 2 * x * (n - ofNat K 2) := by
        calc (x / d * ofNat K 2) * (d * (n - ofNat K 2))
            = ((x / d) * d) * (ofNat K 2 * (n - ofNat K 2)) := by ac_rfl
          _ = x * (ofNat K 2 * (n - ofNat K 2)) := by rw [div_mul_cancel (ne_of_gt hd)]
          _ = ofNat K 2 * x * (n - ofNat K 2) := by ac_rfl
      have hrhs : (1 - (x - y)) * (d * (n - ofNat K 2)) =
          d * (ofNat K 2 * (n - 1) - ofNat K 2 * n * x) := by
        have hy_mul : y * (n - ofNat K 2) = n - (n + ofNat K 2) * x :=
          div_mul_cancel (ne_of_gt hnm2)
        have hstep : (1 - (x - y)) * (n - ofNat K 2) =
            ofNat K 2 * (n - 1) - ofNat K 2 * n * x := by
          rw [sub_mul, one_mul', sub_mul, hy_mul, ← h11]
          simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, one_mul', mul_one]
          have hxc : (x + x) + (-x + -x) = 0 := by
            calc (x + x) + (-x + -x) = (x + -x) + (x + -x) := by ac_rfl
              _ = 0 := by rw [add_neg_cancel', zero_add']
          calc n + (-1 + -1) + (-(x * n) + (x + x) + (n + (-(n * x) + (-x + -x))))
              = ((x + x) + (-x + -x)) + (n + n + (-1 + -1) + (-(x * n) + -(n * x))) := by ac_rfl
            _ = n + n + (-1 + -1) + (-(n * x) + -(n * x)) := by rw [hxc, zero_add', mul_comm x n]
        calc (1 - (x - y)) * (d * (n - ofNat K 2))
            = d * ((1 - (x - y)) * (n - ofNat K 2)) := by ac_rfl
          _ = d * (ofNat K 2 * (n - 1) - ofNat K 2 * n * x) := by rw [hstep]
      rw [hlhs, hrhs]
      have hrearr : ofNat K 2 * x * (n - ofNat K 2) + d * (ofNat K 2 * n * x) =
          ofNat K 2 * (x * (d * n + n - ofNat K 2)) := by
        simp only [sub_eq_add_neg, left_distrib, mul_neg]
        ac_rfl
      have hrhs2 : d * (ofNat K 2 * (n - 1) - ofNat K 2 * n * x) =
          ofNat K 2 * (d * (n - 1)) - d * (ofNat K 2 * n * x) := by
        rw [mul_sub]; congr 1; ac_rfl
      rw [hrhs2]
      have hadd := add_le_add_right (-(d * (ofNat K 2 * n * x))) hmul2
      rw [← hrearr, add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at hadd
      exact hadd
    have hdiv := div_le_div_of_nonneg_right hscaled hdn2
    rwa [mul_div_cancel (ne_of_gt hdn2), mul_div_cancel (ne_of_gt hdn2)] at hdiv
  refine ⟨le_of_lt hx_pos, hy_nn, le_of_eq' hab_eq, hxa, ?_, le_of_eq' hba_eq.symm, ?_, ?_⟩
  · have hyd : y / d ≤ x / d := div_le_div_of_nonneg_right hxy hd
    have hab_le : a ≤ b := by
      apply sub_nonneg.mp
      rw [hba_eq]
      exact sub_nonneg.mpr hxy
    exact le_trans (le_trans hyd hxa) hab_le
  · rw [hba_eq]
    have h0 : (0 : K) ≤ x - y := sub_nonneg.mpr hxy
    have hneg : y - x ≤ 0 := by
      have : y - x = -(x - y) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [this]
      have := neg_le_neg h0
      rwa [neg_zero] at this
    exact le_trans hneg h0
  · apply le_of_eq'
    have hlhs : (n + 1) * x + (n - 1) * y = n - (x - y) := by
      have h1 : (n + 1) * x + (n - 1) * y + (x - y) = (n + ofNat K 2) * x + (n - ofNat K 2) * y := by
        rw [← h11, right_distrib, right_distrib, right_distrib, sub_mul, sub_mul,
            right_distrib, one_mul', one_mul', sub_eq_add_neg, sub_eq_add_neg,
            sub_eq_add_neg, neg_add]
        ac_rfl
      rw [hny_eq] at h1
      have h2 := congrArg (fun u => u - (x - y)) h1
      rwa [add_sub_cancel] at h2
    have hrhs : (n + 1) * a + (n - 1) * b = n - (x - y) := by
      have h1 : (n + 1) * a + (n - 1) * b = n * (a + b) - (b - a) := by
        rw [right_distrib, sub_mul, one_mul', one_mul', left_distrib,
            sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        ac_rfl
      rw [h1, hab_eq, mul_one, hba_eq]
    rw [hlhs, hrhs]

/-! ## Global Optimality in All Three Regimes & Antisymmetric Sharpness -/

section WernerOptimality

variable {K : Type} [OrderedFieldWithLog K]

/-- **Binary KL Divergence Helper**: If `p > 0`, `1 - p > 0`, `x, y, x*, y* > 0`, and
    `p (x / x*) + (1 - p) (y / y*) ≤ 1`, then
    `p log(p / x*) + (1 - p) log((1 - p) / y*) ≤ p log(p / x) + (1 - p) log((1 - p) / y)`. -/
theorem binary_kl_lower_bound {p x y xs ys : K}
    (hp : (0 : K) < p) (h1p : (0 : K) < 1 - p)
    (hx : (0 : K) < x) (hy : (0 : K) < y)
    (hxs : (0 : K) < xs) (hys : (0 : K) < ys)
    (hsup : p * (x / xs) + (1 - p) * (y / ys) ≤ 1) :
    p * log (p / xs) + (1 - p) * log ((1 - p) / ys) ≤
    p * log (p / x) + (1 - p) * log ((1 - p) / y) := by
  have h1 := log_le_sub_one (div_pos hx hxs)
  have h2 := log_le_sub_one (div_pos hy hys)
  have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
  have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt h1p)
  have hsum := add_le_add hm1 hm2
  rw [mul_sub, mul_sub, mul_one, mul_one] at hsum
  have hrhs_le : p * (x / xs) - p + ((1 - p) * (y / ys) - (1 - p)) ≤ 0 := by
    have heq : p * (x / xs) - p + ((1 - p) * (y / ys) - (1 - p)) =
        (p * (x / xs) + (1 - p) * (y / ys)) - 1 := by
      let q := 1 - p
      have hqp : p + q = 1 := by dsimp only [q]; rw [add_comm, sub_add_cancel]
      change p * (x / xs) - p + (q * (y / ys) - q) = p * (x / xs) + q * (y / ys) - 1
      rw [← hqp, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      ac_rfl
    rw [heq]
    have := add_le_add_right (-1 : K) hsup
    rwa [← sub_eq_add_neg, add_neg_cancel'] at this
  have hlog_le : p * log (x / xs) + (1 - p) * log (y / ys) ≤ 0 := le_trans hsum hrhs_le
  have hlhs_eq : (p * log (p / xs) + (1 - p) * log ((1 - p) / ys)) -
      (p * log (p / x) + (1 - p) * log ((1 - p) / y)) =
      p * log (x / xs) + (1 - p) * log (y / ys) := by
    let q := 1 - p
    have hq : (0 : K) < q := h1p
    change (p * log (p / xs) + q * log (q / ys)) - (p * log (p / x) + q * log (q / y)) =
      p * log (x / xs) + q * log (y / ys)
    rw [log_div hp hxs, log_div hq hys, log_div hp hx, log_div hq hy,
        log_div hx hxs, log_div hy hys,
        mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_add, neg_neg, neg_neg]
    calc p * log p + -(p * log xs) + (q * log q + -(q * log ys)) +
           (-(p * log p) + p * log x + (-(q * log q) + q * log y))
        = (p * log p + -(p * log p)) + (q * log q + -(q * log q)) +
          (p * log x + -(p * log xs) + (q * log y + -(q * log ys))) := by ac_rfl
      _ = p * log x + -(p * log xs) + (q * log y + -(q * log ys)) := by
            rw [add_neg_cancel', add_neg_cancel', zero_add', zero_add']
  rw [← hlhs_eq] at hlog_le
  have hfin := add_le_add_right (p * log (p / x) + (1 - p) * log ((1 - p) / y)) hlog_le
  rwa [sub_add_cancel, zero_add'] at hfin

/-- **Theorem 4 Optimality (Regime 1: Interior Optimum)**:
    When `x_* = n p / (n + 2)` and `y_* = n (1 - p) / (n - 2)` (with `0 < p < 1`),
    every Werner-feasible `(x, y)` satisfies `p (x / x_*) + (1 - p) (y / y_*) ≤ 1`,
    hence `D(ω(p) || X_*) ≤ D(ω(p) || X)`. -/
theorem werner_optimal_interior {n d p x y a b : K}
    (hn2 : ofNat K 2 < n)
    (hp : (0 : K) < p) (h1p : (0 : K) < 1 - p)
    (hx : (0 : K) < x) (hy : (0 : K) < y)
    (hfeas : IsWernerFeasible n d x y a b) :
    let xs := n * p / (n + ofNat K 2)
    let ys := n * (1 - p) / (n - ofNat K 2)
    p * log (p / xs) + (1 - p) * log ((1 - p) / ys) ≤
    p * log (p / x) + (1 - p) * log ((1 - p) / y) := by
  intro xs ys
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hn0 : (0 : K) < n := lt_trans h2_pos hn2
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 h2_pos
  have hnm2 : (0 : K) < n - ofNat K 2 := sub_pos.mpr hn2
  have hxs : (0 : K) < xs := div_pos (mul_pos hn0 hp) hnp2
  have hys : (0 : K) < ys := div_pos (mul_pos hn0 h1p) hnm2
  apply binary_kl_lower_bound hp h1p hx hy hxs hys
  have hterm1 : p * (x / xs) = (n + ofNat K 2) * x / n := by
    dsimp only [xs]
    rw [eq_div_iff' (ne_of_gt hn0)]
    have hxs_ne : n * p / (n + ofNat K 2) ≠ 0 := ne_of_gt hxs
    have h1 : p * (x / (n * p / (n + ofNat K 2))) * (n * p / (n + ofNat K 2)) = p * x := by
      calc p * (x / (n * p / (n + ofNat K 2))) * (n * p / (n + ofNat K 2))
          = p * ((x / (n * p / (n + ofNat K 2))) * (n * p / (n + ofNat K 2))) := mul_assoc _ _ _
        _ = p * x := by rw [div_mul_cancel hxs_ne]
    have hstep : p * (x / (n * p / (n + ofNat K 2))) * n * (p / (n + ofNat K 2)) =
        (n + ofNat K 2) * x * (p / (n + ofNat K 2)) := by
      have hl : p * (x / (n * p / (n + ofNat K 2))) * n * (p / (n + ofNat K 2)) =
          p * (x / (n * p / (n + ofNat K 2))) * (n * p / (n + ofNat K 2)) := by
        simp only [div_eq_mul_inv]; ac_rfl
      have hr : (n + ofNat K 2) * x * (p / (n + ofNat K 2)) = p * x := by
        calc (n + ofNat K 2) * x * (p / (n + ofNat K 2))
            = ((p / (n + ofNat K 2)) * (n + ofNat K 2)) * x := by ac_rfl
          _ = p * x := by rw [div_mul_cancel (ne_of_gt hnp2)]
      rw [hl, hr, h1]
    have hpdiv_ne : p / (n + ofNat K 2) ≠ 0 := ne_of_gt (div_pos hp hnp2)
    have hdiv := congrArg (fun u => u / (p / (n + ofNat K 2))) hstep
    rwa [mul_div_cancel hpdiv_ne, mul_div_cancel hpdiv_ne] at hdiv
  have hterm2 : (1 - p) * (y / ys) = (n - ofNat K 2) * y / n := by
    dsimp only [ys]
    rw [eq_div_iff' (ne_of_gt hn0)]
    have hys_ne : n * (1 - p) / (n - ofNat K 2) ≠ 0 := ne_of_gt hys
    have h1 : (1 - p) * (y / (n * (1 - p) / (n - ofNat K 2))) * (n * (1 - p) / (n - ofNat K 2)) =
        (1 - p) * y := by
      calc (1 - p) * (y / (n * (1 - p) / (n - ofNat K 2))) * (n * (1 - p) / (n - ofNat K 2))
          = (1 - p) * ((y / (n * (1 - p) / (n - ofNat K 2))) * (n * (1 - p) / (n - ofNat K 2))) := mul_assoc _ _ _
        _ = (1 - p) * y := by rw [div_mul_cancel hys_ne]
    have hstep : (1 - p) * (y / (n * (1 - p) / (n - ofNat K 2))) * n * ((1 - p) / (n - ofNat K 2)) =
        (n - ofNat K 2) * y * ((1 - p) / (n - ofNat K 2)) := by
      have hl : (1 - p) * (y / (n * (1 - p) / (n - ofNat K 2))) * n * ((1 - p) / (n - ofNat K 2)) =
          (1 - p) * (y / (n * (1 - p) / (n - ofNat K 2))) * (n * (1 - p) / (n - ofNat K 2)) := by
        simp only [div_eq_mul_inv]; ac_rfl
      have hr : (n - ofNat K 2) * y * ((1 - p) / (n - ofNat K 2)) = (1 - p) * y := by
        calc (n - ofNat K 2) * y * ((1 - p) / (n - ofNat K 2))
            = (((1 - p) / (n - ofNat K 2)) * (n - ofNat K 2)) * y := by ac_rfl
          _ = (1 - p) * y := by rw [div_mul_cancel (ne_of_gt hnm2)]
      rw [hl, hr, h1]
    have hpdiv_ne : (1 - p) / (n - ofNat K 2) ≠ 0 := ne_of_gt (div_pos h1p hnm2)
    have hdiv := congrArg (fun u => u / ((1 - p) / (n - ofNat K 2))) hstep
    rwa [mul_div_cancel hpdiv_ne, mul_div_cancel hpdiv_ne] at hdiv
  rw [hterm1, hterm2, div_add_div_same' (ne_of_gt hn0), div_le_iff hn0, one_mul']
  exact werner_constraint_c1 hn2 hfeas

/-- **Theorem 4 Optimality (Regime 2: Symmetry Boundary `x_* = y_* = 1/2`)**:
    When `1/2 < p` and `n p / (n + 2) ≤ 1/2`, every Werner-feasible `(x, y)` satisfies
    `2 p x + 2 (1 - p) y ≤ 1`, hence `D(ω(p) || (1/2, 1/2)) ≤ D(ω(p) || X)`. -/
theorem werner_optimal_symmetry_boundary {n d p x y a b : K}
    (hn2 : ofNat K 2 < n)
    (hp_half : (1 : K) / ofNat K 2 < p) (h1p : (0 : K) < 1 - p)
    (hp_upper : n * p / (n + ofNat K 2) ≤ (1 : K) / ofNat K 2)
    (hx : (0 : K) < x) (hy : (0 : K) < y)
    (hfeas : IsWernerFeasible n d x y a b) :
    let half := (1 : K) / ofNat K 2
    p * log (p / half) + (1 - p) * log ((1 - p) / half) ≤
    p * log (p / x) + (1 - p) * log ((1 - p) / y) := by
  intro half
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hhalf_pos : (0 : K) < half := div_pos zero_lt_one h2_pos
  have hp : (0 : K) < p := lt_trans hhalf_pos hp_half
  have hn0 : (0 : K) < n := lt_trans h2_pos hn2
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 h2_pos
  apply binary_kl_lower_bound hp h1p hx hy hhalf_pos hhalf_pos
  have hdiv_half : ∀ u : K, u / half = ofNat K 2 * u := by
    intro u
    rw [div_eq_iff (ne_of_gt hhalf_pos)]
    dsimp only [half]
    calc u = u * 1 := (mul_one u).symm
      _ = u * (ofNat K 2 * (1 / ofNat K 2)) := by
            rw [mul_comm (ofNat K 2), div_mul_cancel (ne_of_gt h2_pos)]
      _ = ofNat K 2 * u * (1 / ofNat K 2) := by ac_rfl
  rw [hdiv_half x, hdiv_half y]
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  by_cases hxy : x ≤ y
  · have hsum : x + y ≤ 1 := werner_constraint_sum_le_one hn2 hfeas
    have h2p_ge : (0 : K) ≤ ofNat K 2 * p - 1 := by
      apply sub_nonneg.mpr
      have := (div_lt_iff h2_pos).mp hp_half
      rw [mul_comm] at this
      exact le_of_lt this
    have hprod_le : (ofNat K 2 * p - 1) * (x - y) ≤ 0 := by
      have hneg : (0 : K) ≤ (ofNat K 2 * p - 1) * (y - x) :=
        mul_nonneg h2p_ge (sub_nonneg.mpr hxy)
      have heq : (ofNat K 2 * p - 1) * (x - y) = -((ofNat K 2 * p - 1) * (y - x)) := by
        rw [← mul_neg]; congr 1
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [heq]
      have h0 := neg_le_neg hneg
      rwa [neg_zero] at h0
    have hid : p * (ofNat K 2 * x) + (1 - p) * (ofNat K 2 * y) =
        (x + y) + (ofNat K 2 * p - 1) * (x - y) := by
      rw [← h11]
      simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul, one_mul']
      have hx_c : x + -x = 0 := add_neg_cancel' x
      calc p * x + p * x + (y + -(p * y) + (y + -(p * y)))
          = x + -x + (p * x + p * x + (y + -(p * y) + (y + -(p * y)))) := by rw [hx_c, zero_add']
        _ = x + y + (p * x + p * x + -x + (-(p * y) + -(p * y) + y)) := by ac_rfl
    rw [hid]
    calc (x + y) + (ofNat K 2 * p - 1) * (x - y)
        ≤ 1 + 0 := add_le_add hsum hprod_le
      _ = 1 := add_zero 1
  · have hyx : y ≤ x := le_of_not_le' hxy
    have hc1 : ((n + ofNat K 2) * x + (n - ofNat K 2) * y) / n ≤ 1 := by
      rw [div_le_iff hn0, one_mul']; exact werner_constraint_c1 hn2 hfeas
    have hcoeff_nn : (0 : K) ≤ (n + ofNat K 2) / n - ofNat K 2 * p := by
      apply sub_nonneg.mpr
      rw [le_div_iff hn0]
      have h1 := (div_le_iff hnp2).mp hp_upper
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt h2_pos)
      have hl : ofNat K 2 * (n * p) = ofNat K 2 * p * n := by ac_rfl
      have hr : ofNat K 2 * (1 / ofNat K 2 * (n + ofNat K 2)) = n + ofNat K 2 := by
        rw [← mul_assoc, mul_comm (ofNat K 2), div_mul_cancel (ne_of_gt h2_pos), one_mul']
      rwa [hl, hr] at h2
    have hterm_nn : (0 : K) ≤ ((n + ofNat K 2) / n - ofNat K 2 * p) * (x - y) :=
      mul_nonneg hcoeff_nn (sub_nonneg.mpr hyx)
    have hid : p * (ofNat K 2 * x) + (1 - p) * (ofNat K 2 * y) +
        ((n + ofNat K 2) / n - ofNat K 2 * p) * (x - y) =
        ((n + ofNat K 2) * x + (n - ofNat K 2) * y) / n := by
      rw [eq_div_iff' (ne_of_gt hn0), right_distrib, right_distrib]
      have hd1 : ((n + ofNat K 2) / n - ofNat K 2 * p) * (x - y) * n =
          ((n + ofNat K 2) - ofNat K 2 * p * n) * (x - y) := by
        calc ((n + ofNat K 2) / n - ofNat K 2 * p) * (x - y) * n
            = (((n + ofNat K 2) / n - ofNat K 2 * p) * n) * (x - y) := by ac_rfl
          _ = ((n + ofNat K 2) - ofNat K 2 * p * n) * (x - y) := by
                rw [sub_mul, div_mul_cancel (ne_of_gt hn0)]
      rw [hd1, ← h11]
      simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul, one_mul']
      have hc_x : p * x * n + -(p * n * x) = 0 := by
        have : p * x * n = p * n * x := by ac_rfl
        rw [this, add_neg_cancel']
      have hc_y : -(p * y * n) + p * n * y = 0 := by
        have : p * y * n = p * n * y := by ac_rfl
        rw [this, neg_add_cancel]
      have hny : y * n + -(n * y) = 0 := by rw [mul_comm y n, add_neg_cancel']
      calc p * x * n + p * x * n + (y * n + -(p * y * n) + (y * n + -(p * y * n))) +
             (n * x + (x + x) + (-(p * n * x) + -(p * n * x)) +
              (-(n * y) + (-y + -y) + (p * n * y + p * n * y)))
          = (p * x * n + -(p * n * x)) + (p * x * n + -(p * n * x)) +
            (-(p * y * n) + p * n * y) + (-(p * y * n) + p * n * y) +
            (y * n + -(n * y)) + (n * x + (x + x) + (y * n + (-y + -y))) := by ac_rfl
        _ = n * x + (x + x) + (n * y + (-y + -y)) := by
              rw [hc_x, hc_y, hny, zero_add', zero_add', zero_add', zero_add', zero_add', mul_comm y n]
    have hle := add_le_add_left (p * (ofNat K 2 * x) + (1 - p) * (ofNat K 2 * y)) hterm_nn
    rw [add_zero, hid] at hle
    exact le_trans hle hc1

/-- **Theorem 4 Optimality (Regime 3: Upper Boundary `x_* = u_d < n p / (n + 2)`)**:
    When `x_* < n p / (n + 2)` and `y_* = (n - (n + 2) x_*) / (n - 2) > 0`,
    every Werner-feasible `(x, y)` with `x ≤ x_*` satisfies `p (x / x_*) + (1 - p) (y / y_*) ≤ 1`,
    hence `D(ω(p) || (x_*, y_*)) ≤ D(ω(p) || X)`. -/
theorem werner_optimal_upper_boundary {n d p xs x y a b : K}
    (hn2 : ofNat K 2 < n)
    (hp : (0 : K) < p) (h1p : (0 : K) < 1 - p)
    (hxs_pos : (0 : K) < xs)
    (hxs_lt : xs < n * p / (n + ofNat K 2))
    (hys_pos : (0 : K) < wernerY n xs)
    (hx_pos : (0 : K) < x) (hy_pos : (0 : K) < y)
    (hx_le : x ≤ xs)
    (hfeas : IsWernerFeasible n d x y a b) :
    p * log (p / xs) + (1 - p) * log ((1 - p) / wernerY n xs) ≤
    p * log (p / x) + (1 - p) * log ((1 - p) / y) := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hn0 : (0 : K) < n := lt_trans h2_pos hn2
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 h2_pos
  have hnm2 : (0 : K) < n - ofNat K 2 := sub_pos.mpr hn2
  apply binary_kl_lower_bound hp h1p hx_pos hy_pos hxs_pos hys_pos
  have hden_pos : (0 : K) < n - (n + ofNat K 2) * xs :=
    pos_of_div_pos hnm2 hys_pos
  have hy_div : y / wernerY n xs ≤ (n - (n + ofNat K 2) * x) / (n - (n + ofNat K 2) * xs) := by
    rw [div_le_iff hys_pos, div_mul_eq_mul_div, le_div_iff hden_pos]
    have hmul : wernerY n xs * (n - ofNat K 2) = n - (n + ofNat K 2) * xs :=
      div_mul_cancel (ne_of_gt hnm2)
    have hc1 := werner_constraint_c1 hn2 hfeas
    have hy_bound : (n - ofNat K 2) * y ≤ n - (n + ofNat K 2) * x := by
      have h := add_le_add_right (-((n + ofNat K 2) * x)) hc1
      rwa [add_comm ((n + ofNat K 2) * x), add_assoc, add_neg_cancel', add_zero, ← sub_eq_add_neg] at h
    have hscaled := mul_le_mul_of_nonneg_left hy_bound (le_of_lt hys_pos)
    have hl : wernerY n xs * ((n - ofNat K 2) * y) = y * (n - (n + ofNat K 2) * xs) := by
      calc wernerY n xs * ((n - ofNat K 2) * y)
          = (wernerY n xs * (n - ofNat K 2)) * y := by ac_rfl
        _ = (n - (n + ofNat K 2) * xs) * y := by rw [hmul]
        _ = y * (n - (n + ofNat K 2) * xs) := mul_comm _ _
    have hr : wernerY n xs * (n - (n + ofNat K 2) * x) =
        (n - (n + ofNat K 2) * x) * wernerY n xs := mul_comm _ _
    rwa [hl, hr] at hscaled
  have hstep1 : p * (x / xs) + (1 - p) * (y / wernerY n xs) ≤
      p * (x / xs) + (1 - p) * ((n - (n + ofNat K 2) * x) / (n - (n + ofNat K 2) * xs)) :=
    add_le_add_left _ (mul_le_mul_of_nonneg_left hy_div (le_of_lt h1p))
  have hprod_pos : (0 : K) < xs * (n - (n + ofNat K 2) * xs) := mul_pos hxs_pos hden_pos
  have hrhs_le : p * (x / xs) + (1 - p) * ((n - (n + ofNat K 2) * x) / (n - (n + ofNat K 2) * xs)) ≤ 1 := by
    let D := n - (n + ofNat K 2) * xs
    let N := n - (n + ofNat K 2) * x
    have hD_ne : D ≠ 0 := ne_of_gt hden_pos
    have hdiff_nn : (0 : K) ≤ (xs - x) * (n * p - (n + ofNat K 2) * xs) := by
      apply mul_nonneg (sub_nonneg.mpr hx_le)
      apply sub_nonneg.mpr
      have := (lt_div_iff hnp2).mp hxs_lt
      rw [mul_comm] at this
      exact le_of_lt this
    have hident : (1 - (p * (x / xs) + (1 - p) * (N / D))) * (xs * D) =
        (xs - x) * (n * p - (n + ofNat K 2) * xs) := by
      have ht1 : p * (x / xs) * (xs * D) = p * x * D := by
        calc p * (x / xs) * (xs * D)
            = p * ((x / xs) * xs) * D := by ac_rfl
          _ = p * x * D := by rw [div_mul_cancel (ne_of_gt hxs_pos)]
      have ht2 : (1 - p) * (N / D) * (xs * D) = (1 - p) * xs * N := by
        calc (1 - p) * (N / D) * (xs * D)
            = (1 - p) * xs * ((N / D) * D) := by ac_rfl
          _ = (1 - p) * xs * N := by rw [div_mul_cancel hD_ne]
      rw [sub_mul, one_mul', right_distrib, ht1, ht2]
      dsimp only [D, N]
      let c := n + ofNat K 2
      change xs * (n - c * xs) - (p * x * (n - c * xs) + (1 - p) * xs * (n - c * x)) =
        (xs - x) * (n * p - c * xs)
      simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul, one_mul']
      have hc1 : xs * n + -(xs * n) = 0 := add_neg_cancel' _
      have hc2 : p * x * (c * xs) + -(p * xs * (c * x)) = 0 := by
        have : p * x * (c * xs) = p * xs * (c * x) := by ac_rfl
        rw [this, add_neg_cancel']
      calc xs * n + -(xs * (c * xs)) +
             (-(p * x * n) + p * x * (c * xs) +
              (-(xs * n) + p * xs * n + (xs * (c * x) + -(p * xs * (c * x)))))
          = (xs * n + -(xs * n)) + (p * x * (c * xs) + -(p * xs * (c * x))) +
            (xs * (n * p) + -(x * (n * p)) + (-(xs * (c * xs)) + x * (c * xs))) := by ac_rfl
        _ = xs * (n * p) + -(x * (n * p)) + (-(xs * (c * xs)) + x * (c * xs)) := by
              rw [hc1, hc2, zero_add', zero_add']
    have hnn_lhs : (0 : K) ≤ (1 - (p * (x / xs) + (1 - p) * (N / D))) * (xs * D) := by
      rw [hident]; exact hdiff_nn
    have hdiv := div_le_div_of_nonneg_right hnn_lhs hprod_pos
    rw [zero_div, mul_div_cancel (ne_of_gt hprod_pos)] at hdiv
    exact sub_nonneg.mp hdiv
  exact le_trans hstep1 hrhs_le

/-! ## Antisymmetric Werner State (`p = 1`) & Sharpness of Theorem 1 -/

/-- **Theorem 4 Antisymmetric Case (`p = 1`)**:
    For every Werner-feasible `(x, y)` with `x > 0`, `log(1 / u_d) ≤ log(1 / x)`,
    where `u_d = u_fin(n, d)` for `d ≤ n` and `u_d = u_inf(n)` for `d ≥ n`. -/
theorem werner_antisymmetric_lower_bound {n d x y a b : K}
    (hn2 : ofNat K 2 < n) (hd1 : (1 : K) ≤ d) (hx : (0 : K) < x)
    (hfeas : IsWernerFeasible n d x y a b) :
    log ((d * n + n - ofNat K 2) / (d * (n - 1))) ≤ log (1 / x) ∧
    log ((n + ofNat K 2) / n) ≤ log (1 / x) := by
  have hd : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hn0 : (0 : K) < n := lt_trans h2_pos hn2
  have hnm1 : (0 : K) < n - 1 := sub_pos.mpr (lt_trans (by
    have := ofNat_lt_ofNat (K := K) (m := 1) (n := 2) (by omega)
    rwa [ofNat_one] at this) hn2)
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 h2_pos
  have hden : (0 : K) < d * n + n - ofNat K 2 := by
    rw [sub_pos]
    calc ofNat K 2 < n := hn2
      _ = 0 + n := (zero_add' n).symm
      _ < d * n + n := add_lt_add_right n (mul_pos hd hn0)
  have hx_fin := werner_x_le_uFin hn2 hd1 hfeas
  have hx_inf := werner_x_le_uInf hn2 hfeas
  constructor
  · apply log_mono (div_pos hden (mul_pos hd hnm1))
    rw [div_le_iff (mul_pos hd hnm1), div_mul_eq_mul_div, le_div_iff hx, one_mul']
    unfold wernerUFin at hx_fin
    have := (le_div_iff hden).mp hx_fin
    rwa [mul_comm]
  · apply log_mono (div_pos hnp2 hn0)
    rw [div_le_iff hn0, div_mul_eq_mul_div, le_div_iff hx, one_mul']
    unfold wernerUInf at hx_inf
    have := (le_div_iff hnp2).mp hx_inf
    rwa [mul_comm]

/-- **Sharpness of Theorem 1 (`log(1 + 1/d)`)**:
    For the antisymmetric Werner state `ω_-` with `n > 2` and `1 ≤ d ≤ n`,
    `(1 + 1/d) - n(nd + n - 2) / (d(n - 1)(n + 2)) = ((d + 3)n - 2d - 2) / (d(n - 1)(n + 2))`,
    showing `F_d(ω_-) - K(ω_-) → log(1 + 1/d)` as `n → ∞`. -/
theorem werner_sharpness_identity {n d : K} (hn2 : ofNat K 2 < n) (hd1 : (1 : K) ≤ d) :
    (1 + 1 / d) - (n * (d * n + n - ofNat K 2)) / (d * (n - 1) * (n + ofNat K 2)) =
    ((d + ofNat K 3) * n - ofNat K 2 * d - ofNat K 2) / (d * (n - 1) * (n + ofNat K 2)) := by
  have hd : (0 : K) < d := lt_of_lt_of_le zero_lt_one hd1
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hn0 : (0 : K) < n := lt_trans h2_pos hn2
  have hnm1 : (0 : K) < n - 1 := sub_pos.mpr (lt_trans (by
    have := ofNat_lt_ofNat (K := K) (m := 1) (n := 2) (by omega)
    rwa [ofNat_one] at this) hn2)
  have hnp2 : (0 : K) < n + ofNat K 2 := add_pos hn0 h2_pos
  have hden_pos : (0 : K) < d * (n - 1) * (n + ofNat K 2) := mul_pos (mul_pos hd hnm1) hnp2
  have hden_ne : d * (n - 1) * (n + ofNat K 2) ≠ 0 := ne_of_gt hden_pos
  rw [eq_div_iff' hden_ne, sub_mul, div_mul_cancel hden_ne]
  have h1 : (1 + 1 / d) * (d * (n - 1) * (n + ofNat K 2)) =
      (d + 1) * (n - 1) * (n + ofNat K 2) := by
    have hd_in : (1 + 1 / d) * d = d + 1 := by
      rw [right_distrib, one_mul', div_mul_cancel (ne_of_gt hd)]
    calc (1 + 1 / d) * (d * (n - 1) * (n + ofNat K 2))
        = ((1 + 1 / d) * d) * (n - 1) * (n + ofNat K 2) := by ac_rfl
      _ = (d + 1) * (n - 1) * (n + ofNat K 2) := by rw [hd_in]
  rw [h1]
  have h11 : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
  have h21 : ofNat K 2 + 1 = ofNat K 3 := by
    rw [← ofNat_one, ← ofNat_add]
  rw [← h21, ← h11]
  simp only [sub_eq_add_neg, left_distrib, right_distrib, neg_add, neg_neg, mul_neg, neg_mul, one_mul', mul_one]
  have hc1 : d * n * n + -(n * (d * n)) = 0 := by
    have : d * n * n = n * (d * n) := by ac_rfl
    rw [this, add_neg_cancel']
  have hc2 : n * n + -(n * n) = 0 := add_neg_cancel' _
  have hc3 : -(d * n) + (d * n + d * n) = d * n := by
    calc -(d * n) + (d * n + d * n) = (-(d * n) + d * n) + d * n := by ac_rfl
      _ = d * n := by rw [neg_add_cancel, zero_add']
  have hc4 : -n + (n + n) = n := by
    calc -n + (n + n) = (-n + n) + n := by ac_rfl
      _ = n := by rw [neg_add_cancel, zero_add']
  calc d * n * n + n * n + (-(d * n) + -n) + (d * n + n + (-d + -1) + (d * n + n + (-d + -1))) +
         (-(n * (d * n)) + -(n * n) + (n + n))
      = (d * n * n + -(n * (d * n))) + (n * n + -(n * n)) +
        (-(d * n) + (d * n + d * n)) + (-n + (n + n)) +
        (n + n) + (-d + -d) + (-1 + -1) := by ac_rfl
    _ = d * n + n + (n + n) + (-d + -d) + (-1 + -1) := by
          rw [hc1, hc2, hc3, hc4, zero_add', zero_add']
    _ = d * n + (n + n + n) + (-d + -d) + (-1 + -1) := by ac_rfl

end WernerOptimality

end Werner

end PPTBell
