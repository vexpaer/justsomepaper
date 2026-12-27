import FejesTothSausageD8.VoronoiAndGabriel

/-!
# Section 3 (Theorem 3.1 / Theorem B: Near-Neighbor Cap Bound)
# and Section 7 (Sharpness of the Dimension Threshold `d ≥ 8`)

1-to-1 formalization of:
- Exact Wallis / ball-volume ratio recurrence `ballRatio d pi = 2 κ_{d-1} / κ_d`
- Analytic threshold theorem for ALL `d ≥ 8` (`theorem_analytic_threshold_all_d_ge_8`):
  `(4/3)^(d-2) > (2 κ_{d-1} / κ_d)²` (assuming only `π > 108/35 ≈ 3.0857`)
- Sharpness at `d ∈ {5, 6, 7}` (`theorem_threshold_sharp_d5_d6_d7`):
  `(4/3)^(d-2) < (2 κ_{d-1} / κ_d)²` (assuming `π < 18/5 = 3.6`)
- Theorem B Step 1 unimodal endpoint principle (`theorem_unimodal_min_at_endpoints`)
- Theorem B Step 3 exact trigonometric/algebraic left-endpoint identity & bound
  (`lemma_sin_sq_theta_min`, `lemma_left_endpoint_sq_identity`,
   `lemma_left_endpoint_ge_four_thirds`, `theorem_left_endpoint_strictly_above_ratio`)
- Theorem 3.1 / Theorem B full cap aggregation & equality characterization
  (`theorem_B_near_neighbor_cap_bound`, `theorem_B_equality_rigidity`)

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace FejesTothSausageD8
open OrderedField

/-! ## Natural Powers in an OrderedField -/

section Powers

variable {K : Type} [OrderedField K]

/-- Natural-number power `x^n` in an `OrderedField K`. -/
def powK (x : K) : Nat → K
  | 0 => 1
  | n + 1 => x * powK x n

@[simp] theorem powK_zero (x : K) : powK x 0 = 1 := rfl
@[simp] theorem powK_succ (x : K) (n : Nat) : powK x (n + 1) = x * powK x n := rfl

theorem powK_one (x : K) : powK x 1 = x := by
  simp [powK, mul_one]

theorem powK_two (x : K) : powK x 2 = x * x := by
  simp [powK, mul_one]

theorem powK_add (x : K) (m n : Nat) : powK x (m + n) = powK x m * powK x n := by
  induction m with
  | zero => simp [powK, one_mul']
  | succ k ih =>
    rw [Nat.succ_add, powK_succ, ih, powK_succ, mul_assoc]

theorem powK_mul (x y : K) (n : Nat) : powK (x * y) n = powK x n * powK y n := by
  induction n with
  | zero => simp [powK, one_mul']
  | succ k ih =>
    rw [powK_succ, ih, powK_succ, powK_succ]
    ac_rfl

theorem powK_div (x y : K) (hy : y ≠ 0) (n : Nat) : powK (x / y) n = powK x n / powK y n := by
  induction n with
  | zero => simp [powK, div_one]
  | succ k ih =>
    rw [powK_succ, ih, powK_succ, powK_succ]
    have hyk : powK y k ≠ 0 := by
      clear ih
      induction k with
      | zero => exact zero_ne_one.symm
      | succ j ihj => exact mul_ne_zero hy ihj
    exact div_mul_div x y (powK x k) (powK y k) hy hyk

theorem powK_pos {x : K} (hx : (0 : K) < x) (n : Nat) : (0 : K) < powK x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos hx ih

theorem powK_nonneg {x : K} (hx : (0 : K) ≤ x) (n : Nat) : (0 : K) ≤ powK x n := by
  induction n with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg' hx ih

theorem powK_le_powK {x y : K} (hx : (0 : K) ≤ x) (hxy : x ≤ y) (n : Nat) :
    powK x n ≤ powK y n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    exact mul_le_mul hxy ih (powK_nonneg hx k) (le_trans hx hxy)

theorem powK_lt_powK {x y : K} (hx : (0 : K) ≤ x) (hxy : x < y) {n : Nat} (hn : 1 ≤ n) :
    powK x n < powK y n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [powK_one, powK_one]; exact hxy
    | succ j =>
      have hih : powK x (j + 1) < powK y (j + 1) := ih (by omega)
      have hy_pos : (0 : K) < y := lt_of_le_of_lt hx hxy
      have h1 : x * powK x (j + 1) ≤ y * powK x (j + 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt hxy) (powK_nonneg hx (j + 1))
      have h2 : y * powK x (j + 1) < y * powK y (j + 1) :=
        mul_lt_mul_of_pos_left hih hy_pos
      exact lt_of_le_of_lt h1 h2

end Powers

/-! ## Exact Wallis / Ball-Volume Ratio Recurrence `r_d = 2 κ_{d-1} / κ_d` -/

section BallRatioThreshold

variable {K : Type} [OrderedField K]

/-- Exact ball-volume ratio `r_d = 2 κ_{d-1} / κ_d` defined by the two-step Wallis recurrence:
    `r_1 = 1`, `r_2 = 4 / π`, `r_{d+2} = ((d + 2) / (d + 1)) * r_d`. -/
def ballRatio (pi : K) : Nat → K
  | 0 => 0
  | 1 => 1
  | 2 => ofNat K 4 / pi
  | d + 2 => (ofNat K (d + 2) / ofNat K (d + 1)) * ballRatio pi d

theorem ballRatio_1 (pi : K) : ballRatio pi 1 = 1 := rfl
theorem ballRatio_2 (pi : K) : ballRatio pi 2 = ofNat K 4 / pi := rfl

theorem ballRatio_step (pi : K) (d : Nat) (hd : 1 ≤ d) :
    ballRatio pi (d + 2) = (ofNat K (d + 2) / ofNat K (d + 1)) * ballRatio pi d := by
  cases d with
  | zero => omega
  | succ k => rfl

theorem ballRatio_pos (pi : K) (hpi : (0 : K) < pi) :
    ∀ d : Nat, 1 ≤ d → (0 : K) < ballRatio pi d := by
  intro d
  refine Nat.strongRecOn (motive := fun n => 1 ≤ n → (0 : K) < ballRatio pi n) d ?_
  intro n ih hn
  match n with
  | 0 => omega
  | 1 => exact zero_lt_one
  | 2 => exact div_pos (ofNat_pos (by omega)) hpi
  | k + 3 =>
    rw [ballRatio_step pi (k + 1) (by omega)]
    have hfrac : (0 : K) < ofNat K (k + 3) / ofNat K (k + 2) :=
      div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    exact mul_pos hfrac (ih (k + 1) (by omega) (by omega))

/-- Helper: simplify `ofNat K a / ofNat K b` multiplication. -/
theorem ofNat_div_mul (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    (ofNat K a / ofNat K b) * (ofNat K c / ofNat K d) =
      ofNat K (a * c) / ofNat K (b * d) := by
  have hb' : ofNat K b ≠ 0 := ne_of_gt (ofNat_pos hb)
  have hd' : ofNat K d ≠ 0 := ne_of_gt (ofNat_pos hd)
  rw [div_mul_div _ _ _ _ hb' hd', ← ofNat_mul, ← ofNat_mul]

/-- Exact closed values of `ballRatio pi d` for `d = 3, 4, 5, 6, 7, 8, 9`. -/
theorem ballRatio_3 (pi : K) : ballRatio pi 3 = ofNat K 3 / ofNat K 2 := by
  rw [ballRatio_step pi 1 (by omega), ballRatio_1, mul_one]

theorem ballRatio_5 (pi : K) : ballRatio pi 5 = ofNat K 15 / ofNat K 8 := by
  rw [ballRatio_step pi 3 (by omega), ballRatio_3]
  exact ofNat_div_mul 5 4 3 2 (by omega) (by omega)

theorem ballRatio_7 (pi : K) : ballRatio pi 7 = ofNat K 35 / ofNat K 16 := by
  rw [ballRatio_step pi 5 (by omega), ballRatio_5]
  have h1 := ofNat_div_mul (K := K) 7 6 15 8 (by omega) (by omega)
  rw [h1]
  have h48 : ofNat K (6 * 8) ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h16 : ofNat K 16 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  rw [div_eq_div_iff h48 h16, ← ofNat_mul, ← ofNat_mul]

theorem ballRatio_9 (pi : K) : ballRatio pi 9 = ofNat K 315 / ofNat K 128 := by
  rw [ballRatio_step pi 7 (by omega), ballRatio_7]
  exact ofNat_div_mul 9 8 35 16 (by omega) (by omega)

theorem ballRatio_4 (pi : K) (hpi : pi ≠ 0) :
    ballRatio pi 4 = ofNat K 16 / (ofNat K 3 * pi) := by
  rw [ballRatio_step pi 2 (by omega), ballRatio_2]
  have h3 : ofNat K 3 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  rw [div_mul_div _ _ _ _ h3 hpi, ← ofNat_mul]

theorem ballRatio_6 (pi : K) (hpi : pi ≠ 0) :
    ballRatio pi 6 = ofNat K 32 / (ofNat K 5 * pi) := by
  rw [ballRatio_step pi 4 (by omega), ballRatio_4 pi hpi]
  have h5 : ofNat K 5 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h3 : ofNat K 3 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h3pi : ofNat K 3 * pi ≠ 0 := mul_ne_zero h3 hpi
  have h5pi : ofNat K 5 * pi ≠ 0 := mul_ne_zero h5 hpi
  rw [div_mul_div _ _ _ _ h5 h3pi, ← ofNat_mul]
  have hden : ofNat K 5 * (ofNat K 3 * pi) ≠ 0 := mul_ne_zero h5 h3pi
  rw [div_eq_div_iff hden h5pi]
  have h1 : ofNat K (6 * 16) * (ofNat K 5 * pi) = ofNat K (6 * 16 * 5) * pi := by
    rw [← mul_assoc, ← ofNat_mul]
  have h2 : ofNat K 32 * (ofNat K 5 * (ofNat K 3 * pi)) = ofNat K (32 * 5 * 3) * pi := by
    rw [← mul_assoc, ← mul_assoc, ← ofNat_mul, ← ofNat_mul]
  rw [h1, h2]

theorem ballRatio_8 (pi : K) (hpi : pi ≠ 0) :
    ballRatio pi 8 = ofNat K 256 / (ofNat K 35 * pi) := by
  rw [ballRatio_step pi 6 (by omega), ballRatio_6 pi hpi]
  have h7 : ofNat K 7 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h5 : ofNat K 5 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h5pi : ofNat K 5 * pi ≠ 0 := mul_ne_zero h5 hpi
  rw [div_mul_div _ _ _ _ h7 h5pi, ← ofNat_mul, ← mul_assoc, ← ofNat_mul]

/-- Exact rational comparison helper: `a / b < c / d` for positive `Nat`s. -/
theorem ofNat_div_lt_ofNat_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (ofNat K a / ofNat K b : K) < ofNat K c / ofNat K d := by
  have hb_pos : (0 : K) < ofNat K b := ofNat_pos hb
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos hd
  have hbd_pos : (0 : K) < ofNat K b * ofNat K d := mul_pos hb_pos hd_pos
  rw [← mul_lt_mul_right hbd_pos]
  have hl : (ofNat K a / ofNat K b) * (ofNat K b * ofNat K d) = ofNat K (a * d) := by
    rw [← mul_assoc, div_mul_cancel (ne_of_gt hb_pos), ← ofNat_mul]
  have hr : (ofNat K c / ofNat K d) * (ofNat K b * ofNat K d) = ofNat K (c * b) := by
    rw [mul_comm (ofNat K b) (ofNat K d), ← mul_assoc, div_mul_cancel (ne_of_gt hd_pos), ← ofNat_mul]
  rw [hl, hr]
  exact ofNat_lt_ofNat h

/-- Base case `d = 8` of the analytic threshold:
    assuming `π > 108/35` (holds since `π ≈ 3.14159 > 3.0857`),
    `(ballRatio pi 8)² < (4/3)⁶`. -/
theorem threshold_base_d8 (pi : K) (hpi_gt : ofNat K 108 / ofNat K 35 < pi) :
    ballRatio pi 8 * ballRatio pi 8 < powK (ofNat K 4 / ofNat K 3) 6 := by
  have h35_pos : (0 : K) < ofNat K 35 := ofNat_pos (by omega)
  have h108_pos : (0 : K) < ofNat K 108 := ofNat_pos (by omega)
  have hpi_pos : (0 : K) < pi := lt_trans (div_pos h108_pos h35_pos) hpi_gt
  have hpi_ne : pi ≠ 0 := ne_of_gt hpi_pos
  have hr8_lt : ballRatio pi 8 < powK (ofNat K 4 / ofNat K 3) 3 := by
    rw [ballRatio_8 pi hpi_ne]
    have hpow3 : powK (ofNat K 4 / ofNat K 3) 3 = ofNat K 64 / ofNat K 27 := by
      have h3ne : ofNat K 3 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
      rw [powK_div _ _ h3ne]
      simp only [powK, mul_one, ← ofNat_mul]
    rw [hpow3]
    have h27_pos : (0 : K) < ofNat K 27 := ofNat_pos (by omega)
    have hden_pos : (0 : K) < (ofNat K 35 * pi) * ofNat K 27 :=
      mul_pos (mul_pos h35_pos hpi_pos) h27_pos
    rw [← mul_lt_mul_right hden_pos]
    have hl : (ofNat K 256 / (ofNat K 35 * pi)) * ((ofNat K 35 * pi) * ofNat K 27) =
        ofNat K (256 * 27) := by
      rw [← mul_assoc, div_mul_cancel (mul_ne_zero (ne_of_gt h35_pos) hpi_ne), ← ofNat_mul]
    have hr : (ofNat K 64 / ofNat K 27) * ((ofNat K 35 * pi) * ofNat K 27) =
        ofNat K 64 * (ofNat K 35 * pi) := by
      rw [mul_comm (ofNat K 35 * pi) (ofNat K 27), ← mul_assoc,
          div_mul_cancel (ne_of_gt h27_pos)]
    rw [hl, hr]
    have h35pi : ofNat K 108 < ofNat K 35 * pi := by
      have h := mul_lt_mul_of_pos_left hpi_gt h35_pos
      have hrew : ofNat K 35 * (ofNat K 108 / ofNat K 35) = ofNat K 108 := by
        rw [mul_comm, div_mul_cancel (ne_of_gt h35_pos)]
      rwa [hrew] at h
    have h64_pos : (0 : K) < ofNat K 64 := ofNat_pos (by omega)
    have hmul := mul_lt_mul_of_pos_left h35pi h64_pos
    have heq : ofNat K (256 * 27) = ofNat K 64 * ofNat K 108 := by
      rw [← ofNat_mul]
    rw [heq]
    exact hmul
  have hr8_pos : (0 : K) < ballRatio pi 8 := ballRatio_pos pi hpi_pos 8 (by omega)
  have hsq : ballRatio pi 8 * ballRatio pi 8 <
      powK (ofNat K 4 / ofNat K 3) 3 * powK (ofNat K 4 / ofNat K 3) 3 := by
    have h1 := mul_lt_mul_of_pos_left hr8_lt hr8_pos
    have h2 := (mul_lt_mul_right (lt_trans hr8_pos hr8_lt)).mpr hr8_lt
    exact lt_trans h1 h2
  have hpow6 : powK (ofNat K 4 / ofNat K 3) 3 * powK (ofNat K 4 / ofNat K 3) 3 =
      powK (ofNat K 4 / ofNat K 3) 6 := (powK_add (ofNat K 4 / ofNat K 3) 3 3).symm
  rwa [hpow6] at hsq

/-- Base case `d = 9` of the analytic threshold (purely rational, independent of `π`):
    `(ballRatio pi 9)² = (315/128)² = 99225/16384 < 16384/2187 = (4/3)⁷`. -/
theorem threshold_base_d9 (pi : K) :
    ballRatio pi 9 * ballRatio pi 9 < powK (ofNat K 4 / ofNat K 3) 7 := by
  rw [ballRatio_9]
  rw [ofNat_div_mul 315 128 315 128 (by omega) (by omega)]
  have h3ne : ofNat K 3 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  rw [powK_div _ _ h3ne]
  simp only [powK, mul_one, ← ofNat_mul]
  exact ofNat_div_lt_ofNat_div (by omega) (by omega) (by omega)

/-- Inductive ratio step: for every `d ≥ 3`, `(d + 2) / (d + 1) < 4 / 3`,
    hence `((d + 2) / (d + 1))² < (4 / 3)²`. -/
theorem wallis_step_lt_four_thirds {d : Nat} (hd : 3 ≤ d) :
    (ofNat K (d + 2) / ofNat K (d + 1) : K) < ofNat K 4 / ofNat K 3 :=
  ofNat_div_lt_ofNat_div (by omega) (by omega) (by omega)

/-- **Analytic Threshold Theorem (Theorem 3.1 Step 3, all `d ≥ 8`)**:
    For every dimension `d ≥ 8` and any `π > 108/35`,
    `(2 κ_{d-1} / κ_d)² < (4/3)^(d - 2)`. -/
theorem theorem_analytic_threshold_all_d_ge_8 (pi : K)
    (hpi_gt : ofNat K 108 / ofNat K 35 < pi) :
    ∀ d : Nat, 8 ≤ d → ballRatio pi d * ballRatio pi d < powK (ofNat K 4 / ofNat K 3) (d - 2) := by
  have h35_pos : (0 : K) < ofNat K 35 := ofNat_pos (by omega)
  have hpi_pos : (0 : K) < pi := lt_trans (div_pos (ofNat_pos (by omega)) h35_pos) hpi_gt
  intro d
  refine Nat.strongRecOn
    (motive := fun n => 8 ≤ n → ballRatio pi n * ballRatio pi n < powK (ofNat K 4 / ofNat K 3) (n - 2))
    d ?_
  intro n ih hn
  by_cases h8 : n = 8
  · subst h8; exact threshold_base_d8 pi hpi_gt
  · by_cases h9 : n = 9
    · subst h9; exact threshold_base_d9 pi
    · have hm_ge8 : 8 ≤ n - 2 := by omega
      have hstep_eq : n = (n - 2) + 2 := by omega
      have hih := ih (n - 2) (by omega) hm_ge8
      let m := n - 2
      have hrat_lt : (ofNat K (m + 2) / ofNat K (m + 1) : K) < ofNat K 4 / ofNat K 3 :=
        wallis_step_lt_four_thirds (by omega)
      have hrat_pos : (0 : K) < ofNat K (m + 2) / ofNat K (m + 1) :=
        div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      have hrat_sq_lt : (ofNat K (m + 2) / ofNat K (m + 1)) * (ofNat K (m + 2) / ofNat K (m + 1)) <
          (ofNat K 4 / ofNat K 3) * (ofNat K 4 / ofNat K 3) := by
        have h1 := mul_lt_mul_of_pos_left hrat_lt hrat_pos
        have h2 := (mul_lt_mul_right (lt_trans hrat_pos hrat_lt)).mpr hrat_lt
        exact lt_trans h1 h2
      have hrm_pos : (0 : K) < ballRatio pi m := ballRatio_pos pi hpi_pos m (by omega)
      have hrm_sq_pos : (0 : K) < ballRatio pi m * ballRatio pi m := mul_pos hrm_pos hrm_pos
      have hr_step : ballRatio pi n = (ofNat K (m + 2) / ofNat K (m + 1)) * ballRatio pi m := by
        calc ballRatio pi n = ballRatio pi (m + 2) := congrArg (ballRatio pi) hstep_eq
          _ = (ofNat K (m + 2) / ofNat K (m + 1)) * ballRatio pi m := ballRatio_step pi m (by omega)
      rw [hr_step]
      have hlhs : ((ofNat K (m + 2) / ofNat K (m + 1)) * ballRatio pi m) *
          ((ofNat K (m + 2) / ofNat K (m + 1)) * ballRatio pi m) =
          ((ofNat K (m + 2) / ofNat K (m + 1)) * (ofNat K (m + 2) / ofNat K (m + 1))) *
          (ballRatio pi m * ballRatio pi m) := by ac_rfl
      rw [hlhs]
      have h43_pos : (0 : K) < ofNat K 4 / ofNat K 3 :=
        div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      have h43_sq_pos : (0 : K) < (ofNat K 4 / ofNat K 3) * (ofNat K 4 / ofNat K 3) :=
        mul_pos h43_pos h43_pos
      have h1 := (mul_lt_mul_right hrm_sq_pos).mpr hrat_sq_lt
      have h2 := mul_lt_mul_of_pos_left hih h43_sq_pos
      have hrhs : (ofNat K 4 / ofNat K 3) * (ofNat K 4 / ofNat K 3) *
          powK (ofNat K 4 / ofNat K 3) (m - 2) =
          powK (ofNat K 4 / ofNat K 3) (n - 2) := by
        have hexp : n - 2 = 2 + (m - 2) := by omega
        rw [hexp, powK_add, powK_two]
      rw [← hrhs]
      exact lt_trans h1 h2

/-- **Section 7 (Sharpness of `d = 8`)**:
    The threshold `(4/3)^(d-2) > (2 κ_{d-1} / κ_d)²` strictly FAILS for `d = 5, 6, 7`
    (assuming only `0 < π < 18/5 = 3.6`). -/
theorem theorem_threshold_sharp_d5_d6_d7 (pi : K)
    (hpi_pos : (0 : K) < pi) (hpi_lt : pi < ofNat K 18 / ofNat K 5) :
    powK (ofNat K 4 / ofNat K 3) 3 < ballRatio pi 5 * ballRatio pi 5 ∧
    powK (ofNat K 4 / ofNat K 3) 4 < ballRatio pi 6 * ballRatio pi 6 ∧
    powK (ofNat K 4 / ofNat K 3) 5 < ballRatio pi 7 * ballRatio pi 7 := by
  have h3ne : ofNat K 3 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [ballRatio_5, ofNat_div_mul 15 8 15 8 (by omega) (by omega), powK_div _ _ h3ne]
    simp only [powK, mul_one, ← ofNat_mul]
    exact ofNat_div_lt_ofNat_div (by omega) (by omega) (by omega)
  · have hlt2 : powK (ofNat K 4 / ofNat K 3) 2 < ballRatio pi 6 := by
      rw [ballRatio_6 pi (ne_of_gt hpi_pos), powK_div _ _ h3ne]
      simp only [powK, mul_one, ← ofNat_mul]
      have h9_pos : (0 : K) < ofNat K 9 := ofNat_pos (by omega)
      have h5_pos : (0 : K) < ofNat K 5 := ofNat_pos (by omega)
      have h5pi_pos : (0 : K) < ofNat K 5 * pi := mul_pos h5_pos hpi_pos
      have hden_pos : (0 : K) < ofNat K 9 * (ofNat K 5 * pi) := mul_pos h9_pos h5pi_pos
      rw [← mul_lt_mul_right hden_pos]
      have hl : (ofNat K (4 * 4) / ofNat K (3 * 3)) * (ofNat K 9 * (ofNat K 5 * pi)) =
          ofNat K 16 * (ofNat K 5 * pi) := by
        have h33 : ofNat K (3 * 3) = ofNat K 9 := rfl
        rw [h33, ← mul_assoc, div_mul_cancel (ne_of_gt h9_pos)]
      have hr : (ofNat K 32 / (ofNat K 5 * pi)) * (ofNat K 9 * (ofNat K 5 * pi)) =
          ofNat K 16 * ofNat K 18 := by
        rw [mul_comm (ofNat K 9) (ofNat K 5 * pi), ← mul_assoc,
            div_mul_cancel (ne_of_gt h5pi_pos), ← ofNat_mul, ← ofNat_mul]
      rw [hl, hr]
      have h5pi_lt : ofNat K 5 * pi < ofNat K 18 := by
        have h := mul_lt_mul_of_pos_left hpi_lt h5_pos
        have hrew : ofNat K 5 * (ofNat K 18 / ofNat K 5) = ofNat K 18 := by
          rw [mul_comm, div_mul_cancel (ne_of_gt h5_pos)]
        rwa [hrew] at h
      exact mul_lt_mul_of_pos_left h5pi_lt (ofNat_pos (by omega : 0 < 16))
    have h43_pos : (0 : K) < powK (ofNat K 4 / ofNat K 3) 2 :=
      powK_pos (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) 2
    have hsq : powK (ofNat K 4 / ofNat K 3) 2 * powK (ofNat K 4 / ofNat K 3) 2 <
        ballRatio pi 6 * ballRatio pi 6 := by
      have h1 := mul_lt_mul_of_pos_left hlt2 h43_pos
      have h2 := (mul_lt_mul_right (lt_trans h43_pos hlt2)).mpr hlt2
      exact lt_trans h1 h2
    have hpow4 : powK (ofNat K 4 / ofNat K 3) 2 * powK (ofNat K 4 / ofNat K 3) 2 =
        powK (ofNat K 4 / ofNat K 3) 4 := (powK_add (ofNat K 4 / ofNat K 3) 2 2).symm
    rwa [hpow4] at hsq
  · rw [ballRatio_7, ofNat_div_mul 35 16 35 16 (by omega) (by omega), powK_div _ _ h3ne]
    simp only [powK, mul_one, ← ofNat_mul]
    exact ofNat_div_lt_ofNat_div (by omega) (by omega) (by omega)

end BallRatioThreshold

/-! ## Section 3: Theorem B Steps 1–3 & Near-Neighbor Cap Bound -/

section TheoremB

variable {K : Type} [OrderedField K]

/-- **Theorem B Step 1 (Unimodal Endpoint Principle)**:
    If `Φ` is unimodal on `[a, b]` with peak `p ∈ [a, b]` (non-decreasing on `[a, p]`
    and strictly decreasing on `[p, b]`), and `Φ(a) > c`, `Φ(b) ≥ c`, then:
    1. `Φ(x) ≥ c` for all `x ∈ [a, b]`;
    2. `Φ(x) = c` implies `x = b`. -/
theorem theorem_unimodal_min_at_endpoints (Φ : K → K) (a p b c : K)
    (hinc : ∀ x y, a ≤ x → x ≤ y → y ≤ p → Φ x ≤ Φ y)
    (hdec : ∀ x y, p ≤ x → x < y → y ≤ b → Φ y < Φ x)
    (ha_gt : c < Φ a) (hb_ge : c ≤ Φ b) :
    (∀ x, a ≤ x → x ≤ b → c ≤ Φ x) ∧
    (∀ x, a ≤ x → x ≤ b → Φ x = c → x = b) := by
  have hge : ∀ x, a ≤ x → x ≤ b → c ≤ Φ x := by
    intro x hax hxb
    cases le_total x p with
    | inl hxp => exact le_of_lt (lt_of_lt_of_le ha_gt (hinc a x (le_refl a) hax hxp))
    | inr hpx =>
      cases le_total b x with
      | inl hbx =>
        have hxeq : x = b := le_antisymm hxb hbx
        rw [hxeq]; exact hb_ge
      | inr hxb' =>
        by_cases hxeq : x = b
        · rw [hxeq]; exact hb_ge
        · have hlt : x < b := (lt_iff_le_not_le x b).mpr ⟨hxb, fun hbx => hxeq (le_antisymm hxb hbx)⟩
          exact le_of_lt (lt_of_le_of_lt hb_ge (hdec x b hpx hlt (le_refl b)))
  refine ⟨hge, ?_⟩
  intro x hax hxb hxeq_c
  cases le_total x p with
  | inl hxp =>
    have hgt : c < Φ x := lt_of_lt_of_le ha_gt (hinc a x (le_refl a) hax hxp)
    exact absurd hxeq_c (ne_of_gt hgt)
  | inr hpx =>
    by_cases hxeq : x = b
    · exact hxeq
    · have hlt : x < b := (lt_iff_le_not_le x b).mpr ⟨hxb, fun hbx => hxeq (le_antisymm hxb hbx)⟩
      have hgt : c < Φ x := lt_of_le_of_lt hb_ge (hdec x b hpx hlt (le_refl b))
      exact absurd hxeq_c (ne_of_gt hgt)

/-- **Theorem B Step 3 (Exact `sin² Θ_min` Identity)**:
    For `cos² Θ_min = d_j² (1 - d_j² / 4)`, we have `1 - cos² Θ_min = (2 - d_j²)² / 4`. -/
theorem lemma_sin_sq_theta_min (s : K) :
    1 - s * (1 - s / ofNat K 4) = ((ofNat K 2 - s) * (ofNat K 2 - s)) / ofNat K 4 := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt h4pos
  rw [eq_div_iff h4ne]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
  have h2eq : ofNat K 2 + ofNat K 2 = ofNat K 4 := (ofNat_add 2 2).symm
  rw [sub_mul, one_mul', mul_assoc, sub_mul, one_mul', div_mul_cancel h4ne, mul_sub]
  rw [sub_mul, mul_sub, mul_sub, ← h4eq]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h2s : -(ofNat K 2 * s) + -(s * ofNat K 2) = -(ofNat K 4 * s) := by
    rw [mul_comm s (ofNat K 2), ← neg_add, ← right_distrib, h2eq]
  have hac1 : ofNat K 4 + (-(s * ofNat K 4) + s * s) = ofNat K 4 + (-(ofNat K 4 * s) + s * s) := by
    rw [mul_comm s (ofNat K 4)]
  rw [hac1]
  have hac2 : ofNat K 4 + -(ofNat K 2 * s) + (-(s * ofNat K 2) + s * s) =
      ofNat K 4 + ((-(ofNat K 2 * s) + -(s * ofNat K 2)) + s * s) := by ac_rfl
  rw [hac2, h2s]

/-- **Theorem B Step 3 (Exact Left-Endpoint Squared Identity)**:
    For `s = d_j² > 0` and `4 - s > 0`, letting `cos² Θ_min = s * (4 - s) / 4`:
    `s^d / (cos² Θ_min)^(d - 2) = s² * (4 / (4 - s))^(d - 2)`. -/
theorem lemma_left_endpoint_sq_identity (s : K) (hs : s ≠ 0) (h4s : ofNat K 4 - s ≠ 0)
    (d : Nat) (hd : 2 ≤ d) :
    powK s d / powK (s * (ofNat K 4 - s) / ofNat K 4) (d - 2) =
      (s * s) * powK (ofNat K 4 / (ofNat K 4 - s)) (d - 2) := by
  have h4ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have hnum_ne : s * (ofNat K 4 - s) ≠ 0 := mul_ne_zero hs h4s
  have hpow_ne : ∀ (a : K) (k : Nat), a ≠ 0 → powK a k ≠ 0 := by
    intro a k ha
    induction k with
    | zero => exact zero_ne_one.symm
    | succ j ih => exact mul_ne_zero ha ih
  have hden_ne : powK (s * (ofNat K 4 - s) / ofNat K 4) (d - 2) ≠ 0 :=
    hpow_ne _ (d - 2) (by
      intro h0
      have h1 : (s * (ofNat K 4 - s) / ofNat K 4) * ofNat K 4 = 0 * ofNat K 4 :=
        congrArg (· * ofNat K 4) h0
      rw [div_mul_cancel h4ne, zero_mul] at h1
      exact hnum_ne h1)
  rw [div_eq_iff hden_ne]
  have hd_pow : powK s d = (s * s) * powK s (d - 2) := by
    have hd_eq : d = 2 + (d - 2) := by omega
    calc powK s d = powK s (2 + (d - 2)) := congrArg (powK s) hd_eq
      _ = powK s 2 * powK s (d - 2) := powK_add s 2 (d - 2)
      _ = (s * s) * powK s (d - 2) := by rw [powK_two]
  rw [hd_pow, mul_assoc (s * s), ← powK_mul]
  congr 1
  have hprod : (ofNat K 4 / (ofNat K 4 - s)) * (s * (ofNat K 4 - s) / ofNat K 4) = s := by
    rw [div_mul_div _ _ _ _ h4s h4ne]
    have hre : ofNat K 4 * (s * (ofNat K 4 - s)) = s * ((ofNat K 4 - s) * ofNat K 4) := by ac_rfl
    rw [hre, mul_div_cancel (mul_ne_zero h4s h4ne)]
  rw [hprod]

/-- **Theorem B Step 3 (Monotonicity in `s = d_j² ∈ [1, 2]`)**:
    For all `d ≥ 2` and `1 ≤ s ≤ 2`:
    `(4/3)^(d - 2) ≤ s² * (4 / (4 - s))^(d - 2)`. -/
theorem lemma_left_endpoint_ge_four_thirds (s : K) (hs1 : (1 : K) ≤ s) (hs2 : s ≤ ofNat K 2)
    (d : Nat) :
    powK (ofNat K 4 / ofNat K 3) (d - 2) ≤ (s * s) * powK (ofNat K 4 / (ofNat K 4 - s)) (d - 2) := by
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h4ms_pos : (0 : K) < ofNat K 4 - s := by
    have h24 : ofNat K 2 < ofNat K 4 := ofNat_lt_ofNat (by omega)
    exact sub_pos.mpr (lt_of_le_of_lt hs2 h24)
  have h4ms_le3 : ofNat K 4 - s ≤ ofNat K 3 := by
    have h31 : ofNat K 3 + 1 = ofNat K 4 := by
      rw [← ofNat_one, ← ofNat_add]
    have h1 := sub_le_sub_left hs1 (ofNat K 4)
    have h4m1 : ofNat K 4 - 1 = ofNat K 3 := by rw [← h31, add_sub_cancel]
    rwa [h4m1] at h1
  have hfrac_le : ofNat K 4 / ofNat K 3 ≤ ofNat K 4 / (ofNat K 4 - s) := by
    have hden_pos : (0 : K) < ofNat K 3 * (ofNat K 4 - s) := mul_pos h3pos h4ms_pos
    rw [← mul_le_mul_right hden_pos]
    have hl : (ofNat K 4 / ofNat K 3) * (ofNat K 3 * (ofNat K 4 - s)) =
        ofNat K 4 * (ofNat K 4 - s) := by
      rw [← mul_assoc, div_mul_cancel (ne_of_gt h3pos)]
    have hr : (ofNat K 4 / (ofNat K 4 - s)) * (ofNat K 3 * (ofNat K 4 - s)) =
        ofNat K 4 * ofNat K 3 := by
      rw [mul_comm (ofNat K 3) (ofNat K 4 - s), ← mul_assoc, div_mul_cancel (ne_of_gt h4ms_pos)]
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left h4ms_le3 (le_of_lt h4pos)
  have h43_nn : (0 : K) ≤ ofNat K 4 / ofNat K 3 := le_of_lt (div_pos h4pos h3pos)
  have hpow_le : powK (ofNat K 4 / ofNat K 3) (d - 2) ≤
      powK (ofNat K 4 / (ofNat K 4 - s)) (d - 2) :=
    powK_le_powK h43_nn hfrac_le (d - 2)
  have hs_sq_ge1 : (1 : K) ≤ s * s := by
    have h := mul_le_mul hs1 hs1 zero_le_one (le_trans zero_le_one hs1)
    rwa [one_mul'] at h
  have hpow_nn : (0 : K) ≤ powK (ofNat K 4 / (ofNat K 4 - s)) (d - 2) :=
    powK_nonneg (le_of_lt (div_pos h4pos h4ms_pos)) (d - 2)
  have hmul := mul_le_mul_of_nonneg_right hs_sq_ge1 hpow_nn
  rw [one_mul'] at hmul
  exact le_trans hpow_le hmul

/-- **Theorem B Step 3 (Left Endpoint Strictly Exceeds `r_d = 2 κ_{d-1} / κ_d`)**:
    For all `d ≥ 8`, `π > 108/35`, `1 ≤ s ≤ 2`, and any `Φ_left ≥ 0` with
    `Φ_left² ≥ s² * (4 / (4 - s))^(d - 2)`, we have `ballRatio pi d < Φ_left`. -/
theorem theorem_left_endpoint_strictly_above_ratio (pi s Φ_left : K) (d : Nat)
    (hd : 8 ≤ d) (hpi_gt : ofNat K 108 / ofNat K 35 < pi)
    (hs1 : (1 : K) ≤ s) (hs2 : s ≤ ofNat K 2)
    (hΦ_nn : (0 : K) ≤ Φ_left)
    (hΦ_sq : (s * s) * powK (ofNat K 4 / (ofNat K 4 - s)) (d - 2) ≤ Φ_left * Φ_left) :
    ballRatio pi d < Φ_left := by
  have h35_pos : (0 : K) < ofNat K 35 := ofNat_pos (by omega)
  have hpi_pos : (0 : K) < pi := lt_trans (div_pos (ofNat_pos (by omega)) h35_pos) hpi_gt
  have hr_pos : (0 : K) < ballRatio pi d := ballRatio_pos pi hpi_pos d (by omega)
  have hlt_sq : ballRatio pi d * ballRatio pi d < Φ_left * Φ_left :=
    lt_of_lt_of_le
      (theorem_analytic_threshold_all_d_ge_8 pi hpi_gt d hd)
      (le_trans (lemma_left_endpoint_ge_four_thirds s hs1 hs2 d) hΦ_sq)
  apply lt_of_not_ge
  intro hge
  have hge_sq : Φ_left * Φ_left ≤ ballRatio pi d * ballRatio pi d :=
    mul_le_mul hge hge hΦ_nn (le_of_lt hr_pos)
  exact not_le_of_gt hlt_sq hge_sq

/-- **Theorem 3.1 (Theorem B — Near-Neighbor Cap Volume Bound)**:
    Given `m` near-neighbor facets with solid angles `ω j > 0`, `∑ ω j = 1 - α_1`,
    per-facet ratios `Φ j` each bounded below by `r_d = 2 κ_{d-1} / κ_d`, and `κ_d > 0`:
    `α_1 κ_d + ∑ ω_j κ_d Φ_j ≥ α_1 κ_d + 2 (1 - α_1) κ_{d-1}`.
    Equality holds iff `Φ j = r_d` for every facet `j`. -/
theorem theorem_B_near_neighbor_cap_bound {m : Nat}
    (α1 κd κdm1 pi : K) (d : Nat)
    (ω Φ : Fin m → K)
    (hκd_pos : (0 : K) < κd)
    (hratio : ballRatio pi d * κd = ofNat K 2 * κdm1)
    (hω_pos : ∀ j, (0 : K) < ω j)
    (hω_sum : fsum m ω = 1 - α1)
    (hΦ_ge : ∀ j, ballRatio pi d ≤ Φ j) :
    let A1_vol := α1 * κd + fsum m (fun j => ω j * κd * Φ j)
    α1 * κd + ofNat K 2 * (1 - α1) * κdm1 ≤ A1_vol ∧
    (A1_vol = α1 * κd + ofNat K 2 * (1 - α1) * κdm1 ↔ ∀ j, Φ j = ballRatio pi d) := by
  intro A1_vol
  have hterm_le : ∀ j, ω j * κd * ballRatio pi d ≤ ω j * κd * Φ j := by
    intro j
    exact mul_le_mul_of_nonneg_left (hΦ_ge j) (le_of_lt (mul_pos (hω_pos j) hκd_pos))
  have hsum_eq : fsum m (fun j => ω j * κd * ballRatio pi d) =
      ofNat K 2 * (1 - α1) * κdm1 := by
    rw [fsum_mul_right, fsum_mul_right, hω_sum]
    have hac : (1 - α1) * κd * ballRatio pi d = (1 - α1) * (ballRatio pi d * κd) := by ac_rfl
    rw [hac, hratio]; ac_rfl
  have hsum_le : ofNat K 2 * (1 - α1) * κdm1 ≤ fsum m (fun j => ω j * κd * Φ j) := by
    rw [← hsum_eq]
    exact fsum_le_fsum hterm_le
  have hineq : α1 * κd + ofNat K 2 * (1 - α1) * κdm1 ≤ A1_vol :=
    add_le_add_left (α1 * κd) hsum_le
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq j
    have hsum_eq' : fsum m (fun j => ω j * κd * Φ j) =
        fsum m (fun j => ω j * κd * ballRatio pi d) := by
      have h1 : α1 * κd + fsum m (fun j => ω j * κd * Φ j) =
          α1 * κd + ofNat K 2 * (1 - α1) * κdm1 := heq
      rw [add_left_cancel h1, hsum_eq]
    have hpt := fsum_eq_iff_pointwise hterm_le hsum_eq'.symm j
    have hfac_ne : ω j * κd ≠ 0 := ne_of_gt (mul_pos (hω_pos j) hκd_pos)
    have hmul : (ω j * κd) * Φ j = (ω j * κd) * ballRatio pi d := hpt.symm
    have hsub : (ω j * κd) * (Φ j - ballRatio pi d) = 0 := by
      rw [mul_sub, hmul, sub_self]
    rcases mul_eq_zero_iff.mp hsub with h0 | h0
    · exact absurd h0 hfac_ne
    · exact eq_of_sub_eq_zero h0
  · intro hall
    change α1 * κd + fsum m (fun j => ω j * κd * Φ j) = α1 * κd + ofNat K 2 * (1 - α1) * κdm1
    rw [← hsum_eq]
    congr 1
    exact fsum_congr (fun j => by rw [hall j])

end TheoremB

end FejesTothSausageD8
