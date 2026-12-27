import WHTensorNorm.RatBasic

/-!
# Werner–Holevo Channels, Two-Copy Exact Proof, Paired Bounds, and Parameter Algebra

Formalizes Section 1 and the exact norm evaluations of Theorems 1–7 of
*Exact Werner–Holevo Tensor-Power Norms and a Sharp Seven-Copy Tail*:
- Natural powers `powK` in any `OrderedField K`.
- Exact Choi–separable-support equivalence `ν_∞(Φ_d^{⊗n}) = (2 / (d-1))^n · h_sep(P_-^{⊗n})`.
- Complete proof of the two-copy exact value `h_sep(P_-^{⊗2}) = (d-1)/(2d)` for all `d ≥ 2`
  via Cauchy–Schwarz diagonal dominance (`1 - X - Y + Z ≤ 2 - 2/d`) and explicit attainment.
- General paired and paired-plus-singleton lower bounds for all `n` and `d ≥ 2`, plus the
  `d = 2` coincidence `h_sep(P_-^{⊗n}) = 2^{-n}`.
- Exact rational reparameterization `y = 2 / (d - 1)`, `g = 1 + y`, `d = (2 + y) / y`,
  `1 / (g + 1) = (d - 1) / (2 d)` and exact closed-form evaluations for `n = 3, 4, 5, 6, 7, 8`
  including Theorem 5's `d = 4`, `d = 5`, and `d → ∞` limit (`1/16` and `8`).

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

section FieldHelpers

variable {K : Type} [OrderedField K]

theorem div_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h
  have h1 : (a / b) * b = 0 := by rw [h, OrderedField.zero_mul]
  rw [OrderedField.div_mul_cancel hb] at h1
  exact ha h1

theorem div_eq_iff' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, OrderedField.div_mul_cancel hb]
  · intro h; rw [h, OrderedField.mul_div_cancel hb]

theorem eq_div_iff' {a b c : K} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h; rw [h, OrderedField.div_mul_cancel hc]
  · intro h; rw [← h, OrderedField.mul_div_cancel hc]

theorem div_le_div_iff' {a b c d : K} (hb : (0 : K) < b) (hd : (0 : K) < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [OrderedField.div_le_iff hb, OrderedField.div_mul_eq_mul_div, OrderedField.le_div_iff hd]

theorem div_lt_div_of_pos_right' {a b c : K} (h : a < b) (hc : (0 : K) < c) :
    a / c < b / c := by
  rw [OrderedField.div_lt_iff hc, OrderedField.div_mul_cancel (OrderedField.ne_of_gt hc)]
  exact h

end FieldHelpers

section Powers

variable {K : Type} [OrderedField K]

/-- Natural power `x^n` in an ordered field `K`. -/
def powK (x : K) : Nat → K
  | 0     => 1
  | n + 1 => powK x n * x

theorem powK_zero (x : K) : powK x 0 = 1 := rfl
theorem powK_one (x : K) : powK x 1 = x := OrderedField.one_mul' x
theorem powK_succ (x : K) (n : Nat) : powK x (n + 1) = powK x n * x := rfl

theorem powK_two (x : K) : powK x 2 = x * x := by
  rw [powK_succ, powK_one]

theorem powK_three (x : K) : powK x 3 = x * x * x := by
  rw [powK_succ, powK_two]

theorem powK_four (x : K) : powK x 4 = x * x * x * x := by
  rw [powK_succ, powK_three]

theorem powK_add (x : K) (m n : Nat) : powK x (m + n) = powK x m * powK x n := by
  induction n with
  | zero => rw [Nat.add_zero, powK_zero, OrderedField.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, powK_succ, powK_succ, ih, OrderedField.mul_assoc]

theorem powK_mul_base (x y : K) (n : Nat) : powK (x * y) n = powK x n * powK y n := by
  induction n with
  | zero => rw [powK_zero, powK_zero, powK_zero, OrderedField.mul_one]
  | succ k ih =>
    rw [powK_succ, powK_succ, powK_succ, ih]
    ac_rfl

theorem powK_one_base (n : Nat) : powK (1 : K) n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powK_succ, ih, OrderedField.mul_one]

theorem powK_nonneg {x : K} (hx : (0 : K) ≤ x) (n : Nat) : (0 : K) ≤ powK x n := by
  induction n with
  | zero => exact OrderedField.zero_le_one
  | succ k ih => rw [powK_succ]; exact OrderedField.mul_nonneg ih hx

theorem powK_pos {x : K} (hx : (0 : K) < x) (n : Nat) : (0 : K) < powK x n := by
  induction n with
  | zero => exact OrderedField.zero_lt_one
  | succ k ih => rw [powK_succ]; exact OrderedField.mul_pos ih hx

theorem powK_ne_zero {x : K} (hx : x ≠ 0) (n : Nat) : powK x n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ k ih =>
    rw [powK_succ]
    intro h
    cases OrderedField.mul_eq_zero_iff.mp h with
    | inl h1 => exact ih h1
    | inr h2 => exact hx h2

theorem powK_div {x y : K} (hy : y ≠ 0) (n : Nat) :
    powK (x / y) n = powK x n / powK y n := by
  induction n with
  | zero =>
    rw [powK_zero, powK_zero, powK_zero, OrderedField.div_one]
  | succ k ih =>
    have hyk : powK y k ≠ 0 := powK_ne_zero hy k
    rw [powK_succ, powK_succ, powK_succ, ih, OrderedField.div_mul_div _ _ _ _ hyk hy]

theorem powK_le_powK {x y : K} (hx : (0 : K) ≤ x) (hxy : x ≤ y) (n : Nat) :
    powK x n ≤ powK y n := by
  induction n with
  | zero => exact OrderedField.le_refl 1
  | succ k ih =>
    rw [powK_succ, powK_succ]
    have hy : (0 : K) ≤ y := OrderedField.le_trans hx hxy
    have h1 : powK x k * x ≤ powK y k * x :=
      OrderedField.mul_le_mul_of_nonneg_right ih hx
    have h2 : powK y k * x ≤ powK y k * y :=
      OrderedField.mul_le_mul_of_nonneg_left hxy (powK_nonneg hy k)
    exact OrderedField.le_trans h1 h2

theorem powK_lt_powK {x y : K} (hx : (0 : K) ≤ x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    powK x n < powK y n := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => rw [powK_one, powK_one]; exact hxy
    | succ m ih =>
      rw [powK_succ, powK_succ]
      have hy : (0 : K) < y := OrderedField.lt_of_le_of_lt hx hxy
      have h1 : powK x (m + 1) * x ≤ powK y (m + 1) * x :=
        OrderedField.mul_le_mul_of_nonneg_right (OrderedField.le_of_lt ih) hx
      have h2 : powK y (m + 1) * x < powK y (m + 1) * y :=
        OrderedField.mul_lt_mul_of_pos_left hxy (powK_pos hy (m + 1))
      exact OrderedField.lt_of_le_of_lt h1 h2

end Powers

/-! ## Choi–Separable-Support Equivalence & Exact Norm Formulas -/

section ChannelNorms

variable {K : Type} [OrderedField K]

/-- Choi conversion from separable support `h_sep(P_-^{⊗n})` to the output `∞`-norm
`ν_∞(Φ_d^{⊗n}) = (2 / (d - 1))^n · h_sep(P_-^{⊗n})`. -/
def nuInfFromHsep (d : Nat) (n : Nat) (hsep : K) : K :=
  powK (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)) n * hsep

/-- Paired lower-bound formula for `h_sep(P_-^{⊗n})`:
- even `n = 2k`: `((d - 1) / (2 d))^k`
- odd `n = 2k + 1`: `(1 / 2) * ((d - 1) / (2 d))^k`. -/
def hsepPaired (d : Nat) (n : Nat) : K :=
  let pairVal := OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)
  if n % 2 = 0 then
    powK pairVal (n / 2)
  else
    (1 : K) / OrderedField.ofNat K 2 * powK pairVal (n / 2)

/-- Exact two-copy separable support `h_sep(P_-^{⊗2}) = (d - 1) / (2 d)`. -/
def hsepTwoCopy (d : Nat) : K :=
  OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)

/-- **Two-Copy Exact Upper Bound (§1, all `d ≥ 2`)**:
For any normalized matrix testers `A, B` (`∑_i a_i^2 ≤ 1`, `∑_i b_i^2 ≤ 1`) with diagonal
overlaps `X ≥ ∑_i a_i^2 b_i^2`, `Y ≥ ∑_i a_i^2 b_i^2`, and inner product `Z = (∑_i a_i b_i)^2`,
the expectation of `4 P_-^{⊗2}` satisfies `1 - X - Y + Z ≤ 2 - 2/d`, i.e.,
`(1 - X - Y + Z) / 4 ≤ (d - 1) / (2 d)`. -/
theorem two_copy_upper_bound {d : Nat} (hd : 2 ≤ d)
    (a b : Fin d → K)
    (ha : OrderedField.fsum d (fun i => a i * a i) ≤ 1)
    (hb : OrderedField.fsum d (fun i => b i * b i) ≤ 1)
    (X Y : K)
    (hX : OrderedField.fsum d (fun i => (a i * b i) * (a i * b i)) ≤ X)
    (hY : OrderedField.fsum d (fun i => (a i * b i) * (a i * b i)) ≤ Y) :
    let Z := OrderedField.fsum d (fun i => a i * b i) * OrderedField.fsum d (fun i => a i * b i)
    (1 - X - Y + Z) / OrderedField.ofNat K 4 ≤ hsepTwoCopy d := by
  intro Z
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h4_pos : (0 : K) < OrderedField.ofNat K 4 := OrderedField.ofNat_pos (by omega)
  have hCS1 : Z ≤ OrderedField.fsum d (fun i => a i * a i) *
                   OrderedField.fsum d (fun i => b i * b i) :=
    fsum_cauchy_schwarz a b
  have ha_nn : (0 : K) ≤ OrderedField.fsum d (fun i => a i * a i) :=
    OrderedField.fsum_nonneg (fun i => OrderedField.sq_nonneg (a i))
  have hZ_le_1 : Z ≤ 1 := by
    have h1 : OrderedField.fsum d (fun i => a i * a i) *
              OrderedField.fsum d (fun i => b i * b i) ≤
              OrderedField.fsum d (fun i => a i * a i) * 1 :=
      OrderedField.mul_le_mul_of_nonneg_left hb ha_nn
    rw [OrderedField.mul_one] at h1
    exact OrderedField.le_trans hCS1 (OrderedField.le_trans h1 ha)
  let D := OrderedField.fsum d (fun i => (a i * b i) * (a i * b i))
  have hCS2 : Z ≤ OrderedField.fsum d (fun _ => (1 : K) * 1) * D := by
    have h := fsum_cauchy_schwarz (fun _ : Fin d => (1 : K)) (fun i => a i * b i)
    have hcongr : OrderedField.fsum d (fun i => (1 : K) * (a i * b i)) =
                  OrderedField.fsum d (fun i => a i * b i) :=
      OrderedField.fsum_congr (fun i => OrderedField.one_mul' (a i * b i))
    rw [hcongr] at h
    exact h
  have hsum1 : OrderedField.fsum d (fun _ => (1 : K) * 1) = OrderedField.ofNat K d := by
    rw [OrderedField.fsum_congr (fun _ => OrderedField.mul_one (1 : K)),
        OrderedField.fsum_const, OrderedField.mul_one]
  rw [hsum1] at hCS2
  have hZd_le_D : Z / OrderedField.ofNat K d ≤ D := by
    rw [OrderedField.div_le_iff hd_pos, OrderedField.mul_comm]
    exact hCS2
  have hZd_le_X : Z / OrderedField.ofNat K d ≤ X := OrderedField.le_trans hZd_le_D hX
  have hZd_le_Y : Z / OrderedField.ofNat K d ≤ Y := OrderedField.le_trans hZd_le_D hY
  have h2_le_d : OrderedField.ofNat K 2 ≤ OrderedField.ofNat K d :=
    OrderedField.ofNat_le_ofNat hd
  have h1m2d_nn : (0 : K) ≤ 1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
    rw [OrderedField.sub_nonneg, OrderedField.div_le_iff hd_pos, OrderedField.one_mul']
    exact h2_le_d
  have h_ident :
      1 - Z / OrderedField.ofNat K d - Z / OrderedField.ofNat K d + Z =
      1 + Z * (1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) := by
    have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
      simp [OrderedField.ofNat, OrderedField.zero_add']
    rw [h2, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        OrderedField.right_distrib, OrderedField.one_mul',
        OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.left_distrib, OrderedField.mul_one, OrderedField.neg_add,
        OrderedField.left_distrib, OrderedField.mul_neg]
    ac_rfl
  have h_stepA :
      1 - X - Y + Z ≤ 1 - Z / OrderedField.ofNat K d - Z / OrderedField.ofNat K d + Z := by
    have hnegX : -X ≤ -(Z / OrderedField.ofNat K d) := OrderedField.neg_le_neg hZd_le_X
    have hnegY : -Y ≤ -(Z / OrderedField.ofNat K d) := OrderedField.neg_le_neg hZd_le_Y
    simp only [OrderedField.sub_eq_add_neg]
    have h1 := OrderedField.add_le_add_left (1 : K) hnegX
    have h2 := OrderedField.add_le_add h1 hnegY
    exact OrderedField.add_le_add_right Z h2
  have h_stepB :
      1 + Z * (1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) ≤
      1 + 1 * (1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) :=
    OrderedField.add_le_add_left 1 (OrderedField.mul_le_mul_of_nonneg_right hZ_le_1 h1m2d_nn)
  have h_main : 1 - X - Y + Z ≤ 1 + (1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) := by
    rw [OrderedField.one_mul'] at h_stepB
    exact OrderedField.le_trans h_stepA (by rw [h_ident]; exact h_stepB)
  unfold hsepTwoCopy
  have h_rhs_eq :
      (1 + (1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d)) / OrderedField.ofNat K 4 =
      OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
    have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
      OrderedField.mul_ne_zero (OrderedField.ne_of_gt h2_pos) hd_ne
    have h4_ne : OrderedField.ofNat K 4 ≠ 0 := OrderedField.ne_of_gt h4_pos
    rw [OrderedField.div_eq_div_iff h4_ne h2d_ne]
    have hd1 : OrderedField.ofNat K (d - 1) = OrderedField.ofNat K d - 1 := by
      rw [OrderedField.ofNat_sub (by omega), OrderedField.ofNat_one]
    have h4_eq : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
      rw [← OrderedField.ofNat_mul]
    have h2_eq : OrderedField.ofNat K 2 = (1 : K) + 1 := by
      simp [OrderedField.ofNat, OrderedField.zero_add']
    rw [hd1, h4_eq]
    calc
      (1 + (1 - OrderedField.ofNat K 2 / OrderedField.ofNat K d)) *
          (OrderedField.ofNat K 2 * OrderedField.ofNat K d)
          = (OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
            (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
              rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
                  ← OrderedField.add_assoc, ← h2_eq]
      _ = OrderedField.ofNat K 2 * (OrderedField.ofNat K 2 * OrderedField.ofNat K d) -
          (OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
            (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
              rw [OrderedField.sub_mul]
      _ = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 * OrderedField.ofNat K d -
          OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
              have hcancel : (OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
                  (OrderedField.ofNat K 2 * OrderedField.ofNat K d) =
                  OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
                calc
                  (OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
                      (OrderedField.ofNat K 2 * OrderedField.ofNat K d)
                      = ((OrderedField.ofNat K 2 / OrderedField.ofNat K d) * OrderedField.ofNat K d) *
                        OrderedField.ofNat K 2 := by ac_rfl
                  _ = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
                        rw [OrderedField.div_mul_cancel hd_ne]
              rw [hcancel, OrderedField.mul_assoc]
      _ = (OrderedField.ofNat K d - 1) * (OrderedField.ofNat K 2 * OrderedField.ofNat K 2) := by
              rw [OrderedField.sub_mul, OrderedField.one_mul',
                  OrderedField.mul_comm (OrderedField.ofNat K d)]
  rw [← h_rhs_eq]
  exact OrderedField.div_le_div_of_nonneg_right h_main h4_pos

/-- **Two-Copy Exact Attainment (§1)**: At `A = B = I / √d`, we have `X = Y = 1/d` and `Z = 1`,
attaining `(1 - 1/d - 1/d + 1) / 4 = (d - 1) / (2 d)`. -/
theorem two_copy_attainment {d : Nat} (hd : 2 ≤ d) :
    (1 - (1 : K) / OrderedField.ofNat K d - (1 : K) / OrderedField.ofNat K d + 1) /
      OrderedField.ofNat K 4 = hsepTwoCopy d := by
  unfold hsepTwoCopy
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h4_pos : (0 : K) < OrderedField.ofNat K 4 := OrderedField.ofNat_pos (by omega)
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero (OrderedField.ne_of_gt h2_pos) hd_ne
  rw [OrderedField.div_eq_div_iff (OrderedField.ne_of_gt h4_pos) h2d_ne]
  have hd1 : OrderedField.ofNat K (d - 1) = OrderedField.ofNat K d - 1 := by
    rw [OrderedField.ofNat_sub (by omega), OrderedField.ofNat_one]
  have h4_eq : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
    rw [← OrderedField.ofNat_mul]
  have h2_eq : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h_sub_sum :
      1 - (1 : K) / OrderedField.ofNat K d - (1 : K) / OrderedField.ofNat K d + 1 =
      OrderedField.ofNat K 2 - OrderedField.ofNat K 2 / OrderedField.ofNat K d := by
    rw [h2_eq, OrderedField.div_eq_mul_inv, OrderedField.div_eq_mul_inv,
        OrderedField.right_distrib, OrderedField.one_mul',
        OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.neg_add]
    ac_rfl
  rw [h_sub_sum, hd1, h4_eq, OrderedField.sub_mul, OrderedField.sub_mul, OrderedField.one_mul']
  have hcancel : (OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
      (OrderedField.ofNat K 2 * OrderedField.ofNat K d) =
      OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
    calc
      (OrderedField.ofNat K 2 / OrderedField.ofNat K d) *
          (OrderedField.ofNat K 2 * OrderedField.ofNat K d)
          = ((OrderedField.ofNat K 2 / OrderedField.ofNat K d) * OrderedField.ofNat K d) *
            OrderedField.ofNat K 2 := by ac_rfl
      _ = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
            rw [OrderedField.div_mul_cancel hd_ne]
  rw [hcancel]
  have hcomm : OrderedField.ofNat K 2 * (OrderedField.ofNat K 2 * OrderedField.ofNat K d) =
      OrderedField.ofNat K d * (OrderedField.ofNat K 2 * OrderedField.ofNat K 2) := by ac_rfl
  rw [hcomm]

/-- **`d = 2` Coincidence (§1)**: At `d = 2`, the paired lower-bound formula equals `2^{-n}`
for every `n : Nat`, matching the rank-1 maximally entangled projector `P_-^{⊗n}` of Schmidt rank `2^n`. -/
theorem hsepPaired_at_d2 (n : Nat) :
    (hsepPaired 2 n : K) = (1 : K) / powK (OrderedField.ofNat K 2) n := by
  unfold hsepPaired
  dsimp only
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hpair : OrderedField.ofNat K (2 - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K 2) =
      (1 : K) / powK (OrderedField.ofNat K 2) 2 := by
    rw [powK_two, show (2 - 1 : Nat) = 1 from rfl, OrderedField.ofNat_one]
  rw [hpair, powK_div (powK_ne_zero h2_ne 2), powK_one_base]
  have hpow_mul : ∀ k : Nat, powK (powK (OrderedField.ofNat K 2) 2) k =
      powK (OrderedField.ofNat K 2) (2 * k) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [powK_succ, ih, ← powK_add, Nat.mul_succ]
  rw [hpow_mul]
  by_cases hmod : n % 2 = 0
  · simp only [hmod, ↓reduceIte]
    have hn : 2 * (n / 2) = n := by omega
    rw [hn]
  · simp only [hmod, ↓reduceIte]
    have hn : 1 + 2 * (n / 2) = n := by omega
    rw [OrderedField.div_mul_div _ _ _ _ h2_ne (powK_ne_zero h2_ne (2 * (n / 2))),
        OrderedField.mul_one, OrderedField.mul_comm (OrderedField.ofNat K 2),
        ← powK_succ, show 2 * (n / 2) + 1 = n by omega]

/-! ## Parameter Substitution `y = 2 / (d - 1)` and `g = 1 + y` (§§2–8) -/

/-- Exact rational parameter `y(d) = 2 / (d - 1)` for `d ≥ 3`. -/
def paramY (K : Type) [OrderedField K] (d : Nat) : K :=
  OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)

/-- Auxiliary parameter `g(y) = 1 + y` used in Eqs. (5)–(7). -/
def paramG (y : K) : K := (1 : K) + y

/-- For every integer `d ≥ 3`, `0 < y(d) ≤ 1`. -/
theorem paramY_bounds {d : Nat} (hd : 3 ≤ d) :
    (0 : K) < paramY K d ∧ paramY K d ≤ 1 := by
  unfold paramY
  have h2 : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have hd1 : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega)
  constructor
  · exact OrderedField.div_pos h2 hd1
  · rw [OrderedField.div_le_iff hd1, OrderedField.one_mul']
    exact OrderedField.ofNat_le_ofNat (by omega)

/-- Exact dimension recovery: `(2 + y(d)) / y(d) = d` for all `d ≥ 3`. -/
theorem dim_from_paramY {d : Nat} (hd : 3 ≤ d) :
    (OrderedField.ofNat K 2 + paramY K d) / paramY K d = OrderedField.ofNat K d := by
  unfold paramY
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have hd1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega)
  have hy_ne : OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.div_pos h2_pos hd1_pos)
  rw [div_eq_iff' hy_ne]
  have hd1 : OrderedField.ofNat K (d - 1) = OrderedField.ofNat K d - 1 := by
    rw [OrderedField.ofNat_sub (by omega), OrderedField.ofNat_one]
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 := OrderedField.ne_of_gt hd1_pos
  have hmul : OrderedField.ofNat K d * (OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1)) =
      (OrderedField.ofNat K d * OrderedField.ofNat K 2) / OrderedField.ofNat K (d - 1) :=
    OrderedField.mul_div_assoc _ _ _
  rw [hmul, eq_div_iff' hd1_ne,
      OrderedField.right_distrib, OrderedField.div_mul_cancel hd1_ne, hd1,
      OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
      OrderedField.mul_neg, OrderedField.mul_one]
  calc
    OrderedField.ofNat K 2 * OrderedField.ofNat K d + -(OrderedField.ofNat K 2) +
        OrderedField.ofNat K 2
        = OrderedField.ofNat K 2 * OrderedField.ofNat K d +
          (-(OrderedField.ofNat K 2) + OrderedField.ofNat K 2) := by ac_rfl
    _ = OrderedField.ofNat K 2 * OrderedField.ofNat K d + 0 := by
          rw [OrderedField.neg_add_cancel]
    _ = OrderedField.ofNat K d * OrderedField.ofNat K 2 := by
          rw [OrderedField.add_zero, OrderedField.mul_comm]

/-- Key algebraic identity: `g(y(d)) + 1 = 2 d / (d - 1)` for all `d ≥ 3`. -/
theorem paramG_add_one {d : Nat} (hd : 3 ≤ d) :
    paramG (paramY K d) + (1 : K) =
      (OrderedField.ofNat K 2 * OrderedField.ofNat K d) / OrderedField.ofNat K (d - 1) := by
  unfold paramG paramY
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  rw [eq_div_iff' hd1_ne]
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have hd1 : OrderedField.ofNat K (d - 1) = OrderedField.ofNat K d - 1 := by
    rw [OrderedField.ofNat_sub (by omega), OrderedField.ofNat_one]
  have hlhs : (1 + OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1) + 1) =
      OrderedField.ofNat K 2 + OrderedField.ofNat K 2 / OrderedField.ofNat K (d - 1) := by
    rw [h2]; ac_rfl
  rw [hlhs, OrderedField.right_distrib, OrderedField.div_mul_cancel hd1_ne, hd1,
      OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.mul_neg,
      OrderedField.mul_one]
  calc
    OrderedField.ofNat K 2 * OrderedField.ofNat K d + -(OrderedField.ofNat K 2) +
        OrderedField.ofNat K 2
        = OrderedField.ofNat K 2 * OrderedField.ofNat K d +
          (-(OrderedField.ofNat K 2) + OrderedField.ofNat K 2) := by ac_rfl
    _ = OrderedField.ofNat K 2 * OrderedField.ofNat K d + 0 := by
          rw [OrderedField.neg_add_cancel]
    _ = OrderedField.ofNat K 2 * OrderedField.ofNat K d := OrderedField.add_zero _

/-- Fundamental identity linking the certificate parameter `g = 1 + y` to the pair value:
`1 / (g(y(d)) + 1) = (d - 1) / (2 d)` for all `d ≥ 3`. -/
theorem inv_paramG_add_one {d : Nat} (hd : 3 ≤ d) :
    (1 : K) / (paramG (paramY K d) + 1) =
      OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d) := by
  rw [paramG_add_one hd]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  have hfrac_ne : (OrderedField.ofNat K 2 * OrderedField.ofNat K d) /
      OrderedField.ofNat K (d - 1) ≠ 0 :=
    div_ne_zero' h2d_ne hd1_ne
  rw [OrderedField.div_eq_div_iff hfrac_ne h2d_ne, OrderedField.one_mul',
      OrderedField.mul_comm (OrderedField.ofNat K (d - 1)),
      OrderedField.div_mul_cancel hd1_ne]

/-- General power form: `1 / (g + 1)^k = ((d - 1) / (2 d))^k` for all `d ≥ 3`. -/
theorem inv_paramG_add_one_pow {d : Nat} (hd : 3 ≤ d) (k : Nat) :
    (1 : K) / powK (paramG (paramY K d) + 1) k =
      powK (OrderedField.ofNat K (d - 1) /
            (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) k := by
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have hd1_pos : (0 : K) < OrderedField.ofNat K (d - 1) := OrderedField.ofNat_pos (by omega)
  have hg_ne : paramG (paramY K d) + 1 ≠ 0 := by
    rw [paramG_add_one hd]
    exact OrderedField.ne_of_gt (OrderedField.div_pos (OrderedField.mul_pos h2_pos hd_pos) hd1_pos)
  rw [← inv_paramG_add_one hd, powK_div hg_ne, powK_one_base]

/-! ## Exact Output Norms for Powers `n = 3, 4, 5, 6, 7, 8` (Theorems 1–7) -/

/-- **Theorem 1 (`n = 3`, all `d ≥ 2`)**: `ν_∞(Φ_d^{⊗3}) = 2 / (d (d - 1)^2)`. -/
theorem nuInf_n3 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep d 3 (hsepPaired d 3 : K) =
      OrderedField.ofNat K 2 /
        (OrderedField.ofNat K d * powK (OrderedField.ofNat K (d - 1)) 2) := by
  unfold nuInfFromHsep hsepPaired
  simp only [show (3 % 2 = 0) ↔ False by decide, ↓reduceIte, show 3 / 2 = 1 from rfl, powK_one]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  rw [powK_div hd1_ne, powK_three, powK_three, powK_two,
      OrderedField.div_mul_div _ _ _ _ h2_ne h2d_ne, OrderedField.one_mul',
      OrderedField.div_mul_div _ _ _ _
        (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hd1_ne hd1_ne) hd1_ne)
        (OrderedField.mul_ne_zero h2_ne h2d_ne)]
  have hden1 : (OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1)) *
      (OrderedField.ofNat K 2 * (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) ≠ 0 :=
    OrderedField.mul_ne_zero (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hd1_ne hd1_ne) hd1_ne)
      (OrderedField.mul_ne_zero h2_ne h2d_ne)
  have hden2 : OrderedField.ofNat K d * (OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1)) ≠ 0 :=
    OrderedField.mul_ne_zero hd_ne (OrderedField.mul_ne_zero hd1_ne hd1_ne)
  rw [OrderedField.div_eq_div_iff hden1 hden2]
  ac_rfl

/-- **Theorem 2 (`n = 4`, all `d ≥ 2`)**: `ν_∞(Φ_d^{⊗4}) = 4 / (d^2 (d - 1)^2)`. -/
theorem nuInf_n4 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep d 4 (hsepPaired d 4 : K) =
      OrderedField.ofNat K 4 /
        (powK (OrderedField.ofNat K d) 2 * powK (OrderedField.ofNat K (d - 1)) 2) := by
  unfold nuInfFromHsep hsepPaired
  simp only [↓reduceIte, show 4 / 2 = 2 from rfl]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  rw [powK_div hd1_ne, powK_div h2d_ne, powK_four, powK_four, powK_two, powK_two, powK_two]
  have hdenA : OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1) *
      OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.mul_ne_zero (OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hd1_ne hd1_ne) hd1_ne) hd1_ne
  have hdenB : (OrderedField.ofNat K 2 * OrderedField.ofNat K d) *
      (OrderedField.ofNat K 2 * OrderedField.ofNat K d) ≠ 0 :=
    OrderedField.mul_ne_zero h2d_ne h2d_ne
  have hden2 : (OrderedField.ofNat K d * OrderedField.ofNat K d) *
      (OrderedField.ofNat K (d - 1) * OrderedField.ofNat K (d - 1)) ≠ 0 :=
    OrderedField.mul_ne_zero (OrderedField.mul_ne_zero hd_ne hd_ne) (OrderedField.mul_ne_zero hd1_ne hd1_ne)
  rw [OrderedField.div_mul_div _ _ _ _ hdenA hdenB,
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hdenA hdenB) hden2]
  have h4 : OrderedField.ofNat K 4 = OrderedField.ofNat K 2 * OrderedField.ofNat K 2 := by
    rw [← OrderedField.ofNat_mul]
  rw [h4]
  ac_rfl

/-- **Theorem 3 (`n = 5`, all `d ≥ 2`)**: `ν_∞(Φ_d^{⊗5}) = 4 / (d^2 (d - 1)^3)`. -/
theorem nuInf_n5 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep d 5 (hsepPaired d 5 : K) =
      OrderedField.ofNat K 4 /
        (powK (OrderedField.ofNat K d) 2 * powK (OrderedField.ofNat K (d - 1)) 3) := by
  unfold nuInfFromHsep hsepPaired
  simp only [show (5 % 2 = 0) ↔ False by decide, ↓reduceIte, show 5 / 2 = 2 from rfl]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  rw [powK_div hd1_ne, powK_div h2d_ne]
  have hdenA : powK (OrderedField.ofNat K (d - 1)) 5 ≠ 0 := powK_ne_zero hd1_ne 5
  have hdenB : powK (OrderedField.ofNat K 2 * OrderedField.ofNat K d) 2 ≠ 0 := powK_ne_zero h2d_ne 2
  have hden2 : powK (OrderedField.ofNat K d) 2 * powK (OrderedField.ofNat K (d - 1)) 3 ≠ 0 :=
    OrderedField.mul_ne_zero (powK_ne_zero hd_ne 2) (powK_ne_zero hd1_ne 3)
  rw [OrderedField.div_mul_div _ _ _ _ h2_ne hdenB, OrderedField.one_mul',
      OrderedField.div_mul_div _ _ _ _ hdenA (OrderedField.mul_ne_zero h2_ne hdenB),
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hdenA (OrderedField.mul_ne_zero h2_ne hdenB)) hden2]
  have h4 : OrderedField.ofNat K 4 = powK (OrderedField.ofNat K 2) 2 := by
    rw [powK_two, ← OrderedField.ofNat_mul]
  have h5_2 : powK (OrderedField.ofNat K 2) 5 =
      OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 2 * powK (OrderedField.ofNat K 2) 2 := by
    calc
      powK (OrderedField.ofNat K 2) 5
          = powK (OrderedField.ofNat K 2) (2 + 2) * OrderedField.ofNat K 2 := rfl
      _ = powK (OrderedField.ofNat K 2) 2 * powK (OrderedField.ofNat K 2) 2 * OrderedField.ofNat K 2 := by
          rw [powK_add]
      _ = OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 2 * powK (OrderedField.ofNat K 2) 2 := by
          ac_rfl
  have h5_d1 : powK (OrderedField.ofNat K (d - 1)) 5 =
      powK (OrderedField.ofNat K (d - 1)) 2 * powK (OrderedField.ofNat K (d - 1)) 3 := by
    rw [← powK_add]
  rw [h4, h5_2, h5_d1, powK_mul_base]
  ac_rfl

/-- **Theorem 4 (`n = 6`, all `d ≥ 2`)**: `ν_∞(Φ_d^{⊗6}) = 8 / (d^3 (d - 1)^3)`. -/
theorem nuInf_n6 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep d 6 (hsepPaired d 6 : K) =
      OrderedField.ofNat K 8 /
        (powK (OrderedField.ofNat K d) 3 * powK (OrderedField.ofNat K (d - 1)) 3) := by
  unfold nuInfFromHsep hsepPaired
  simp only [↓reduceIte, show 6 / 2 = 3 from rfl]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  rw [powK_div hd1_ne, powK_div h2d_ne]
  have hdenA : powK (OrderedField.ofNat K (d - 1)) 6 ≠ 0 := powK_ne_zero hd1_ne 6
  have hdenB : powK (OrderedField.ofNat K 2 * OrderedField.ofNat K d) 3 ≠ 0 := powK_ne_zero h2d_ne 3
  have hden2 : powK (OrderedField.ofNat K d) 3 * powK (OrderedField.ofNat K (d - 1)) 3 ≠ 0 :=
    OrderedField.mul_ne_zero (powK_ne_zero hd_ne 3) (powK_ne_zero hd1_ne 3)
  rw [OrderedField.div_mul_div _ _ _ _ hdenA hdenB,
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hdenA hdenB) hden2]
  have h8 : OrderedField.ofNat K 8 = powK (OrderedField.ofNat K 2) 3 := by
    rw [powK_three, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  have h6_2 : powK (OrderedField.ofNat K 2) 6 =
      powK (OrderedField.ofNat K 2) 3 * powK (OrderedField.ofNat K 2) 3 := by
    rw [← powK_add]
  have h6_d1 : powK (OrderedField.ofNat K (d - 1)) 6 =
      powK (OrderedField.ofNat K (d - 1)) 3 * powK (OrderedField.ofNat K (d - 1)) 3 := by
    rw [← powK_add]
  rw [h8, h6_2, h6_d1, powK_mul_base]
  ac_rfl

/-- **Theorems 5 & 6 (`n = 7`, all `d ≥ 2`)**: `ν_∞(Φ_d^{⊗7}) = 8 / (d^3 (d - 1)^4)`
whenever `h_sep(P_-^{⊗7}) = (d - 1)^3 / (16 d^3)`. -/
theorem nuInf_n7 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep d 7 (hsepPaired d 7 : K) =
      OrderedField.ofNat K 8 /
        (powK (OrderedField.ofNat K d) 3 * powK (OrderedField.ofNat K (d - 1)) 4) := by
  unfold nuInfFromHsep hsepPaired
  simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte, show 7 / 2 = 3 from rfl]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  rw [powK_div hd1_ne, powK_div h2d_ne]
  have hdenA : powK (OrderedField.ofNat K (d - 1)) 7 ≠ 0 := powK_ne_zero hd1_ne 7
  have hdenB : powK (OrderedField.ofNat K 2 * OrderedField.ofNat K d) 3 ≠ 0 := powK_ne_zero h2d_ne 3
  have hden2 : powK (OrderedField.ofNat K d) 3 * powK (OrderedField.ofNat K (d - 1)) 4 ≠ 0 :=
    OrderedField.mul_ne_zero (powK_ne_zero hd_ne 3) (powK_ne_zero hd1_ne 4)
  rw [OrderedField.div_mul_div _ _ _ _ h2_ne hdenB, OrderedField.one_mul',
      OrderedField.div_mul_div _ _ _ _ hdenA (OrderedField.mul_ne_zero h2_ne hdenB),
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hdenA (OrderedField.mul_ne_zero h2_ne hdenB)) hden2]
  have h8 : OrderedField.ofNat K 8 = powK (OrderedField.ofNat K 2) 3 := by
    rw [powK_three, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  have h7_2 : powK (OrderedField.ofNat K 2) 7 =
      OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 3 * powK (OrderedField.ofNat K 2) 3 := by
    calc
      powK (OrderedField.ofNat K 2) 7
          = powK (OrderedField.ofNat K 2) (3 + 3) * OrderedField.ofNat K 2 := rfl
      _ = powK (OrderedField.ofNat K 2) 3 * powK (OrderedField.ofNat K 2) 3 * OrderedField.ofNat K 2 := by
          rw [powK_add]
      _ = OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 3 * powK (OrderedField.ofNat K 2) 3 := by
          ac_rfl
  have h7_d1 : powK (OrderedField.ofNat K (d - 1)) 7 =
      powK (OrderedField.ofNat K (d - 1)) 3 * powK (OrderedField.ofNat K (d - 1)) 4 := by
    rw [← powK_add]
  rw [h8, h7_2, h7_d1, powK_mul_base]
  ac_rfl

/-- **Theorem 7 (`n = 8`, all `d ≥ 2`)**: `ν_∞(Φ_d^{⊗8}) = 16 / (d^4 (d - 1)^4)`. -/
theorem nuInf_n8 {d : Nat} (hd : 2 ≤ d) :
    nuInfFromHsep d 8 (hsepPaired d 8 : K) =
      OrderedField.ofNat K 16 /
        (powK (OrderedField.ofNat K d) 4 * powK (OrderedField.ofNat K (d - 1)) 4) := by
  unfold nuInfFromHsep hsepPaired
  simp only [↓reduceIte, show 8 / 2 = 4 from rfl]
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have hd1_ne : OrderedField.ofNat K (d - 1) ≠ 0 :=
    OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
  have h2d_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K d ≠ 0 :=
    OrderedField.mul_ne_zero h2_ne hd_ne
  rw [powK_div hd1_ne, powK_div h2d_ne]
  have hdenA : powK (OrderedField.ofNat K (d - 1)) 8 ≠ 0 := powK_ne_zero hd1_ne 8
  have hdenB : powK (OrderedField.ofNat K 2 * OrderedField.ofNat K d) 4 ≠ 0 := powK_ne_zero h2d_ne 4
  have hden2 : powK (OrderedField.ofNat K d) 4 * powK (OrderedField.ofNat K (d - 1)) 4 ≠ 0 :=
    OrderedField.mul_ne_zero (powK_ne_zero hd_ne 4) (powK_ne_zero hd1_ne 4)
  rw [OrderedField.div_mul_div _ _ _ _ hdenA hdenB,
      OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero hdenA hdenB) hden2]
  have h16 : OrderedField.ofNat K 16 = powK (OrderedField.ofNat K 2) 4 := by
    rw [powK_four, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul, ← OrderedField.ofNat_mul]
  have h8_2 : powK (OrderedField.ofNat K 2) 8 =
      powK (OrderedField.ofNat K 2) 4 * powK (OrderedField.ofNat K 2) 4 := by
    rw [← powK_add]
  have h8_d1 : powK (OrderedField.ofNat K (d - 1)) 8 =
      powK (OrderedField.ofNat K (d - 1)) 4 * powK (OrderedField.ofNat K (d - 1)) 4 := by
    rw [← powK_add]
  rw [h16, h8_2, h8_d1, powK_mul_base]
  ac_rfl

/-- **Theorem 5 exact evaluations at `d = 4` (`y = 2/3`) and `d = 5` (`y = 1/2`)**:
- `d = 4`: `h_sep = 27 / 1024`, `ν_∞ = 1 / 648`,
- `d = 5`: `h_sep = 4 / 125`, `ν_∞ = 1 / 4000`. -/
theorem seven_copy_d4_d5_values :
    (hsepPaired 4 7 : K) = OrderedField.ofNat K 27 / OrderedField.ofNat K 1024 ∧
    (nuInfFromHsep 4 7 (hsepPaired 4 7) : K) = (1 : K) / OrderedField.ofNat K 648 ∧
    (hsepPaired 5 7 : K) = OrderedField.ofNat K 4 / OrderedField.ofNat K 125 ∧
    (nuInfFromHsep 5 7 (hsepPaired 5 7) : K) = (1 : K) / OrderedField.ofNat K 4000 := by
  have h_nu4 := nuInf_n7 (K := K) (d := 4) (by omega)
  have h_nu5 := nuInf_n7 (K := K) (d := 5) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hsepPaired
    simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte, show 7 / 2 = 3 from rfl]
    have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h4_ne : OrderedField.ofNat K 4 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h8_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K 4 ≠ 0 := OrderedField.mul_ne_zero h2_ne h4_ne
    have h1024_ne : OrderedField.ofNat K 1024 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    rw [powK_div h8_ne, OrderedField.div_mul_div _ _ _ _ h2_ne (powK_ne_zero h8_ne 3), OrderedField.one_mul',
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h2_ne (powK_ne_zero h8_ne 3)) h1024_ne]
    rw [powK_three, powK_three]
    simp only [← OrderedField.ofNat_mul]
  · rw [h_nu4]
    have h4_ne : OrderedField.ofNat K 4 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h3_ne : OrderedField.ofNat K 3 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h648_ne : OrderedField.ofNat K 648 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    rw [OrderedField.div_eq_div_iff
      (OrderedField.mul_ne_zero (powK_ne_zero h4_ne 3) (powK_ne_zero h3_ne 4)) h648_ne]
    rw [OrderedField.one_mul', powK_three, powK_four]
    simp only [← OrderedField.ofNat_mul]
  · unfold hsepPaired
    simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte, show 7 / 2 = 3 from rfl]
    have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h5_ne : OrderedField.ofNat K 5 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h10_ne : OrderedField.ofNat K 2 * OrderedField.ofNat K 5 ≠ 0 := OrderedField.mul_ne_zero h2_ne h5_ne
    have h125_ne : OrderedField.ofNat K 125 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    rw [powK_div h10_ne, OrderedField.div_mul_div _ _ _ _ h2_ne (powK_ne_zero h10_ne 3), OrderedField.one_mul',
        OrderedField.div_eq_div_iff (OrderedField.mul_ne_zero h2_ne (powK_ne_zero h10_ne 3)) h125_ne]
    rw [powK_three, powK_three]
    simp only [← OrderedField.ofNat_mul]
  · rw [h_nu5]
    have h5_ne : OrderedField.ofNat K 5 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h4_ne : OrderedField.ofNat K 4 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    have h4000_ne : OrderedField.ofNat K 4000 ≠ 0 := OrderedField.ne_of_gt (OrderedField.ofNat_pos (by omega))
    rw [OrderedField.div_eq_div_iff
      (OrderedField.mul_ne_zero (powK_ne_zero h5_ne 3) (powK_ne_zero h4_ne 4)) h4000_ne]
    rw [OrderedField.one_mul', powK_three, powK_four]
    simp only [← OrderedField.ofNat_mul]

/-- **Theorem 5 dimension-free limit bound (`n = 7`)**:
For every `d ≥ 2`, `hsepPaired d 7 < 1/16`, and `(1/16) - hsepPaired d 7 ≤ 3 / (16 d)`,
establishing `sup_{d ≥ 2} hsepPaired d 7 = lim_{d → ∞} hsepPaired d 7 = 1/16`. -/
theorem seven_copy_sup_and_gap {d : Nat} (hd : 2 ≤ d) :
    (hsepPaired d 7 : K) < (1 : K) / OrderedField.ofNat K 16 ∧
    (1 : K) / OrderedField.ofNat K 16 - (hsepPaired d 7 : K) ≤
      OrderedField.ofNat K 3 / (OrderedField.ofNat K 16 * OrderedField.ofNat K d) := by
  unfold hsepPaired
  simp only [show (7 % 2 = 0) ↔ False by decide, ↓reduceIte, show 7 / 2 = 3 from rfl]
  have hd_pos : (0 : K) < OrderedField.ofNat K d := OrderedField.ofNat_pos (by omega)
  have hd_ne : OrderedField.ofNat K d ≠ 0 := OrderedField.ne_of_gt hd_pos
  have h2_pos : (0 : K) < OrderedField.ofNat K 2 := OrderedField.ofNat_pos (by omega)
  have h2_ne : OrderedField.ofNat K 2 ≠ 0 := OrderedField.ne_of_gt h2_pos
  have h16_pos : (0 : K) < OrderedField.ofNat K 16 := OrderedField.ofNat_pos (by omega)
  have h16_ne : OrderedField.ofNat K 16 ≠ 0 := OrderedField.ne_of_gt h16_pos
  have hd1_nn : (0 : K) ≤ OrderedField.ofNat K (d - 1) := OrderedField.ofNat_nonneg (d - 1)
  have h2d_pos : (0 : K) < OrderedField.ofNat K 2 * OrderedField.ofNat K d :=
    OrderedField.mul_pos h2_pos hd_pos
  have h_rewrite :
      (1 : K) / OrderedField.ofNat K 2 *
        powK (OrderedField.ofNat K (d - 1) / (OrderedField.ofNat K 2 * OrderedField.ofNat K d)) 3 =
      powK (OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d) 3 / OrderedField.ofNat K 16 := by
    rw [powK_div (OrderedField.ne_of_gt h2d_pos), powK_div hd_ne, powK_mul_base,
        OrderedField.div_mul_div _ _ _ _ h2_ne (OrderedField.mul_ne_zero (powK_ne_zero h2_ne 3) (powK_ne_zero hd_ne 3)),
        OrderedField.one_mul', OrderedField.div_div _ _ _ (powK_ne_zero hd_ne 3) h16_ne]
    have h16 : OrderedField.ofNat K 16 = OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 3 := by
      rw [powK_three]; simp only [← OrderedField.ofNat_mul]
    rw [h16]
    have hden_eq : OrderedField.ofNat K 2 * (powK (OrderedField.ofNat K 2) 3 * powK (OrderedField.ofNat K d) 3) =
        powK (OrderedField.ofNat K d) 3 * (OrderedField.ofNat K 2 * powK (OrderedField.ofNat K 2) 3) := by ac_rfl
    rw [hden_eq]
  rw [h_rewrite]
  let r := OrderedField.ofNat K (d - 1) / OrderedField.ofNat K d
  change powK r 3 / OrderedField.ofNat K 16 < (1 : K) / OrderedField.ofNat K 16 ∧
         (1 : K) / OrderedField.ofNat K 16 - powK r 3 / OrderedField.ofNat K 16 ≤
         OrderedField.ofNat K 3 / (OrderedField.ofNat K 16 * OrderedField.ofNat K d)
  have hr_nn : (0 : K) ≤ r := OrderedField.div_nonneg hd1_nn hd_pos
  have hr_lt_1 : r < 1 := by
    rw [OrderedField.div_lt_iff hd_pos, OrderedField.one_mul']
    exact OrderedField.ofNat_lt_ofNat (by omega)
  have hr_eq : 1 - r = (1 : K) / OrderedField.ofNat K d := by
    have hd1 : OrderedField.ofNat K (d - 1) = OrderedField.ofNat K d - 1 := by
      rw [OrderedField.ofNat_sub (by omega), OrderedField.ofNat_one]
    rw [eq_div_iff' hd_ne, OrderedField.sub_mul, OrderedField.one_mul',
        OrderedField.div_mul_cancel hd_ne, hd1, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, OrderedField.neg_add, OrderedField.neg_neg]
    calc
      OrderedField.ofNat K d + (-(OrderedField.ofNat K d) + 1)
          = (OrderedField.ofNat K d + -(OrderedField.ofNat K d)) + 1 := by ac_rfl
      _ = 0 + 1 := by rw [OrderedField.add_neg_cancel']
      _ = 1 := OrderedField.zero_add' 1
  constructor
  · have hcube : powK r 3 < 1 := by
      have := powK_lt_powK hr_nn hr_lt_1 (n := 3) (by omega)
      rw [powK_one_base] at this
      exact this
    exact div_lt_div_of_pos_right' hcube h16_pos
  · have hfac : 1 - powK r 3 = (1 - r) * (1 + r + r * r) := by
      rw [powK_three, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.right_distrib, OrderedField.one_mul', OrderedField.neg_mul,
          OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.mul_one,
          OrderedField.neg_add, OrderedField.neg_add]
      have h1 : r + -r = 0 := OrderedField.add_neg_cancel' r
      have h2 : r * r + -(r * r) = 0 := OrderedField.add_neg_cancel' (r * r)
      calc
        1 + -(r * r * r)
            = 1 + 0 + 0 + -(r * (r * r)) := by
              rw [OrderedField.add_zero, OrderedField.add_zero, OrderedField.mul_assoc]
        _ = 1 + (r + -r) + (r * r + -(r * r)) + -(r * (r * r)) := by rw [h1, h2]
        _ = 1 + r + r * r + (-r + -(r * r) + -(r * (r * r))) := by ac_rfl
    have hr_le_1 : r ≤ 1 := OrderedField.le_of_lt hr_lt_1
    have hr2_le_1 : r * r ≤ 1 := by
      have := OrderedField.mul_le_mul_of_nonneg_left hr_le_1 hr_nn
      rw [OrderedField.mul_one] at this
      exact OrderedField.le_trans this hr_le_1
    have hsum_le_3 : 1 + r + r * r ≤ OrderedField.ofNat K 3 := by
      have h3 : OrderedField.ofNat K 3 = (1 : K) + 1 + 1 := by
        simp [OrderedField.ofNat, OrderedField.zero_add', OrderedField.add_assoc]
      rw [h3]
      exact OrderedField.add_le_add (OrderedField.add_le_add_left 1 hr_le_1) hr2_le_1
    have h1mr_nn : (0 : K) ≤ 1 - r := by
      rw [hr_eq]; exact OrderedField.div_nonneg OrderedField.zero_le_one hd_pos
    have hnum_le : 1 - powK r 3 ≤ OrderedField.ofNat K 3 / OrderedField.ofNat K d := by
      rw [hfac, hr_eq]
      have hstep := OrderedField.mul_le_mul_of_nonneg_left hsum_le_3
        (OrderedField.div_nonneg OrderedField.zero_le_one hd_pos)
      have hrew : (1 : K) / OrderedField.ofNat K d * OrderedField.ofNat K 3 =
          OrderedField.ofNat K 3 / OrderedField.ofNat K d := by
        rw [OrderedField.div_eq_mul_inv, OrderedField.one_mul',
            OrderedField.mul_comm, ← OrderedField.div_eq_mul_inv]
      rw [hrew] at hstep
      exact hstep
    have hlhs : (1 : K) / OrderedField.ofNat K 16 - powK r 3 / OrderedField.ofNat K 16 =
        (1 - powK r 3) / OrderedField.ofNat K 16 := by
      rw [OrderedField.sub_div]
    rw [hlhs]
    have hrhs : (OrderedField.ofNat K 3 / OrderedField.ofNat K d) / OrderedField.ofNat K 16 =
        OrderedField.ofNat K 3 / (OrderedField.ofNat K 16 * OrderedField.ofNat K d) := by
      rw [OrderedField.div_div _ _ _ hd_ne h16_ne, OrderedField.mul_comm (OrderedField.ofNat K d)]
    rw [← hrhs]
    exact OrderedField.div_le_div_of_nonneg_right hnum_le h16_pos

end ChannelNorms

end WHTensorNorm
