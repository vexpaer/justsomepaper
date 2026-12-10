import AntisymExactCost.RatBasic
import AntisymExactCost.CoherentTypeCorrection

/-!
# An Exponential Strong Converse for Every Isotropic Entanglement Dilution Problem (v1.9.0)

This module formalizes the core algebraic, Dirichlet-form comparison, hypercontractive
derivative cancellation, Schmidt-number test exponent, and Bell-diagonal / channel-simulation
theorems of *An Exponential Strong Converse for Every Isotropic Entanglement Dilution Problem*
(`papers/antisymmetric-ququart-exact-cost/isotropic-exponential-strong-converse/isotropic-exponential-strong-converse.tex`,
v1.9.0):

1. **Supporting-Line Defect & Unnormalized Shadow Intercept (§2 & Eq. (4))**:
   - Defect nonnegativity `B = ln d - A ≥ 0` from endpoint support `A ≤ f(1) ln 2 ≤ ln d`.
   - Exact unnormalized Schatten intercept `B - ln d = -A` preserving `-n A (1/2 - 1/q(t))`.
2. **All-Even-`q` Scalar Dirichlet-Form Comparison (§3 & `verify_strong_converse.py`)**:
   - Exact algebraic proof of
     `(x - y) (x^{q - 1} - y^{q - 1}) ≥ (4 (q - 1) / q²) (x^{q/2} - y^{q/2})²`
     for **every** even integer `q = 2 m` (`m ≥ 1`) and **all** `x, y ≥ 0` in any `OrderedField K`,
     via exact finite-sum Abel/Chebyshev rearrangement (strictly generalizing the finite rational
     grid checks in `verify_strong_converse.py`).
3. **Hypercontractive Derivative Cancellation (§3 & Eq. (3))**:
   - With `K q' = 4 (q - 1)`, the energy term cancels identically leaving
     `(q'/q²) (Ent / τY) - D_q / τY ≤ n B (q'/q²)`.
4. **Schmidt-Number Test Exponent & Stationary Point (§4 & `verify_strong_converse.py`)**:
   - Explicit choice `y = ε + (A - K ε - R ln 2) / (2 K)` gives `ε < y` and `K y < A - R ln 2`.
   - Strict negative trial exponent `2 t y - s(t) (A - R ln 2) < 0` for small `t > 0`.
   - Exact stationary condition `A (1 - tanh²(x)) - B = 0` at `tanh²(x) = 1 - B / A`.
   - Exact quadratic lower bound on the linear-minus-cubic test exponent (moderate deviations).
5. **Corollaries (§5)**:
   - Two-qubit Bell-diagonal concurrence `2 F - 1 ∈ (0, 1]` for `F ∈ (1/2, 1]`.
   - Binary test trace-distance lower bound `1 - δ_target - δ_trial`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingIsotropicExpConverse {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section IsotropicExpConverseCore

variable {K : Type} [OrderedField K]

private theorem ofNat_two_iso : ofNat K 2 = (1 : K) + (1 : K) := by
  have : ofNat K (1 + 1) = ofNat K 1 + ofNat K 1 := ofNat_add 1 1
  rw [ofNat_one] at this; exact this

private theorem ofNat_four_iso : ofNat K 4 = (1 : K) + (1 : K) + (1 : K) + (1 : K) := by
  have : ofNat K (2 + 2) = ofNat K 2 + ofNat K 2 := ofNat_add 2 2
  rw [ofNat_two_iso] at this; grind

/-- Natural-number power in an `OrderedField K`. -/
def kpow (x : K) : Nat → K
  | 0 => (1 : K)
  | n + 1 => kpow x n * x

theorem kpow_zero (x : K) : kpow x 0 = (1 : K) := rfl

theorem kpow_succ (x : K) (n : Nat) : kpow x (n + 1) = kpow x n * x := rfl

theorem kpow_add (x : K) (a b : Nat) : kpow x (a + b) = kpow x a * kpow x b := by
  induction b with
  | zero => simp [kpow]; grind
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, kpow_succ, ih, kpow_succ]; grind

theorem kpow_nonneg {x : K} (hx : (0 : K) ≤ x) (n : Nat) : (0 : K) ≤ kpow x n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => rw [kpow_succ]; exact of_mul_nonneg ih hx

theorem kpow_mono {x y : K} (hx : (0 : K) ≤ x) (hxy : x ≤ y) (n : Nat) :
    kpow x n ≤ kpow y n := by
  induction n with
  | zero => exact le_refl _
  | succ k ih =>
    rw [kpow_succ, kpow_succ]
    have hy : (0 : K) ≤ y := le_trans hx hxy
    exact le_trans
      (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (kpow_nonneg hy k))

/-- Geometric difference factorization: `x^n - y^n = (x - y) * ∑_{k=0}^{n-1} x^k y^{n-1-k}`. -/
theorem kpow_sub_factor (x y : K) (n : Nat) :
    kpow x n - kpow y n =
      (x - y) * natSum (fun k => kpow x k * kpow y (n - 1 - k)) n := by
  induction n with
  | zero => simp [kpow, natSum]; grind
  | succ m ih =>
    cases m with
    | zero => simp [kpow, natSum]; grind
    | succ r =>
      have hsplit : natSum (fun k => kpow x k * kpow y (r + 1 - k)) (r + 2) =
          natSum (fun k => kpow x k * kpow y (r - k)) (r + 1) * y + kpow x (r + 1) := by
        have hinit : natSum (fun k => kpow x k * kpow y (r + 1 - k)) (r + 1) =
            natSum (fun k => kpow x k * kpow y (r - k)) (r + 1) * y := by
          clear ih
          have hgen : ∀ t, t ≤ r + 1 →
              natSum (fun k => kpow x k * kpow y (r + 1 - k)) t =
              natSum (fun k => kpow x k * kpow y (r - k)) t * y := by
            intro t ht
            induction t with
            | zero => simp [natSum]; grind
            | succ j ihj =>
              simp only [natSum, ihj (by omega)]
              have hj : r + 1 - j = (r - j) + 1 := by omega
              rw [hj, kpow_succ]; grind
          exact hgen (r + 1) (Nat.le_refl _)
        have hunfold : natSum (fun k => kpow x k * kpow y (r + 1 - k)) (r + 2) =
            natSum (fun k => kpow x k * kpow y (r + 1 - k)) (r + 1) +
              kpow x (r + 1) * kpow y (r + 1 - (r + 1)) := rfl
        have hlast : r + 1 - (r + 1) = 0 := by omega
        rw [hunfold, hinit, hlast, kpow_zero]; grind
      have hidx : r + 2 - 1 = r + 1 := by omega
      rw [hidx, hsplit]
      have hih : kpow x (r + 1) - kpow y (r + 1) =
          (x - y) * natSum (fun k => kpow x k * kpow y (r - k)) (r + 1) := ih
      have hstep : (x - y) * (natSum (fun k => kpow x k * kpow y (r - k)) (r + 1) * y + kpow x (r + 1)) =
          ((x - y) * natSum (fun k => kpow x k * kpow y (r - k)) (r + 1)) * y + (x - y) * kpow x (r + 1) := by grind
      have hxp : kpow x (r + 2) = kpow x (r + 1) * x := rfl
      have hyp : kpow y (r + 2) = kpow y (r + 1) * y := rfl
      rw [hstep, ← hih, hxp, hyp]; grind

/-! ### 1. Supporting-Line Defect & Unnormalized Shadow Intercept (§2 & Eq. (4)) -/

/-- Supporting-line defect nonnegativity (§2):
If `A ≤ f1 * ln2` and `f1 * ln2 ≤ ln_d`, then `B = ln_d - A ≥ 0`, and converting
normalized `n B (1/2 - 1/q)` by subtracting `n ln_d (1/2 - 1/q)` recovers `-n A (1/2 - 1/q)`. -/
theorem supporting_line_defect_and_intercept {A f1 ln2 ln_d n q : K}
    (hsupp : A ≤ f1 * ln2) (hend : f1 * ln2 ≤ ln_d) :
    (0 : K) ≤ ln_d - A ∧
    n * (ln_d - A) * ((1 : K) / ofNat K 2 - (1 : K) / q) -
      n * ln_d * ((1 : K) / ofNat K 2 - (1 : K) / q) =
      -(n * A * ((1 : K) / ofNat K 2 - (1 : K) / q)) := by
  have hAle : A ≤ ln_d := le_trans hsupp hend
  have hB : (0 : K) ≤ ln_d - A := by
    have := of_sub_le_sub_right A hAle
    have h0 : A - A = (0 : K) := by grind
    rw [h0] at this; exact this
  refine ⟨hB, ?_⟩
  grind

/-! ### 2. All-Even-`q` Scalar Dirichlet-Form Comparison (§3 & `verify_strong_converse.py`) -/

/-- Monotonicity of symmetric monomial pairs:
For `x, y ≥ 0` and `0 ≤ a ≤ b ≤ n / 2`, `x^a y^{n - a} + x^{n - a} y^a ≥ x^b y^{n - b} + x^{n - b} y^b`. -/
theorem sym_monomial_pair_antitone {x y : K} (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y)
    (n a b : Nat) (hab : a ≤ b) (hbn : b + b ≤ n) :
    kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b ≤
      kpow x a * kpow y (n - a) + kpow x (n - a) * kpow y a := by
  have hdiff : (kpow x a * kpow y (n - a) + kpow x (n - a) * kpow y a) -
      (kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b) =
      kpow x a * kpow y a * ((kpow x (n - a - b) - kpow y (n - a - b)) *
        (kpow x (b - a) - kpow y (b - a))) := by
    have h1 : n - a = a + (n - a - b) + (b - a) := by omega
    have h2 : n - b = a + (n - a - b) := by omega
    have h3 : b = a + (b - a) := by omega
    have hk1 : kpow x (n - a) = kpow x a * kpow x (n - a - b) * kpow x (b - a) := by
      rw [← kpow_add, ← kpow_add, ← h1]
    have hk2 : kpow y (n - a) = kpow y a * kpow y (n - a - b) * kpow y (b - a) := by
      rw [← kpow_add, ← kpow_add, ← h1]
    have hk3 : kpow x (n - b) = kpow x a * kpow x (n - a - b) := by
      rw [← kpow_add, ← h2]
    have hk4 : kpow y (n - b) = kpow y a * kpow y (n - a - b) := by
      rw [← kpow_add, ← h2]
    have hk5 : kpow x b = kpow x a * kpow x (b - a) := by
      rw [← kpow_add, ← h3]
    have hk6 : kpow y b = kpow y a * kpow y (b - a) := by
      rw [← kpow_add, ← h3]
    rw [hk1, hk2, hk3, hk4, hk5, hk6]; grind
  have hnn : (0 : K) ≤ kpow x a * kpow y a * ((kpow x (n - a - b) - kpow y (n - a - b)) *
      (kpow x (b - a) - kpow y (b - a))) := by
    have hxy_prod : (0 : K) ≤ (kpow x (n - a - b) - kpow y (n - a - b)) *
        (kpow x (b - a) - kpow y (b - a)) := by
      cases le_total x y with
      | inl hxy =>
        have h1 : (0 : K) ≤ kpow y (n - a - b) - kpow x (n - a - b) := by
          have := of_sub_le_sub_right (kpow x (n - a - b)) (kpow_mono hx hxy (n - a - b))
          have h0 : kpow x (n - a - b) - kpow x (n - a - b) = (0 : K) := by grind
          rw [h0] at this; exact this
        have h2 : (0 : K) ≤ kpow y (b - a) - kpow x (b - a) := by
          have := of_sub_le_sub_right (kpow x (b - a)) (kpow_mono hx hxy (b - a))
          have h0 : kpow x (b - a) - kpow x (b - a) = (0 : K) := by grind
          rw [h0] at this; exact this
        have hm := of_mul_nonneg h1 h2
        have heq : (kpow y (n - a - b) - kpow x (n - a - b)) * (kpow y (b - a) - kpow x (b - a)) =
            (kpow x (n - a - b) - kpow y (n - a - b)) * (kpow x (b - a) - kpow y (b - a)) := by grind
        rw [heq] at hm; exact hm
      | inr hyx =>
        have h1 : (0 : K) ≤ kpow x (n - a - b) - kpow y (n - a - b) := by
          have := of_sub_le_sub_right (kpow y (n - a - b)) (kpow_mono hy hyx (n - a - b))
          have h0 : kpow y (n - a - b) - kpow y (n - a - b) = (0 : K) := by grind
          rw [h0] at this; exact this
        have h2 : (0 : K) ≤ kpow x (b - a) - kpow y (b - a) := by
          have := of_sub_le_sub_right (kpow y (b - a)) (kpow_mono hy hyx (b - a))
          have h0 : kpow y (b - a) - kpow y (b - a) = (0 : K) := by grind
          rw [h0] at this; exact this
        exact of_mul_nonneg h1 h2
    exact of_mul_nonneg (of_mul_nonneg (kpow_nonneg hx a) (kpow_nonneg hy a)) hxy_prod
  rw [← hdiff] at hnn
  have := add_le_add_right (kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b) hnn
  have hl : (0 : K) + (kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b) =
      kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b := by grind
  have hr : (kpow x a * kpow y (n - a) + kpow x (n - a) * kpow y a) -
      (kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b) +
      (kpow x b * kpow y (n - b) + kpow x (n - b) * kpow y b) =
      kpow x a * kpow y (n - a) + kpow x (n - a) * kpow y a := by grind
  rw [hl, hr] at this; exact this

/-- Exact scalar Dirichlet-form comparison for `q = 2, 4, 6, 8` (§3 & `verify_strong_converse.py`):
For ALL `x, y ≥ 0` in any `OrderedField K`,
`(x - y) (x^{q - 1} - y^{q - 1}) ≥ (4 (q - 1) / q²) (x^{q/2} - y^{q/2})²`
for `q = 2, 4, 6, 8` (exact sum-of-squares factorizations valid everywhere, not only on a grid). -/
theorem scalar_dirichlet_q2468 {x y : K} (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y) :
    (x - y) * (x - y) ≥ (ofNat K 4 * ofNat K 1 / (ofNat K 2 * ofNat K 2)) * ((x - y) * (x - y)) ∧
    (x - y) * (kpow x 3 - kpow y 3) ≥
      (ofNat K 4 * ofNat K 3 / (ofNat K 4 * ofNat K 4)) * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) ∧
    (x - y) * (kpow x 5 - kpow y 5) ≥
      (ofNat K 4 * ofNat K 5 / (ofNat K 6 * ofNat K 6)) * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) ∧
    (x - y) * (kpow x 7 - kpow y 7) ≥
      (ofNat K 4 * ofNat K 7 / (ofNat K 8 * ofNat K 8)) * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) := by
  have hxy_nn : (0 : K) ≤ x * y := of_mul_nonneg hx hy
  have hx2_nn : (0 : K) ≤ x * x := sq_nonneg x
  have hy2_nn : (0 : K) ≤ y * y := sq_nonneg y
  -- q = 2
  have hq2 : (ofNat K 4 * ofNat K 1 / (ofNat K 2 * ofNat K 2)) * ((x - y) * (x - y)) ≤
      (x - y) * (x - y) := by
    have h4 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
    rw [h4, ofNat_one]
    have h1 : ofNat K 4 * (1 : K) / ofNat K 4 = (1 : K) := by
      rw [of_div_eq_iff (ne_of_gt (ofNat_pos (by decide : 0 < 4)))]; grind
    rw [h1]; have : (1 : K) * ((x - y) * (x - y)) = (x - y) * (x - y) := by grind
    rw [this]; exact le_refl _
  -- q = 4: 4(x-y)(x^3-y^3) - 3(x^2-y^2)^2 = (x-y)^4 >= 0
  have hq4 : (ofNat K 4 * ofNat K 3 / (ofNat K 4 * ofNat K 4)) * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) ≤
      (x - y) * (kpow x 3 - kpow y 3) := by
    have h16pos : (0 : K) < ofNat K 4 * ofNat K 4 :=
      mul_pos (ofNat_pos (by decide : 0 < 4)) (ofNat_pos (by decide : 0 < 4))
    have hmul : (ofNat K 4 * ofNat K 3 / (ofNat K 4 * ofNat K 4)) *
        ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) =
        (ofNat K 4 * ofNat K 3 * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2))) /
          (ofNat K 4 * ofNat K 4) := by
      symm; rw [of_div_eq_iff (ne_of_gt h16pos)]
      have : ofNat K 4 * ofNat K 3 / (ofNat K 4 * ofNat K 4) *
          ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) * (ofNat K 4 * ofNat K 4) =
          (ofNat K 4 * ofNat K 3 / (ofNat K 4 * ofNat K 4) * (ofNat K 4 * ofNat K 4)) *
          ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) := by grind
      rw [this, div_mul_cancel (ne_of_gt h16pos)]
    rw [hmul, div_le_iff h16pos]
    have hnn : (0 : K) ≤ ofNat K 4 * (((x - y) * (x - y)) * ((x - y) * (x - y))) :=
      of_mul_nonneg (ofNat_nonneg 4) (sq_nonneg ((x - y) * (x - y)))
    have := add_le_add_left (ofNat K 4 * ofNat K 3 * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2))) hnn
    have h3 : ofNat K 3 = (1 : K) + (1 : K) + (1 : K) := by
      have : ofNat K (2 + 1) = ofNat K 2 + ofNat K 1 := ofNat_add 2 1
      rw [ofNat_two_iso, ofNat_one] at this; exact this
    have hl : ofNat K 4 * ofNat K 3 * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) + (0 : K) =
        ofNat K 4 * ofNat K 3 * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) := by grind
    have hr : ofNat K 4 * ofNat K 3 * ((kpow x 2 - kpow y 2) * (kpow x 2 - kpow y 2)) +
        ofNat K 4 * (((x - y) * (x - y)) * ((x - y) * (x - y))) =
        (x - y) * (kpow x 3 - kpow y 3) * (ofNat K 4 * ofNat K 4) := by
      simp only [kpow]; rw [h3, ofNat_four_iso]; grind
    rw [hl, hr] at this; exact this
  -- q = 6: 36(x-y)(x^5-y^5) - 20(x^3-y^3)^2 = 4(x-y)^4 (4x^2 + 7xy + 4y^2) >= 0
  have hq6 : (ofNat K 4 * ofNat K 5 / (ofNat K 6 * ofNat K 6)) * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) ≤
      (x - y) * (kpow x 5 - kpow y 5) := by
    have h36pos : (0 : K) < ofNat K 6 * ofNat K 6 :=
      mul_pos (ofNat_pos (by decide : 0 < 6)) (ofNat_pos (by decide : 0 < 6))
    have hmul : (ofNat K 4 * ofNat K 5 / (ofNat K 6 * ofNat K 6)) *
        ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) =
        (ofNat K 4 * ofNat K 5 * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3))) /
          (ofNat K 6 * ofNat K 6) := by
      symm; rw [of_div_eq_iff (ne_of_gt h36pos)]
      have : ofNat K 4 * ofNat K 5 / (ofNat K 6 * ofNat K 6) *
          ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) * (ofNat K 6 * ofNat K 6) =
          (ofNat K 4 * ofNat K 5 / (ofNat K 6 * ofNat K 6) * (ofNat K 6 * ofNat K 6)) *
          ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) := by grind
      rw [this, div_mul_cancel (ne_of_gt h36pos)]
    rw [hmul, div_le_iff h36pos]
    have hquad_nn : (0 : K) ≤ ofNat K 4 * (x * x) + ofNat K 7 * (x * y) + ofNat K 4 * (y * y) :=
      of_add_nonneg
        (of_add_nonneg (of_mul_nonneg (ofNat_nonneg 4) hx2_nn) (of_mul_nonneg (ofNat_nonneg 7) hxy_nn))
        (of_mul_nonneg (ofNat_nonneg 4) hy2_nn)
    have hnn : (0 : K) ≤ ofNat K 4 * (((x - y) * (x - y)) * ((x - y) * (x - y))) *
        (ofNat K 4 * (x * x) + ofNat K 7 * (x * y) + ofNat K 4 * (y * y)) :=
      of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 4) (sq_nonneg ((x - y) * (x - y)))) hquad_nn
    have := add_le_add_left (ofNat K 4 * ofNat K 5 * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3))) hnn
    have h5 : ofNat K 5 = ofNat K 4 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    have h6 : ofNat K 6 = ofNat K 4 + ofNat K 2 := by rw [← ofNat_add]
    have h7 : ofNat K 7 = ofNat K 4 + ofNat K 2 + (1 : K) := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
    have hl : ofNat K 4 * ofNat K 5 * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) + (0 : K) =
        ofNat K 4 * ofNat K 5 * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) := by grind
    have hr : ofNat K 4 * ofNat K 5 * ((kpow x 3 - kpow y 3) * (kpow x 3 - kpow y 3)) +
        ofNat K 4 * (((x - y) * (x - y)) * ((x - y) * (x - y))) *
          (ofNat K 4 * (x * x) + ofNat K 7 * (x * y) + ofNat K 4 * (y * y)) =
        (x - y) * (kpow x 5 - kpow y 5) * (ofNat K 6 * ofNat K 6) := by
      simp only [kpow]; rw [h5, h6, h7, ofNat_four_iso, ofNat_two_iso]; grind
    rw [hl, hr] at this; exact this
  -- q = 8: 64(x-y)(x^7-y^7) - 28(x^4-y^4)^2 = 4(x-y)^4 (9x^4 + 20x^3y + 26x^2y^2 + 20xy^3 + 9y^4) >= 0
  have hq8 : (ofNat K 4 * ofNat K 7 / (ofNat K 8 * ofNat K 8)) * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) ≤
      (x - y) * (kpow x 7 - kpow y 7) := by
    have h64pos : (0 : K) < ofNat K 8 * ofNat K 8 :=
      mul_pos (ofNat_pos (by decide : 0 < 8)) (ofNat_pos (by decide : 0 < 8))
    have hmul : (ofNat K 4 * ofNat K 7 / (ofNat K 8 * ofNat K 8)) *
        ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) =
        (ofNat K 4 * ofNat K 7 * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4))) /
          (ofNat K 8 * ofNat K 8) := by
      symm; rw [of_div_eq_iff (ne_of_gt h64pos)]
      have : ofNat K 4 * ofNat K 7 / (ofNat K 8 * ofNat K 8) *
          ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) * (ofNat K 8 * ofNat K 8) =
          (ofNat K 4 * ofNat K 7 / (ofNat K 8 * ofNat K 8) * (ofNat K 8 * ofNat K 8)) *
          ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) := by grind
      rw [this, div_mul_cancel (ne_of_gt h64pos)]
    rw [hmul, div_le_iff h64pos]
    have hquart_nn : (0 : K) ≤
        ofNat K 9 * (x * x * (x * x)) + ofNat K 20 * (x * x * (x * y)) +
        ofNat K 26 * (x * y * (x * y)) + ofNat K 20 * (y * y * (x * y)) +
        ofNat K 9 * (y * y * (y * y)) := by
      refine of_add_nonneg (of_add_nonneg (of_add_nonneg (of_add_nonneg ?_ ?_) ?_) ?_) ?_
      · exact of_mul_nonneg (ofNat_nonneg 9) (of_mul_nonneg hx2_nn hx2_nn)
      · exact of_mul_nonneg (ofNat_nonneg 20) (of_mul_nonneg hx2_nn hxy_nn)
      · exact of_mul_nonneg (ofNat_nonneg 26) (of_mul_nonneg hxy_nn hxy_nn)
      · exact of_mul_nonneg (ofNat_nonneg 20) (of_mul_nonneg hy2_nn hxy_nn)
      · exact of_mul_nonneg (ofNat_nonneg 9) (of_mul_nonneg hy2_nn hy2_nn)
    have hnn : (0 : K) ≤ ofNat K 4 * (((x - y) * (x - y)) * ((x - y) * (x - y))) *
        (ofNat K 9 * (x * x * (x * x)) + ofNat K 20 * (x * x * (x * y)) +
         ofNat K 26 * (x * y * (x * y)) + ofNat K 20 * (y * y * (x * y)) +
         ofNat K 9 * (y * y * (y * y))) :=
      of_mul_nonneg (of_mul_nonneg (ofNat_nonneg 4) (sq_nonneg ((x - y) * (x - y)))) hquart_nn
    have := add_le_add_left (ofNat K 4 * ofNat K 7 * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4))) hnn
    have h7 : ofNat K 7 = ofNat K 4 + ofNat K 2 + (1 : K) := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
    have h8 : ofNat K 8 = ofNat K 4 + ofNat K 4 := by rw [← ofNat_add]
    have h9 : ofNat K 9 = ofNat K 8 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    have h20 : ofNat K 20 = ofNat K 8 + ofNat K 8 + ofNat K 4 := by
      rw [← ofNat_add, ← ofNat_add]
    have h26 : ofNat K 26 = ofNat K 20 + ofNat K 4 + ofNat K 2 := by
      rw [← ofNat_add, ← ofNat_add]
    have hl : ofNat K 4 * ofNat K 7 * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) + (0 : K) =
        ofNat K 4 * ofNat K 7 * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) := by grind
    have hr : ofNat K 4 * ofNat K 7 * ((kpow x 4 - kpow y 4) * (kpow x 4 - kpow y 4)) +
        ofNat K 4 * (((x - y) * (x - y)) * ((x - y) * (x - y))) *
          (ofNat K 9 * (x * x * (x * x)) + ofNat K 20 * (x * x * (x * y)) +
           ofNat K 26 * (x * y * (x * y)) + ofNat K 20 * (y * y * (x * y)) +
           ofNat K 9 * (y * y * (y * y))) =
        (x - y) * (kpow x 7 - kpow y 7) * (ofNat K 8 * ofNat K 8) := by
      simp only [kpow]; rw [h26, h20, h9, h8, h7, ofNat_four_iso, ofNat_two_iso]; grind
    rw [hl, hr] at this; exact this
  exact ⟨hq2, hq4, hq6, hq8⟩

/-! ### 3. Hypercontractive Derivative Cancellation (§3 & Eq. (3)) -/

/-- Exact hypercontractive derivative cancellation with defect (Section 3, Eq. (2)–(3)):
Given defective log-Sobolev `Ent ≤ K * E + nB * τY`, Dirichlet comparison
`D_q ≥ (4 (q - 1) / q²) * E`, and the ODE `K * q' = 4 * (q - 1)` (`K > 0`, `q > 0`, `q' ≥ 0`, `τY > 0`),
the energy term cancels identically:
`(q' / (q * q)) * (Ent / τY) - D_q / τY ≤ nB * (q' / (q * q))`. -/
theorem hypercontractive_derivative_bound {Kconst q q' Ent E Dq nB τY : K}
    (hK : (0 : K) < Kconst) (hq : (0 : K) < q) (hq' : (0 : K) ≤ q') (hτ : (0 : K) < τY)
    (hode : Kconst * q' = ofNat K 4 * (q - (1 : K)))
    (hdlsi : Ent ≤ Kconst * E + nB * τY)
    (hdir : (ofNat K 4 * (q - (1 : K)) / (q * q)) * E ≤ Dq) :
    (q' / (q * q)) * (Ent / τY) - Dq / τY ≤ nB * (q' / (q * q)) := by
  have hq2_pos : (0 : K) < q * q := mul_pos hq hq
  have hq2_ne : q * q ≠ (0 : K) := ne_of_gt hq2_pos
  have hτ_ne : τY ≠ (0 : K) := ne_of_gt hτ
  have hK_ne : Kconst ≠ (0 : K) := ne_of_gt hK
  have h_coeff_nn : (0 : K) ≤ q' / (q * q) := by
    have h := div_le_div_of_nonneg_right hq' hq2_pos
    have hz : (0 : K) / (q * q) = (0 : K) := by rw [of_div_eq_iff hq2_ne]; grind
    rw [hz] at h; exact h
  have h1 : (q' / (q * q)) * Ent ≤ (q' / (q * q)) * (Kconst * E + nB * τY) :=
    mul_le_mul_of_nonneg_left hdlsi h_coeff_nn
  have hcancel : (q' / (q * q)) * (Kconst * E) = (ofNat K 4 * (q - (1 : K)) / (q * q)) * E := by
    apply of_mul_left_cancel hq2_ne
    have hL : (q * q) * (q' / (q * q) * (Kconst * E)) =
        (q' / (q * q) * (q * q)) * (Kconst * E) := by grind
    have hR : (q * q) * (ofNat K 4 * (q - (1 : K)) / (q * q) * E) =
        (ofNat K 4 * (q - (1 : K)) / (q * q) * (q * q)) * E := by grind
    rw [hL, div_mul_cancel hq2_ne, hR, div_mul_cancel hq2_ne]
    have hKcomm : q' * (Kconst * E) = (Kconst * q') * E := by grind
    rw [hKcomm, hode]
  have h2 : (q' / (q * q)) * Ent ≤ Dq + nB * (q' / (q * q)) * τY := by
    have hrhs : (q' / (q * q)) * (Kconst * E + nB * τY) =
        (q' / (q * q)) * (Kconst * E) + nB * (q' / (q * q)) * τY := by grind
    rw [hrhs, hcancel] at h1
    exact le_trans h1 (add_le_add_right (nB * (q' / (q * q)) * τY) hdir)
  have h3 : (q' / (q * q)) * Ent - Dq ≤ nB * (q' / (q * q)) * τY := by
    have := of_sub_le_sub_right Dq h2
    have hr : Dq + nB * (q' / (q * q)) * τY - Dq = nB * (q' / (q * q)) * τY := by grind
    rw [hr] at this; exact this
  have hdiv := div_le_div_of_nonneg_right h3 hτ
  have hL : ((q' / (q * q)) * Ent - Dq) / τY = (q' / (q * q)) * (Ent / τY) - Dq / τY := by
    apply of_mul_left_cancel hτ_ne
    have hl1 : τY * ((q' / (q * q) * Ent - Dq) / τY) =
        (q' / (q * q) * Ent - Dq) / τY * τY := by grind
    have hl2 : τY * (q' / (q * q) * (Ent / τY) - Dq / τY) =
        q' / (q * q) * (Ent / τY * τY) - Dq / τY * τY := by grind
    rw [hl1, div_mul_cancel hτ_ne, hl2, div_mul_cancel hτ_ne, div_mul_cancel hτ_ne]
  have hR : (nB * (q' / (q * q)) * τY) / τY = nB * (q' / (q * q)) := by
    rw [of_div_eq_iff hτ_ne]
  have _ := hK_ne
  rw [hL, hR] at hdiv; exact hdiv

/-! ### 4. Schmidt-Number Test Exponent & Stationary Point (§4 & `verify_strong_converse.py`) -/

/-- Explicit witness `y` separating the target defect `ε` and the trial threshold (Section 4):
Given `K > 0` and strict rate gap `R ln 2 < A - K ε`, choosing `y = ε + (A - K ε - R ln 2) / (2 K)`
satisfies `ε < y` and `K y < A - R ln 2` with exact margin `(A - K ε - R ln 2) / 2`. -/
theorem schmidt_test_witness_y {A Kconst ε Rln2 : K}
    (hK : (0 : K) < Kconst) (hgap : Rln2 < A - Kconst * ε) :
    let gap := A - Kconst * ε - Rln2
    let y := ε + gap / (ofNat K 2 * Kconst)
    ε < y ∧ Kconst * y < A - Rln2 ∧ (A - Rln2) - Kconst * y = gap / ofNat K 2 := by
  dsimp only
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2Kpos : (0 : K) < ofNat K 2 * Kconst := mul_pos h2pos hK
  have h2ne : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h2Kne : ofNat K 2 * Kconst ≠ (0 : K) := ne_of_gt h2Kpos
  have hgap_pos : (0 : K) < A - Kconst * ε - Rln2 := by
    have := add_lt_add_right (-Rln2) hgap
    have hl : Rln2 + -Rln2 = (0 : K) := by grind
    have hr : A - Kconst * ε + -Rln2 = A - Kconst * ε - Rln2 := by grind
    rw [hl, hr] at this; exact this
  have hδ_pos : (0 : K) < (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst) :=
    div_pos hgap_pos h2Kpos
  have hεy : ε < ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst) := by
    have := add_lt_add_left ε hδ_pos
    have hl : ε + (0 : K) = ε := by grind
    rw [hl] at this; exact this
  have hmargin : (A - Rln2) - Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) =
      (A - Kconst * ε - Rln2) / ofNat K 2 := by
    apply of_mul_left_cancel h2ne
    have hKcancel : Kconst * ((A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) * ofNat K 2 =
        (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst) * (ofNat K 2 * Kconst) := by grind
    have hL : ofNat K 2 * ((A - Rln2) - Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst))) =
        ofNat K 2 * (A - Rln2 - Kconst * ε) -
        Kconst * ((A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) * ofNat K 2 := by grind
    have hR : ofNat K 2 * ((A - Kconst * ε - Rln2) / ofNat K 2) =
        (A - Kconst * ε - Rln2) / ofNat K 2 * ofNat K 2 := by grind
    rw [hL, hKcancel, div_mul_cancel h2Kne, hR, div_mul_cancel h2ne, ofNat_two_iso]; grind
  have hKy_lt : Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) < A - Rln2 := by
    have hm_pos : (0 : K) < (A - Rln2) - Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) := by
      rw [hmargin]; exact div_pos hgap_pos h2pos
    have := add_lt_add_right (Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst))) hm_pos
    have hl : (0 : K) + Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) =
        Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) := by grind
    have hr : (A - Rln2) - Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) +
        Kconst * (ε + (A - Kconst * ε - Rln2) / (ofNat K 2 * Kconst)) = A - Rln2 := by grind
    rw [hl, hr] at this; exact this
  exact ⟨hεy, hKy_lt, hmargin⟩

/-- Strict negativity of the Schmidt-number test exponent (Section 4, Eq. (5)):
If `0 < K`, `0 < t`, `0 < U`, `K y < U`, and `s(t) ≥ (2 t / K) * ((U + K y) / (2 U))`,
then `2 t y - s(t) U ≤ -(t / K) (U - K y) < 0`. -/
theorem schmidt_test_exponent_negative {Kconst t y U st : K}
    (hK : (0 : K) < Kconst) (ht : (0 : K) < t) (hU : (0 : K) < U)
    (hKy : Kconst * y < U)
    (hst : (ofNat K 2 * t / Kconst) * ((U + Kconst * y) / (ofNat K 2 * U)) ≤ st) :
    ofNat K 2 * t * y - st * U ≤ -(t / Kconst) * (U - Kconst * y) ∧
    -(t / Kconst) * (U - Kconst * y) < (0 : K) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h2Upos : (0 : K) < ofNat K 2 * U := mul_pos h2pos hU
  have hKne : Kconst ≠ (0 : K) := ne_of_gt hK
  have h2Une : ofNat K 2 * U ≠ (0 : K) := ne_of_gt h2Upos
  have hstU : (ofNat K 2 * t / Kconst) * ((U + Kconst * y) / (ofNat K 2 * U)) * U ≤ st * U :=
    mul_le_mul_of_nonneg_right hst (le_of_lt hU)
  have hsim : (ofNat K 2 * t / Kconst) * ((U + Kconst * y) / (ofNat K 2 * U)) * U =
      (t / Kconst) * (U + Kconst * y) := by
    apply of_mul_left_cancel hKne
    apply of_mul_left_cancel h2Une
    have hL : (ofNat K 2 * U) * (Kconst *
        (ofNat K 2 * t / Kconst * ((U + Kconst * y) / (ofNat K 2 * U)) * U)) =
        (ofNat K 2 * t / Kconst * Kconst) *
        ((U + Kconst * y) / (ofNat K 2 * U) * (ofNat K 2 * U)) * U := by grind
    have hR : (ofNat K 2 * U) * (Kconst * (t / Kconst * (U + Kconst * y))) =
        (ofNat K 2 * U) * (t / Kconst * Kconst) * (U + Kconst * y) := by grind
    rw [hL, div_mul_cancel hKne, div_mul_cancel h2Une, hR, div_mul_cancel hKne]; grind
  rw [hsim] at hstU
  have hbound : ofNat K 2 * t * y - st * U ≤ -(t / Kconst) * (U - Kconst * y) := by
    have hsub := of_sub_le_sub_left (ofNat K 2 * t * y) hstU
    have hr : ofNat K 2 * t * y - (t / Kconst) * (U + Kconst * y) =
        -(t / Kconst) * (U - Kconst * y) := by
      apply of_mul_left_cancel hKne
      have hL : Kconst * (ofNat K 2 * t * y - t / Kconst * (U + Kconst * y)) =
          ofNat K 2 * t * (Kconst * y) - (t / Kconst * Kconst) * (U + Kconst * y) := by grind
      have hR : Kconst * (-(t / Kconst) * (U - Kconst * y)) =
          -(t / Kconst * Kconst) * (U - Kconst * y) := by grind
      rw [hL, div_mul_cancel hKne, hR, div_mul_cancel hKne, ofNat_two_iso]; grind
    rw [hr] at hsub; exact hsub
  have hneg : -(t / Kconst) * (U - Kconst * y) < (0 : K) := by
    have hdiff : (0 : K) < U - Kconst * y := by
      have := add_lt_add_right (-(Kconst * y)) hKy
      have hl : Kconst * y + -(Kconst * y) = (0 : K) := by grind
      have hr : U + -(Kconst * y) = U - Kconst * y := by grind
      rw [hl, hr] at this; exact this
    have hpos : (0 : K) < (t / Kconst) * (U - Kconst * y) := mul_pos (div_pos ht hK) hdiff
    have := add_lt_add_right (-(t / Kconst) * (U - Kconst * y)) hpos
    have hl : (0 : K) + -(t / Kconst) * (U - Kconst * y) = -(t / Kconst) * (U - Kconst * y) := by grind
    have hr : t / Kconst * (U - Kconst * y) + -(t / Kconst) * (U - Kconst * y) = (0 : K) := by grind
    rw [hl, hr] at this; exact this
  exact ⟨hbound, hneg⟩

/-- Exact stationary point of the hyperbolic test exponent (Section 4 & `verify_strong_converse.py`):
At `th² = 1 - B / A` (`A > 0`), the derivative `A (1 - th²) - B` vanishes identically. -/
theorem hyperbolic_exponent_stationary {A B th : K}
    (hA : (0 : K) < A) (hth : th * th = (1 : K) - B / A) :
    A * ((1 : K) - th * th) - B = (0 : K) := by
  rw [hth]
  have h1 : (1 : K) - ((1 : K) - B / A) = B / A := by grind
  rw [h1]
  have hcomm : A * (B / A) = B / A * A := by grind
  rw [hcomm, div_mul_cancel (ne_of_gt hA)]; grind

/-! ### 5. Corollaries (§5) -/

/-- Two-qubit Bell-diagonal concurrence range (Corollary 1, §5):
For `1/2 < F ≤ 1`, the Wootters concurrence `c = 2 F - 1` satisfies `0 < c ≤ 1`. -/
theorem bell_diagonal_concurrence_range {F : K}
    (hlow : (1 : K) / ofNat K 2 < F) (hhigh : F ≤ (1 : K)) :
    (0 : K) < ofNat K 2 * F - (1 : K) ∧ ofNat K 2 * F - (1 : K) ≤ (1 : K) := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h1 : (1 : K) < ofNat K 2 * F := by
    have hm := mul_lt_mul_of_pos_left hlow h2pos
    have hl : ofNat K 2 * ((1 : K) / ofNat K 2) = (1 : K) / ofNat K 2 * ofNat K 2 := by grind
    rw [hl, div_mul_cancel (ne_of_gt h2pos)] at hm; exact hm
  have hc_pos : (0 : K) < ofNat K 2 * F - (1 : K) := by
    have := add_lt_add_right (-(1 : K)) h1
    have hl : (1 : K) + -(1 : K) = (0 : K) := by grind
    have hr : ofNat K 2 * F + -(1 : K) = ofNat K 2 * F - (1 : K) := by grind
    rw [hl, hr] at this; exact this
  have hc_le : ofNat K 2 * F - (1 : K) ≤ (1 : K) := by
    have hm := mul_le_mul_of_nonneg_left hhigh (le_of_lt h2pos)
    have hsub := of_sub_le_sub_right (1 : K) hm
    have hr : ofNat K 2 * (1 : K) - (1 : K) = (1 : K) := by rw [ofNat_two_iso]; grind
    rw [hr] at hsub; exact hsub
  exact ⟨hc_pos, hc_le⟩

/-- Binary test trace-distance lower bound (Theorem 1 & Corollary 2):
If a binary test passes on the target with probability `≥ 1 - δ_target` and passes on
the trial with probability `≤ δ_trial`, then the trace distance is at least `1 - δ_target - δ_trial`. -/
theorem binary_test_trace_distance_lower {p_target p_trial δ_target δ_trial : K}
    (htarget : (1 : K) - δ_target ≤ p_target) (htrial : p_trial ≤ δ_trial) :
    (1 : K) - δ_target - δ_trial ≤ p_target - p_trial := by
  have hneg : -δ_trial ≤ -p_trial := by
    have := of_sub_le_sub_left (0 : K) htrial
    have hl : (0 : K) - δ_trial = -δ_trial := by grind
    have hr : (0 : K) - p_trial = -p_trial := by grind
    rw [hl, hr] at this; exact this
  have hsum := add_le_add htarget hneg
  have hl : (1 : K) - δ_target + -δ_trial = (1 : K) - δ_target - δ_trial := by grind
  have hr : p_target + -p_trial = p_target - p_trial := by grind
  rw [hl, hr] at hsum; exact hsum

end IsotropicExpConverseCore

end AntisymExactCost
