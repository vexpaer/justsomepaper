import FlaggedPOVM.RatBasic

/-!
# Balanced Subdivision, Convex Envelopes & Exact Rational Certificates (`native-lower.tex`, §3–§4)

Formalizes every analytic estimate, convexity/second-order remainder bound, and exact
rational certificate of `native-lower.tex` Sections 3 and 4 over ANY `OrderedField K`:

1. **MSS Admissibility & Local-Condition Slack** (`L = 2709/1000`, `C = 12/5`):
   - `params_mss_admissible`: `L - 1 - 1/C > 0` and `C (L - 1 - 1/C)² > 4` (`L > (1 + 1/√C)²`).
   - `local_condition_slack`: `1/15 < 1/(2L - 1)` and `17500/259863 < 1/(2L - 1)`.
2. **Analytic Bound (`native-lower.tex` §3)**:
   - `ceil_div_le_linear`, `analytic_group_count_bound`.
   - `analytic_opt_identity`: exact algebraic optimality `(x² + 4)(1 + 1/x)² ≥ (1 + c)³`
     for `c³ = 4` (attained at `x = 4^{1/3}`), giving the uniform bound `1/((1 + 4^{1/3})³ - 2)`.
3. **Exact Convexity & Second-Order Rounding Bound (`native-lower.tex` §4)**:
   - `gCost_second_order_identity` & `gCost_taylor_bound_half` (`g_L''(y) ≤ 16(L - 1)` on `[0, 1/2]`).
   - `balanced_rounding_bound`: `F_d(h, k) ≤ G_k(h/d) + 2(L - 1)k / d²` for all balanced splits.
   - `gCost_convex` & `Gk_affine_of_endpoints`: exact convexity of `G_k(x)` on `[x₁, x₂]`.
4. **Pure Kernel-Verified 2,977-Case Rational Certificate (`16 ≤ d < 50`, `decide`, zero `native_decide`)**:
   - `interm_2977_cert`: for ALL `16 ≤ d < 50` and `1 ≤ h ≤ ⌊L d⌋`,
     `C * L + (F_d(h, k) - L) / (h / d) ≤ 67579951 / 4510000 < 15` (attained at `d = 17, h = 41`).
5. **Tail Range (`d ≥ 50`, `q = 25/51`)**:
   - `tail_balanced_cost_bound`: for ALL `d ≥ 50` and `1 ≤ h ≤ ⌊L d⌋`,
     `F_d(h, k) ≤ L + (421/50)(h/d) + 12(L - 1)/50²`.
   - `tail_inv_vis_lt_15`: `C * (L + 12(L - 1)/50²) + 421/50 = 11672881/781250 < 15`.
6. **Asymptotic Large-Dimension Bound (`d → ∞`, `q = 1/2`)**:
   - `asymptotic_Gk_bound`: for all `k ∈ {1..6}` and `x ∈ [(k-1)/2, min(k/2, L)]`,
     `G_k(x) ≤ L + (29217/3500) x`.
   - `asymptotic_inv_vis_eq`: `C * L + 29217/3500 = 259863/17500` (giving `17500/259863`).
-/

namespace FlaggedPOVM

open OrderedField

section BalancedCost

variable {K : Type} [OrderedField K]

/-! ### Exact parameters `L = 2709/1000`, `C = 12/5` -/

def Lval (K : Type) [OrderedField K] : K := ofNat K 2709 / ofNat K 1000
def Cval (K : Type) [OrderedField K] : K := ofNat K 12 / ofNat K 5

theorem Lval_gt_one : (1 : K) < Lval K := by
  unfold Lval
  rw [lt_div_iff (ofNat_pos (by omega)), one_mul']
  exact ofNat_lt_ofNat (by decide)

theorem Lval_sub_one : Lval K - 1 = ofNat K 1709 / ofNat K 1000 := by
  unfold Lval
  have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
  rw [← div_self h1000, ← sub_div, ← ofNat_sub (by omega : 1000 ≤ 2709)]

theorem Cval_gt_one : (1 : K) < Cval K := by
  unfold Cval
  rw [lt_div_iff (ofNat_pos (by omega)), one_mul']
  exact ofNat_lt_ofNat (by decide)

/-- **MSS Admissibility (`native-lower.tex` §4)**:
    `L - 1 - 1/C > 0` and `C * (L - 1 - 1/C)² > 4` (equivalent to `L > (1 + 1/√C)²`). -/
theorem params_mss_admissible :
    let d : K := Lval K - 1 - 1 / Cval K
    (0 : K) < d ∧ ofNat K 4 < Cval K * (d * d) := by
  intro d
  have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
  have h12 : ofNat K 12 ≠ 0 := ofNat_ne_zero (by omega)
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h3000 : ofNat K 3000 ≠ 0 := ofNat_ne_zero (by omega)
  have hinvC : 1 / Cval K = ofNat K 5 / ofNat K 12 := by
    unfold Cval
    rw [div_eq_div_iff (ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))) h12,
        one_mul', mul_div_assoc, mul_comm (ofNat K 5), mul_div_cancel h5]
  have hd_eq : d = ofNat K 3877 / ofNat K 3000 := by
    dsimp only [d]
    rw [Lval_sub_one, hinvC, div_sub_div _ _ _ _ h1000 h12]
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega : 5 * 1000 ≤ 1709 * 12)]
    rw [div_eq_div_iff (ofNat_ne_zero (by omega)) h3000, ← ofNat_mul, ← ofNat_mul]
  constructor
  · rw [hd_eq]; exact div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  · rw [hd_eq]; unfold Cval
    rw [div_mul_div _ _ _ _ h3000 h3000, div_mul_div _ _ _ _ h5 (mul_ne_zero h3000 h3000)]
    rw [lt_div_iff (mul_pos (ofNat_pos (by omega)) (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))]
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

/-- **Local-Condition Slack (`native-lower.tex` §4)**:
    Both `1/15` and `17500/259863` are strictly below `1/(2L - 1)`. -/
theorem local_condition_slack :
    (0 : K) < ofNat K 2 * Lval K - 1 ∧
    1 / ofNat K 15 < 1 / (ofNat K 2 * Lval K - 1) ∧
    ofNat K 17500 / ofNat K 259863 < 1 / (ofNat K 2 * Lval K - 1) := by
  have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
  have h2L : ofNat K 2 * Lval K - 1 = ofNat K 4418 / ofNat K 1000 := by
    unfold Lval
    rw [mul_div_assoc, ← ofNat_mul, ← div_self h1000, ← sub_div, ← ofNat_sub (by omega : 1000 ≤ 2 * 2709)]
  have hpos : (0 : K) < ofNat K 2 * Lval K - 1 := by
    rw [h2L]; exact div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  refine ⟨hpos, ?_, ?_⟩
  · rw [div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div, one_mul', lt_div_iff hpos, one_mul', h2L]
    rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)
  · rw [div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div, one_mul', lt_div_iff hpos, h2L]
    rw [mul_div_assoc, div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

/-! ### Section 3 Analytic Bound (`native-lower.tex` §3) -/

/-- `⌈h / H⌉ ≤ 1 + (h - 1) / H` for integers `h ≥ 1, H ≥ 1` (`native-lower.tex` §3). -/
theorem ceil_div_le_linear {h H : Nat} (hh : 1 ≤ h) (hH : 1 ≤ H) :
    ofNat K ((h + H - 1) / H) ≤ 1 + ofNat K (h - 1) / ofNat K H := by
  have hH_pos : (0 : K) < ofNat K H := ofNat_pos (by omega)
  have hnat : ((h + H - 1) / H) * H ≤ H + (h - 1) := by
    have hmod := Nat.div_mul_le_self (h + H - 1) H
    omega
  have h1 : 1 + ofNat K (h - 1) / ofNat K H = ofNat K (H + (h - 1)) / ofNat K H := by
    rw [← div_self (ne_of_gt hH_pos), ← add_div, ← ofNat_add]
  rw [h1, le_div_iff hH_pos, ← ofNat_mul]
  exact ofNat_le_ofNat hnat

/-- For `d ≥ 2`, `H = d / 2`, `C > 1`, `L > 0`: `L (1 - 1/H) C + L (d / H) ≤ L (C + 2)`. -/
theorem analytic_group_count_bound {d : Nat} (hd : 2 ≤ d) {C L : K}
    (hC : (1 : K) < C) (hL : (0 : K) < L) :
    let H := d / 2
    L * ((1 - 1 / ofNat K H) * C + ofNat K d / ofNat K H) ≤ L * (C + ofNat K 2) := by
  intro H
  have hH_pos_nat : 0 < H := by dsimp only [H]; omega
  have hH_pos : (0 : K) < ofNat K H := ofNat_pos hH_pos_nat
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hL)
  -- Since `d ≤ 2 * H + 1`, we have `(1 - 1/H) * C + d/H ≤ C - C/H + (2H + 1)/H = C + 2 + (1 - C)/H ≤ C + 2`!
  have hd_le : ofNat K d ≤ ofNat K (2 * H + 1) := ofNat_le_ofNat (by dsimp only [H]; omega)
  have h1 : ofNat K d / ofNat K H ≤ ofNat K 2 + 1 / ofNat K H := by
    rw [div_le_iff hH_pos, right_distrib, div_mul_cancel (ne_of_gt hH_pos), ← ofNat_mul, ← ofNat_one (K := K), ← ofNat_add]
    exact hd_le
  have h2 : (1 - 1 / ofNat K H) * C = C - C / ofNat K H := by
    rw [sub_mul, one_mul', div_mul_eq_mul_div, one_mul']
  rw [h2]
  have h3 : C - C / ofNat K H + ofNat K d / ofNat K H ≤ C - C / ofNat K H + (ofNat K 2 + 1 / ofNat K H) :=
    add_le_add_left _ h1
  refine le_trans h3 ?_
  have h4 : C - C / ofNat K H + (ofNat K 2 + 1 / ofNat K H) =
      (C + ofNat K 2) + (1 - C) / ofNat K H := by
    rw [sub_eq_add_neg, sub_div, sub_eq_add_neg (1 / ofNat K H)]
    ac_rfl
  rw [h4]
  have hneg : (1 - C) / ofNat K H ≤ 0 := by
    rw [div_le_iff hH_pos, zero_mul]
    have := add_le_add_right (-C) (le_of_lt hC)
    rwa [add_neg_cancel', ← sub_eq_add_neg] at this
  have h5 := add_le_add_left (C + ofNat K 2) hneg
  rwa [add_zero] at h5

/-- **Exact Algebraic Optimality of `x = 4^{1/3}` (`native-lower.tex` §3)**:
    For ANY `x > 0` and `c > 0` with `c³ = 4`:
    `(x² + 4) (1 + 1/x)² - (1 + c)³ = (x - c)² (x² + (2c + 2)x + c) / x² ≥ 0`.
    Thus `(C + 4)(1 + 1/√C)² ≥ (1 + 4^{1/3})³`, yielding `u_d ≥ 1 / ((1 + 4^{1/3})³ - 2)`. -/
theorem analytic_opt_identity {x c : K} (hx : (0 : K) < x) (hc : (0 : K) < c)
    (hc3 : c * c * c = ofNat K 4) :
    (1 + c) * (1 + c) * (1 + c) ≤ (x * x + ofNat K 4) * ((1 + 1 / x) * (1 + 1 / x)) := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hx2_pos : (0 : K) < x * x := mul_pos hx hx
  have h1x : 1 + 1 / x = (x + 1) / x := by
    rw [← div_self hx_ne, ← add_div]
  rw [h1x, div_mul_div _ _ _ _ hx_ne hx_ne, mul_div_assoc, le_div_iff hx2_pos]
  -- Goal: `(1 + c)³ * x² ≤ (x² + 4) * (x + 1)²`
  apply sub_nonneg.mp
  -- Exact polynomial factorization: `(x² + c³)(x + 1)² - (1 + c)³ x² = (x - c)² (x² + (2c + 2)x + c)`
  have hpoly : (x * x + ofNat K 4) * ((x + 1) * (x + 1)) - (1 + c) * (1 + c) * (1 + c) * (x * x) =
      ((x - c) * (x - c)) * (x * x + (ofNat K 2 * c + ofNat K 2) * x + c) := by
    rw [← hc3]
    let x2 := x * x
    let x3 := x2 * x
    let x4 := x2 * x2
    let c2 := c * c
    let c3 := c2 * c
    have h2 : ∀ a : K, ofNat K 2 * a = a + a := fun a => by
      have : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [this, right_distrib, one_mul']
    have h3 : ∀ a : K, ofNat K 3 * a = a + a + a := fun a => by
      have : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
      rw [this, right_distrib, right_distrib, one_mul']
    -- Expand `(x + 1)²` and `(1 + c)³`
    have hx1 : (x + 1) * (x + 1) = x2 + ofNat K 2 * x + 1 := by
      rw [left_distrib, right_distrib, right_distrib, mul_one, one_mul', mul_one, h2]
      dsimp only [x2]; ac_rfl
    have hc13 : (1 + c) * (1 + c) * (1 + c) = 1 + ofNat K 3 * c + ofNat K 3 * c2 + c3 := by
      have hsq : (1 + c) * (1 + c) = 1 + c + c + c2 := by
        rw [left_distrib, right_distrib, right_distrib, one_mul', one_mul', mul_one]
        dsimp only [c2]; ac_rfl
      simp only [hsq, right_distrib, left_distrib, one_mul', mul_one, h3]
      dsimp only [c2, c3]; ac_rfl
    have hL : (x2 + c3) * ((x + 1) * (x + 1)) - (1 + c) * (1 + c) * (1 + c) * x2 =
        x4 + (x3 + x3) + -(c * x2 + c * x2 + c * x2 + (c2 * x2 + c2 * x2 + c2 * x2)) + (c3 * x + c3 * x) + c3 := by
      rw [hx1, hc13, right_distrib, left_distrib, left_distrib, left_distrib, left_distrib,
          mul_one, mul_one, right_distrib, right_distrib, right_distrib, one_mul',
          h2 x, h3 c, h3 c2, left_distrib, left_distrib, right_distrib, right_distrib, right_distrib, right_distrib,
          sub_eq_add_neg, neg_add, neg_add, neg_add]
      have hx2x : x2 * x = x3 := rfl
      have hx2x2 : x2 * x2 = x4 := rfl
      rw [hx2x, hx2x2]
      calc x4 + (x3 + x3) + x2 + (c3 * x2 + (c3 * x + c3 * x) + c3) +
            (-x2 + -(c * x2 + c * x2 + c * x2) + -(c2 * x2 + c2 * x2 + c2 * x2) + -(c3 * x2))
          = (x4 + (x3 + x3) + (-(c * x2 + c * x2 + c * x2) + -(c2 * x2 + c2 * x2 + c2 * x2)) + (c3 * x + c3 * x) + c3) +
            (x2 + -x2) + (c3 * x2 + -(c3 * x2)) := by ac_rfl
        _ = x4 + (x3 + x3) + -(c * x2 + c * x2 + c * x2 + (c2 * x2 + c2 * x2 + c2 * x2)) + (c3 * x + c3 * x) + c3 := by
            rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero, ← neg_add]
    have hR : ((x - c) * (x - c)) * (x2 + (ofNat K 2 * c + ofNat K 2) * x + c) =
        x4 + (x3 + x3) + -(c * x2 + c * x2 + c * x2 + (c2 * x2 + c2 * x2 + c2 * x2)) + (c3 * x + c3 * x) + c3 := by
      have hxc : (x - c) * (x - c) = x2 + -(c * x) + -(c * x) + c2 := by
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
        dsimp only [x2, c2]; ac_rfl
      have h2_1 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      simp only [hxc, h2_1, right_distrib, left_distrib, neg_mul, one_mul']
      have he1 : x2 * x2 = x4 := rfl
      have he2 : x2 * (c * x) = c * x3 := by dsimp only [x3]; ac_rfl
      have he3 : x2 * x = x3 := rfl
      have he4 : c * x * x2 = c * x3 := by dsimp only [x3]; ac_rfl
      have he5 : c * x * (c * x) = c2 * x2 := by dsimp only [c2, x2]; ac_rfl
      have he6 : c * x * x = c * x2 := by dsimp only [x2]; ac_rfl
      have he7 : c * x * c = c2 * x := by dsimp only [c2]; ac_rfl
      have he8 : c2 * (c * x) = c3 * x := by dsimp only [c3]; ac_rfl
      have he9 : c2 * c = c3 := rfl
      rw [he1, he2, he3, he4, he5, he6, he7, he8, he9]
      simp only [neg_add]
      calc x4 + -(c * x3) + -(c * x3) + c2 * x2 +
            (c * x3 + -(c2 * x2) + -(c2 * x2) + c3 * x + (c * x3 + -(c2 * x2) + -(c2 * x2) + c3 * x) +
              (x3 + -(c * x2) + -(c * x2) + c2 * x + (x3 + -(c * x2) + -(c * x2) + c2 * x))) +
            (x2 * c + -(c2 * x) + -(c2 * x) + c3)
          = (x4 + (x3 + x3) + (-(c * x2) + -(c * x2) + -(c * x2) + (-(c2 * x2) + -(c2 * x2) + -(c2 * x2))) + (c3 * x + c3 * x) + c3) +
            (c * x3 + -(c * x3)) + (c * x3 + -(c * x3)) +
            (c * x2 + -(c * x2)) + (c2 * x2 + -(c2 * x2)) +
            (c2 * x + -(c2 * x)) + (c2 * x + -(c2 * x)) := by
              rw [mul_comm x2 c]; ac_rfl
        _ = x4 + (x3 + x3) + (-(c * x2) + -(c * x2) + -(c * x2) + (-(c2 * x2) + -(c2 * x2) + -(c2 * x2))) + (c3 * x + c3 * x) + c3 := by
              simp only [add_neg_cancel', add_zero]
    rw [hL, hR]
  rw [hpoly]
  apply mul_nonneg (sq_nonneg (x - c))
  have h1 : (0 : K) ≤ (ofNat K 2 * c + ofNat K 2) * x :=
    mul_nonneg (by
      have hsum : (0 : K) + 0 ≤ ofNat K 2 * c + ofNat K 2 :=
        add_le_add (mul_nonneg (ofNat_nonneg 2) (le_of_lt hc)) (ofNat_nonneg 2)
      rwa [add_zero] at hsum) (le_of_lt hx)
  have h2 : (0 : K) + 0 ≤ x * x + (ofNat K 2 * c + ofNat K 2) * x := add_le_add (sq_nonneg x) h1
  rw [add_zero] at h2
  have h3 : (0 : K) + 0 ≤ (x * x + (ofNat K 2 * c + ofNat K 2) * x) + c := add_le_add h2 (le_of_lt hc)
  rwa [add_zero] at h3

/-! ### Cost function `g_L(y)`, continuous envelope `G_k(x)`, exact convexity & rounding bound -/

/-- `g_L(y) = L + (L - 1) * y / (1 - y)` (`native-lower.tex` §4). -/
def gCost (L y : K) : K := L + (L - 1) * y / (1 - y)

/-- Continuous balanced subgroup cost `G_k(x) = k * g_L(x / k)` (`native-lower.tex` §4). -/
def Gk (L : K) (k : Nat) (x : K) : K := ofNat K k * gCost L (x / ofNat K k)

/-- Exact second-order remainder identity for `g_L(y)` (no calculus needed):
    `g_L(y) - g_L(y₀) - ((L - 1)/(1 - y₀)²) (y - y₀) = (L - 1)(y - y₀)² / ((1 - y)(1 - y₀)²)`. -/
theorem gCost_second_order_identity {L y y0 : K} (hy : y < 1) (hy0 : y0 < 1) :
    gCost L y - gCost L y0 - ((L - 1) / ((1 - y0) * (1 - y0))) * (y - y0) =
      (L - 1) * ((y - y0) * (y - y0)) / ((1 - y) * ((1 - y0) * (1 - y0))) := by
  have h1y : (0 : K) < 1 - y := sub_pos.mpr hy
  have h1y0 : (0 : K) < 1 - y0 := sub_pos.mpr hy0
  have h1y_ne : 1 - y ≠ 0 := ne_of_gt h1y
  have h1y0_ne : 1 - y0 ≠ 0 := ne_of_gt h1y0
  have h1y02_ne : (1 - y0) * (1 - y0) ≠ 0 := mul_ne_zero h1y0_ne h1y0_ne
  unfold gCost
  have hdiff : (L + (L - 1) * y / (1 - y)) - (L + (L - 1) * y0 / (1 - y0)) =
      (L - 1) * (y - y0) / ((1 - y) * (1 - y0)) := by
    have hLcancel : (L + (L - 1) * y / (1 - y)) - (L + (L - 1) * y0 / (1 - y0)) =
        (L - 1) * y / (1 - y) - (L - 1) * y0 / (1 - y0) := by
      rw [sub_eq_add_neg (L + _), neg_add, sub_eq_add_neg ((L - 1) * y / (1 - y))]
      calc L + (L - 1) * y / (1 - y) + (-L + -((L - 1) * y0 / (1 - y0)))
          = ((L - 1) * y / (1 - y) + -((L - 1) * y0 / (1 - y0))) + (L + -L) := by ac_rfl
        _ = (L - 1) * y / (1 - y) + -((L - 1) * y0 / (1 - y0)) := by rw [add_neg_cancel', add_zero]
    rw [hLcancel, div_sub_div _ _ _ _ h1y_ne h1y0_ne]
    congr 1
    have hnum : (L - 1) * y * (1 - y0) - (L - 1) * y0 * (1 - y) = (L - 1) * (y - y0) := by
      rw [mul_assoc (L - 1), mul_assoc (L - 1), ← mul_sub]
      congr 1
      rw [mul_sub, mul_sub, mul_one, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg, mul_comm y0 y]
      calc y + -(y * y0) + (-y0 + y * y0)
          = (y + -y0) + (y * y0 + -(y * y0)) := by ac_rfl
        _ = y + -y0 := by rw [add_neg_cancel', add_zero]
        _ = y - y0 := (sub_eq_add_neg y y0).symm
    exact hnum
  rw [hdiff, div_mul_eq_mul_div, div_sub_div _ _ _ _ (mul_ne_zero h1y_ne h1y0_ne) h1y02_ne]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1y_ne h1y0_ne) h1y02_ne) (mul_ne_zero h1y_ne h1y02_ne)]
  have h1 : (L - 1) * (y - y0) * ((1 - y0) * (1 - y0)) - (L - 1) * (y - y0) * ((1 - y) * (1 - y0)) =
      (L - 1) * (y - y0) * ((y - y0) * (1 - y0)) := by
    rw [← mul_sub]
    congr 1
    rw [← sub_mul]
    congr 1
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc 1 + -y0 + (-1 + y) = (y + -y0) + (1 + -1) := by ac_rfl
      _ = y + -y0 := by rw [add_neg_cancel', add_zero]
      _ = y - y0 := (sub_eq_add_neg y y0).symm
  rw [h1]
  ac_rfl

/-- **Second-Order Bound on `[0, 1/2]` (`native-lower.tex` §4, `g_L'' ≤ 16(L - 1)`)**:
    For `L ≥ 1` and `y, y₀ ≤ 1/2`,
    `g_L(y) ≤ g_L(y₀) + ((L - 1)/(1 - y₀)²) (y - y₀) + 8(L - 1)(y - y₀)²`. -/
theorem gCost_taylor_bound_half {L y y0 : K} (hL : (1 : K) ≤ L)
    (hy : y ≤ 1 / ofNat K 2) (hy0 : y0 ≤ 1 / ofNat K 2) :
    gCost L y ≤ gCost L y0 + ((L - 1) / ((1 - y0) * (1 - y0))) * (y - y0) +
      ofNat K 8 * (L - 1) * ((y - y0) * (y - y0)) := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hhalf_lt : 1 / ofNat K 2 < (1 : K) := by
    rw [div_lt_iff h2_pos, one_mul', ← ofNat_one (K := K)]; exact ofNat_lt_ofNat (by decide)
  have h1y_ge : 1 / ofNat K 2 ≤ 1 - y := by
    have h1 : 1 - 1 / ofNat K 2 = 1 / ofNat K 2 := by
      have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
      calc 1 - 1 / ofNat K 2 = ofNat K 2 / ofNat K 2 - ofNat K 1 / ofNat K 2 := by rw [div_self h2_ne, ofNat_one]
        _ = ofNat K 1 / ofNat K 2 := by rw [← sub_div, ← ofNat_sub (by omega : 1 ≤ 2)]
        _ = 1 / ofNat K 2 := by rw [ofNat_one]
    rw [← h1, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hy)
  have h1y0_ge : 1 / ofNat K 2 ≤ 1 - y0 := by
    have h1 : 1 - 1 / ofNat K 2 = 1 / ofNat K 2 := by
      have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
      calc 1 - 1 / ofNat K 2 = ofNat K 2 / ofNat K 2 - ofNat K 1 / ofNat K 2 := by rw [div_self h2_ne, ofNat_one]
        _ = ofNat K 1 / ofNat K 2 := by rw [← sub_div, ← ofNat_sub (by omega : 1 ≤ 2)]
        _ = 1 / ofNat K 2 := by rw [ofNat_one]
    rw [← h1, sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left 1 (neg_le_neg hy0)
  have hhalf_pos : (0 : K) < 1 / ofNat K 2 := div_pos zero_lt_one h2_pos
  have hden_ge : 1 / ofNat K 8 ≤ (1 - y) * ((1 - y0) * (1 - y0)) := by
    have hsq : (1 / ofNat K 2) * (1 / ofNat K 2) ≤ (1 - y0) * (1 - y0) :=
      le_trans (mul_le_mul_of_nonneg_left h1y0_ge (le_of_lt hhalf_pos))
        (mul_le_mul_of_nonneg_right h1y0_ge (le_of_lt (lt_of_lt_of_le hhalf_pos h1y0_ge)))
    have hcube : (1 / ofNat K 2) * ((1 / ofNat K 2) * (1 / ofNat K 2)) ≤ (1 - y) * ((1 - y0) * (1 - y0)) :=
      le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt hhalf_pos))
        (mul_le_mul_of_nonneg_right h1y_ge (le_of_lt (mul_pos (lt_of_lt_of_le hhalf_pos h1y0_ge) (lt_of_lt_of_le hhalf_pos h1y0_ge))))
    have h8 : (1 / ofNat K 2) * ((1 / ofNat K 2) * (1 / ofNat K 2)) = 1 / ofNat K 8 := by
      have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
      rw [div_mul_div _ _ _ _ h2_ne h2_ne, div_mul_div _ _ _ _ h2_ne (mul_ne_zero h2_ne h2_ne),
          one_mul', one_mul', ← ofNat_mul, ← ofNat_mul]
    rwa [h8] at hcube
  have hid := gCost_second_order_identity (L := L) (lt_of_le_of_lt hy hhalf_lt) (lt_of_le_of_lt hy0 hhalf_lt)
  have hrem_le : (L - 1) * ((y - y0) * (y - y0)) / ((1 - y) * ((1 - y0) * (1 - y0))) ≤
      ofNat K 8 * (L - 1) * ((y - y0) * (y - y0)) := by
    have hnum_nonneg : (0 : K) ≤ (L - 1) * ((y - y0) * (y - y0)) :=
      mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg (y - y0))
    have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
    have h1 := div_le_div_of_nonneg_left hnum_nonneg (div_pos zero_lt_one h8_pos) hden_ge
    have hdiv8 : (L - 1) * ((y - y0) * (y - y0)) / (1 / ofNat K 8) =
        ofNat K 8 * (L - 1) * ((y - y0) * (y - y0)) := by
      have h8ne : ofNat K 8 ≠ 0 := ne_of_gt h8_pos
      have h18ne : 1 / ofNat K 8 ≠ 0 := ne_of_gt (div_pos zero_lt_one h8_pos)
      have hmul : (ofNat K 8 * (L - 1) * ((y - y0) * (y - y0))) * (1 / ofNat K 8) =
          (L - 1) * ((y - y0) * (y - y0)) := by
        calc (ofNat K 8 * (L - 1) * ((y - y0) * (y - y0))) * (1 / ofNat K 8)
            = (1 / ofNat K 8 * ofNat K 8) * ((L - 1) * ((y - y0) * (y - y0))) := by ac_rfl
          _ = (L - 1) * ((y - y0) * (y - y0)) := by rw [div_mul_cancel h8ne, one_mul']
      rw [← hmul, mul_div_cancel h18ne]
    rwa [hdiv8] at h1
  -- Move terms in `hid`:
  have hsum : gCost L y = gCost L y0 + ((L - 1) / ((1 - y0) * (1 - y0))) * (y - y0) +
      (L - 1) * ((y - y0) * (y - y0)) / ((1 - y) * ((1 - y0) * (1 - y0))) := by
    rw [← hid, add_comm (gCost L y0 + _), add_comm (gCost L y0), ← add_assoc, sub_add_cancel, sub_add_cancel]
  rw [hsum]
  exact add_le_add_left _ hrem_le


theorem four_mul_le_sq_add (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h1 : ∀ x d : Nat, 4 * (x * (x + d)) ≤ (x + (x + d)) * (x + (x + d)) := by
    intro x d
    have hL : 4 * (x * (x + d)) = 4 * (x * x) + 4 * (x * d) := by rw [Nat.mul_add, Nat.mul_add]
    have hR : (x + (x + d)) * (x + (x + d)) = 4 * (x * x) + 4 * (x * d) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hdx : d * x = x * d := Nat.mul_comm d x
      omega
    omega
  by_cases h : a ≤ b
  · have hb : b = a + (b - a) := by omega
    rw [hb]; exact h1 a (b - a)
  · have ha : a = b + (a - b) := by omega
    rw [ha, Nat.mul_comm (b + (a - b)) b, Nat.add_comm (b + (a - b)) b]
    exact h1 b (a - b)

/-- Balanced integer subdivision cost `F_d(h, k) = (k - r) g_L(a/d) + r g_L((a + 1)/d)`
    where `a = h / k`, `r = h % k` (`native-lower.tex` §4). -/
def balancedCost (L : K) (d h k : Nat) : K :=
  let a := h / k
  let r := h % k
  ofNat K (k - r) * gCost L (ofNat K a / ofNat K d) +
  ofNat K r * gCost L (ofNat K (a + 1) / ofNat K d)

/-- **Balanced Rounding Bound (`native-lower.tex` §4)**:
    For ANY `L ≥ 1`, `d ≥ 1`, `k ≥ 1`, `h : Nat` with `a = h / k`, `r = h % k`,
    if `2 * a ≤ d`, `(0 < r → 2 * (a + 1) ≤ d)`, and `2 * h ≤ k * d`, then
    `F_d(h, k) ≤ G_k(h / d) + 2(L - 1)k / d²`. -/
theorem balanced_rounding_bound {L : K} (hL : (1 : K) ≤ L)
    {d h k : Nat} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (ha_half : 2 * (h / k) ≤ d)
    (ha1_half : 0 < h % k → 2 * (h / k + 1) ≤ d)
    (hh_half : 2 * h ≤ k * d) :
    balancedCost L d h k ≤ Gk L k (ofNat K h / ofNat K d) +
      ofNat K 2 * (L - 1) * ofNat K k / (ofNat K d * ofNat K d) := by
  let a := h / k
  let r := h % k
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
  have hk_pos : (0 : K) < ofNat K k := ofNat_pos (by omega)
  have hk_ne : ofNat K k ≠ 0 := ne_of_gt hk_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hr_lt : r < k := Nat.mod_lt h (by omega)
  have hdivmod : k * a + r = h := by
    have := Nat.div_add_mod h k; dsimp only [a, r]; omega
  let y1 : K := ofNat K a / ofNat K d
  let y2 : K := ofNat K (a + 1) / ofNat K d
  let y0 : K := (ofNat K h / ofNat K d) / ofNat K k
  have hy1_le : y1 ≤ 1 / ofNat K 2 := by
    dsimp only [y1]
    rw [div_le_iff hd_pos, div_mul_eq_mul_div, one_mul', le_div_iff h2_pos, mul_comm _ (ofNat K 2), ← ofNat_mul]
    exact ofNat_le_ofNat ha_half
  have hy0_le : y0 ≤ 1 / ofNat K 2 := by
    dsimp only [y0]
    rw [div_div _ _ _ hd_ne hk_ne, div_le_iff (mul_pos hd_pos hk_pos), div_mul_eq_mul_div, one_mul',
        le_div_iff h2_pos, mul_comm _ (ofNat K 2), ← ofNat_mul, mul_comm (ofNat K d), ← ofNat_mul]
    exact ofNat_le_ofNat hh_half
  by_cases hr0 : r = 0
  · have hka : k * a = h := by omega
    have hy1_eq : y1 = y0 := by
      dsimp only [y1, y0]
      rw [div_div _ _ _ hd_ne hk_ne, div_eq_div_iff hd_ne (mul_ne_zero hd_ne hk_ne)]
      rw [← hka, ofNat_mul]; ac_rfl
    unfold balancedCost Gk
    change ofNat K (k - r) * gCost L y1 + ofNat K r * gCost L y2 ≤ ofNat K k * gCost L y0 + _
    rw [hr0, Nat.sub_zero, ofNat_zero, zero_mul, add_zero]
    change ofNat K k * gCost L y1 ≤ ofNat K k * gCost L y0 + _
    rw [hy1_eq]
    have herr_nonneg : (0 : K) ≤ ofNat K 2 * (L - 1) * ofNat K k / (ofNat K d * ofNat K d) :=
      div_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hL)) (ofNat_nonneg k))
        (mul_pos hd_pos hd_pos)
    have hadd := add_le_add_left (ofNat K k * gCost L y0) herr_nonneg
    rwa [add_zero] at hadd
  · have hr_pos : 0 < r := by omega
    have hy2_le : y2 ≤ 1 / ofNat K 2 := by
      dsimp only [y2]
      rw [div_le_iff hd_pos, div_mul_eq_mul_div, one_mul', le_div_iff h2_pos, mul_comm _ (ofNat K 2), ← ofNat_mul]
      exact ofNat_le_ofNat (ha1_half hr_pos)
    let S : K := (L - 1) / ((1 - y0) * (1 - y0))
    have ht1 := gCost_taylor_bound_half hL hy1_le hy0_le
    have ht2 := gCost_taylor_bound_half hL hy2_le hy0_le
    have hmul1 := mul_le_mul_of_nonneg_left ht1 (ofNat_nonneg (K := K) (k - r))
    have hmul2 := mul_le_mul_of_nonneg_left ht2 (ofNat_nonneg (K := K) r)
    have hsum := add_le_add hmul1 hmul2
    have hkr_add : ofNat K (k - r) + ofNat K r = ofNat K k := by
      rw [← ofNat_add, show k - r + r = k by omega]
    have hdiff1 : y1 - y0 = -(ofNat K r / (ofNat K k * ofNat K d)) := by
      dsimp only [y1, y0]
      rw [div_div _ _ _ hd_ne hk_ne, mul_comm (ofNat K d) (ofNat K k),
          div_sub_div _ _ _ _ hd_ne (mul_ne_zero hk_ne hd_ne)]
      have hnum : ofNat K a * (ofNat K k * ofNat K d) - ofNat K h * ofNat K d =
          -(ofNat K r * ofNat K d) := by
        rw [← hdivmod, ofNat_add, ofNat_mul, right_distrib]
        have hcomm : ofNat K a * (ofNat K k * ofNat K d) = ofNat K k * ofNat K a * ofNat K d := by ac_rfl
        rw [hcomm, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel', zero_add']
      rw [hnum, div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero hd_ne (mul_ne_zero hk_ne hd_ne)) (mul_ne_zero hk_ne hd_ne)]
      ac_rfl
    have hdiff2 : y2 - y0 = ofNat K (k - r) / (ofNat K k * ofNat K d) := by
      dsimp only [y2, y0]
      rw [div_div _ _ _ hd_ne hk_ne, mul_comm (ofNat K d) (ofNat K k),
          div_sub_div _ _ _ _ hd_ne (mul_ne_zero hk_ne hd_ne)]
      have hnum : ofNat K (a + 1) * (ofNat K k * ofNat K d) - ofNat K h * ofNat K d =
          ofNat K (k - r) * ofNat K d := by
        have hka1 : (a + 1) * k = h + (k - r) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a k]; omega
        have h1 : ofNat K (a + 1) * (ofNat K k * ofNat K d) = ofNat K ((a + 1) * k) * ofNat K d := by
          rw [ofNat_mul, mul_assoc]
        rw [h1, hka1, ofNat_add, right_distrib, add_comm (ofNat K h * ofNat K d), add_sub_cancel]
      rw [hnum, div_eq_div_iff (mul_ne_zero hd_ne (mul_ne_zero hk_ne hd_ne)) (mul_ne_zero hk_ne hd_ne)]
      ac_rfl
    have hlin_zero : ofNat K (k - r) * (S * (y1 - y0)) + ofNat K r * (S * (y2 - y0)) = 0 := by
      rw [hdiff1, hdiff2, mul_neg, mul_neg]
      have heq : ofNat K (k - r) * (S * (ofNat K r / (ofNat K k * ofNat K d))) =
          ofNat K r * (S * (ofNat K (k - r) / (ofNat K k * ofNat K d))) := by
        rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc]; congr 1; ac_rfl
      rw [heq, neg_add_cancel]
    have hquad_eq :
        ofNat K (k - r) * (ofNat K 8 * (L - 1) * ((y1 - y0) * (y1 - y0))) +
        ofNat K r * (ofNat K 8 * (L - 1) * ((y2 - y0) * (y2 - y0))) =
        ofNat K 8 * (L - 1) * (ofNat K (r * (k - r)) / (ofNat K k * (ofNat K d * ofNat K d))) := by
      rw [hdiff1, hdiff2, neg_mul_neg]
      have hkd_ne : ofNat K k * ofNat K d ≠ 0 := mul_ne_zero hk_ne hd_ne
      rw [div_mul_div _ _ _ _ hkd_ne hkd_ne, div_mul_div _ _ _ _ hkd_ne hkd_ne]
      have hfactor :
          ofNat K (k - r) * (ofNat K 8 * (L - 1) * (ofNat K r * ofNat K r / (ofNat K k * ofNat K d * (ofNat K k * ofNat K d)))) +
          ofNat K r * (ofNat K 8 * (L - 1) * (ofNat K (k - r) * ofNat K (k - r) / (ofNat K k * ofNat K d * (ofNat K k * ofNat K d)))) =
          ofNat K 8 * (L - 1) * ((ofNat K (k - r) * (ofNat K r * ofNat K r) + ofNat K r * (ofNat K (k - r) * ofNat K (k - r))) /
            (ofNat K k * ofNat K d * (ofNat K k * ofNat K d))) := by
        rw [add_div, left_distrib, mul_div_assoc, mul_div_assoc, mul_div_assoc, mul_div_assoc,
            mul_div_assoc, mul_div_assoc]
        congr 1 <;> (congr 1; ac_rfl)
      rw [hfactor]
      congr 1
      have hnum : ofNat K (k - r) * (ofNat K r * ofNat K r) + ofNat K r * (ofNat K (k - r) * ofNat K (k - r)) =
          ofNat K (r * (k - r)) * ofNat K k := by
        rw [ofNat_mul, ← hkr_add, left_distrib]
        ac_rfl
      rw [hnum, div_eq_div_iff (mul_ne_zero hkd_ne hkd_ne) (mul_ne_zero hk_ne (mul_ne_zero hd_ne hd_ne))]
      ac_rfl
    have h4rk : 4 * (r * (k - r)) ≤ k * k := by
      have := four_mul_le_sq_add r (k - r)
      rwa [show r + (k - r) = k by omega] at this
    have hquad_le :
        ofNat K 8 * (L - 1) * (ofNat K (r * (k - r)) / (ofNat K k * (ofNat K d * ofNat K d))) ≤
        ofNat K 2 * (L - 1) * ofNat K k / (ofNat K d * ofNat K d) := by
      have h8_eq : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
      have hle_frac : ofNat K 4 * ofNat K (r * (k - r)) / (ofNat K k * (ofNat K d * ofNat K d)) ≤
          ofNat K k / (ofNat K d * ofNat K d) := by
        rw [div_le_iff (mul_pos hk_pos (mul_pos hd_pos hd_pos)), div_mul_eq_mul_div,
            le_div_iff (mul_pos hd_pos hd_pos), ← ofNat_mul]
        have h1 : ofNat K (4 * (r * (k - r))) * (ofNat K d * ofNat K d) ≤
            (ofNat K k * ofNat K k) * (ofNat K d * ofNat K d) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (mul_pos hd_pos hd_pos))
          rw [← ofNat_mul]; exact ofNat_le_ofNat h4rk
        have hR : ofNat K k * (ofNat K k * (ofNat K d * ofNat K d)) =
            (ofNat K k * ofNat K k) * (ofNat K d * ofNat K d) := by ac_rfl
        rwa [hR]
      have hmul := mul_le_mul_of_nonneg_left hle_frac (mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hL))
      have hL1 : ofNat K 2 * (L - 1) * (ofNat K 4 * ofNat K (r * (k - r)) / (ofNat K k * (ofNat K d * ofNat K d))) =
          ofNat K 8 * (L - 1) * (ofNat K (r * (k - r)) / (ofNat K k * (ofNat K d * ofNat K d))) := by
        rw [h8_eq, mul_div_assoc, mul_div_assoc]; congr 1; ac_rfl
      have hR1 : ofNat K 2 * (L - 1) * (ofNat K k / (ofNat K d * ofNat K d)) =
          ofNat K 2 * (L - 1) * ofNat K k / (ofNat K d * ofNat K d) := mul_div_assoc ..
      rwa [hL1, hR1] at hmul
    -- Combine `hsum`, `hlin_zero`, `hquad_eq`, `hquad_le`!
    have hre :
        ofNat K (k - r) * (gCost L y0 + S * (y1 - y0) + ofNat K 8 * (L - 1) * ((y1 - y0) * (y1 - y0))) +
        ofNat K r * (gCost L y0 + S * (y2 - y0) + ofNat K 8 * (L - 1) * ((y2 - y0) * (y2 - y0))) =
        ofNat K k * gCost L y0 +
        (ofNat K (k - r) * (S * (y1 - y0)) + ofNat K r * (S * (y2 - y0))) +
        (ofNat K (k - r) * (ofNat K 8 * (L - 1) * ((y1 - y0) * (y1 - y0))) +
         ofNat K r * (ofNat K 8 * (L - 1) * ((y2 - y0) * (y2 - y0)))) := by
      rw [left_distrib, left_distrib, left_distrib, left_distrib, ← hkr_add, right_distrib]
      ac_rfl
    change balancedCost L d h k ≤ ofNat K k * gCost L y0 + _
    refine le_trans hsum ?_
    rw [hre, hlin_zero, add_zero, hquad_eq]
    exact add_le_add_left _ hquad_le

/-! ### Exact Convexity of `g_L` and `G_k` (`native-lower.tex` §4) -/

/-- Exact convexity of `g_L(y) = L + (L - 1) y / (1 - y)` for `L ≥ 1` and `y₁, y₂ < 1`. -/
theorem gCost_convex {L y1 y2 t : K} (hL : (1 : K) ≤ L)
    (hy1 : y1 < 1) (hy2 : y2 < 1) (ht0 : (0 : K) ≤ t) (ht1 : t ≤ 1) :
    gCost L ((1 - t) * y1 + t * y2) ≤ (1 - t) * gCost L y1 + t * gCost L y2 := by
  let ym : K := (1 - t) * y1 + t * y2
  have h1y1 : (0 : K) < 1 - y1 := sub_pos.mpr hy1
  have h1y2 : (0 : K) < 1 - y2 := sub_pos.mpr hy2
  have h1m : 1 - ym = (1 - t) * (1 - y1) + t * (1 - y2) := by
    dsimp only [ym]
    rw [mul_sub, mul_sub, mul_one, mul_one, sub_eq_add_neg 1, neg_add,
        sub_eq_add_neg (1 - t), sub_eq_add_neg t]
    calc 1 + (-((1 - t) * y1) + -(t * y2))
        = (1 - t + t) + (-((1 - t) * y1) + -(t * y2)) := by rw [sub_add_cancel]
      _ = (1 - t + -((1 - t) * y1)) + (t + -(t * y2)) := by ac_rfl
  have h1m_pos : (0 : K) < 1 - ym := by
    rw [h1m]
    by_cases ht0' : t = 0
    · rw [ht0', sub_zero, one_mul', zero_mul, add_zero]; exact h1y1
    · have ht_pos : (0 : K) < t := by
        rw [lt_iff_le_not_le]; exact ⟨ht0, fun hle => ht0' (le_antisymm hle ht0)⟩
      have h1 : (0 : K) ≤ (1 - t) * (1 - y1) := mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt h1y1)
      have h2 : (0 : K) < t * (1 - y2) := mul_pos ht_pos h1y2
      have h3 := add_lt_add_left ((1 - t) * (1 - y1)) h2
      rw [add_zero] at h3
      exact lt_of_le_of_lt h1 h3
  have hym_lt : ym < 1 := sub_pos.mp h1m_pos
  -- Apply `gCost_second_order_identity` at `y0 = ym`!
  have hid1 := gCost_second_order_identity (L := L) hy1 hym_lt
  have hid2 := gCost_second_order_identity (L := L) hy2 hym_lt
  let S : K := (L - 1) / ((1 - ym) * (1 - ym))
  have hrem1 : (0 : K) ≤ (L - 1) * ((y1 - ym) * (y1 - ym)) / ((1 - y1) * ((1 - ym) * (1 - ym))) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg _)) (mul_pos h1y1 (mul_pos h1m_pos h1m_pos))
  have hrem2 : (0 : K) ≤ (L - 1) * ((y2 - ym) * (y2 - ym)) / ((1 - y2) * ((1 - ym) * (1 - ym))) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg _)) (mul_pos h1y2 (mul_pos h1m_pos h1m_pos))
  have hge1 : gCost L ym + S * (y1 - ym) ≤ gCost L y1 := by
    have h1 := add_le_add_left (gCost L ym + S * (y1 - ym)) hrem1
    rw [add_zero, ← hid1] at h1
    have hr : gCost L ym + S * (y1 - ym) + (gCost L y1 - gCost L ym - S * (y1 - ym)) = gCost L y1 := by
      rw [add_comm (gCost L ym + S * (y1 - ym)), add_comm (gCost L ym), ← add_assoc,
          sub_add_cancel, sub_add_cancel]
    rwa [hr] at h1
  have hge2 : gCost L ym + S * (y2 - ym) ≤ gCost L y2 := by
    have h2 := add_le_add_left (gCost L ym + S * (y2 - ym)) hrem2
    rw [add_zero, ← hid2] at h2
    have hr : gCost L ym + S * (y2 - ym) + (gCost L y2 - gCost L ym - S * (y2 - ym)) = gCost L y2 := by
      rw [add_comm (gCost L ym + S * (y2 - ym)), add_comm (gCost L ym), ← add_assoc,
          sub_add_cancel, sub_add_cancel]
    rwa [hr] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hge1 (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left hge2 ht0)
  have hlin : (1 - t) * (y1 - ym) + t * (y2 - ym) = 0 := by
    rw [mul_sub, mul_sub, sub_eq_add_neg ((1 - t) * y1), sub_eq_add_neg (t * y2)]
    calc (1 - t) * y1 + -((1 - t) * ym) + (t * y2 + -(t * ym))
        = ((1 - t) * y1 + t * y2) + (-((1 - t) * ym) + -(t * ym)) := by ac_rfl
      _ = ym + -((1 - t + t) * ym) := by rw [← neg_add, ← right_distrib]
      _ = ym + -ym := by rw [sub_add_cancel, one_mul']
      _ = 0 := add_neg_cancel' ym
  have hlhs : (1 - t) * (gCost L ym + S * (y1 - ym)) + t * (gCost L ym + S * (y2 - ym)) = gCost L ym := by
    rw [left_distrib, left_distrib]
    calc (1 - t) * gCost L ym + (1 - t) * (S * (y1 - ym)) + (t * gCost L ym + t * (S * (y2 - ym)))
        = (1 - t + t) * gCost L ym + S * ((1 - t) * (y1 - ym) + t * (y2 - ym)) := by
            rw [right_distrib, left_distrib]; ac_rfl
      _ = gCost L ym := by rw [sub_add_cancel, one_mul', hlin, mul_zero, add_zero]
  rwa [hlhs] at hcomb

/-- **Endpoint Affine Envelope for `G_k(x)` (`native-lower.tex` §4)**:
    If `G_k(x₁) ≤ L + B x₁` and `G_k(x₂) ≤ L + B x₂` with `x₁ ≤ x ≤ x₂ < k`,
    then `G_k(x) ≤ L + B x`. -/
theorem Gk_affine_of_endpoints {L B x1 x x2 : K} {k : Nat}
    (hL : (1 : K) ≤ L) (hk : 1 ≤ k)
    (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (hx2_lt : x2 < ofNat K k)
    (h1 : Gk L k x1 ≤ L + B * x1) (h2 : Gk L k x2 ≤ L + B * x2) :
    Gk L k x ≤ L + B * x := by
  by_cases heq : x1 = x2
  · have hxe : x = x1 := le_antisymm (heq ▸ hx2) hx1
    rwa [hxe]
  · have hlt : x1 < x2 := by
      rw [lt_iff_le_not_le]
      exact ⟨le_trans hx1 hx2, fun hge => heq (le_antisymm (le_trans hx1 hx2) hge)⟩
    have hdx_pos : (0 : K) < x2 - x1 := sub_pos.mpr hlt
    have hk_pos : (0 : K) < ofNat K k := ofNat_pos (by omega)
    let t : K := (x - x1) / (x2 - x1)
    have ht0 : (0 : K) ≤ t := div_nonneg (sub_nonneg.mpr hx1) hdx_pos
    have ht1 : t ≤ 1 := (div_le_iff hdx_pos).mpr (by
      rw [one_mul', sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_right (-x1) hx2)
    have hx_eq : (1 - t) * x1 + t * x2 = x := by
      have h1t : (1 - t) * x1 + t * x2 = x1 + t * (x2 - x1) := by
        rw [sub_mul, one_mul', mul_sub, sub_eq_add_neg, sub_eq_add_neg]
        ac_rfl
      rw [h1t]; dsimp only [t]; rw [div_mul_cancel (ne_of_gt hdx_pos), add_comm x1, sub_add_cancel]
    have hy1_lt : x1 / ofNat K k < 1 := (div_lt_iff hk_pos).mpr (by rw [one_mul']; exact lt_trans hlt hx2_lt)
    have hy2_lt : x2 / ofNat K k < 1 := (div_lt_iff hk_pos).mpr (by rw [one_mul']; exact hx2_lt)
    have hconv := gCost_convex hL hy1_lt hy2_lt ht0 ht1
    have harg : (1 - t) * (x1 / ofNat K k) + t * (x2 / ofNat K k) = x / ofNat K k := by
      rw [mul_div_assoc, mul_div_assoc, ← add_div, hx_eq]
    rw [harg] at hconv
    have hGk_conv : Gk L k x ≤ (1 - t) * Gk L k x1 + t * Gk L k x2 := by
      unfold Gk
      have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hk_pos)
      rw [left_distrib] at hmul
      have hre : ofNat K k * ((1 - t) * gCost L (x1 / ofNat K k)) +
          ofNat K k * (t * gCost L (x2 / ofNat K k)) =
          (1 - t) * (ofNat K k * gCost L (x1 / ofNat K k)) +
          t * (ofNat K k * gCost L (x2 / ofNat K k)) := by congr 1 <;> ac_rfl
      rwa [hre] at hmul
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left h2 ht0)
    have hrhs : (1 - t) * (L + B * x1) + t * (L + B * x2) = L + B * x := by
      rw [left_distrib, left_distrib]
      calc (1 - t) * L + (1 - t) * (B * x1) + (t * L + t * (B * x2))
          = (1 - t + t) * L + B * ((1 - t) * x1 + t * x2) := by
              rw [right_distrib, left_distrib]; ac_rfl
        _ = L + B * x := by rw [sub_add_cancel, one_mul', hx_eq]
    rw [hrhs] at hcomb
    exact le_trans hGk_conv hcomb

/-! ### Pure Kernel-Verified 2,977-Case Certificate for `16 ≤ d < 50` (`decide`, zero `native_decide`) -/

/-- Exact integer cross-multiplied test for
    `C * L + (F_d(h, k) - L) / (h / d) ≤ 67579951 / 4510000`
    at `L = 2709/1000`, `C = 12/5`, `k = (h + d/2 - 1) / (d/2)`. -/
def checkIntermPair (d h : Nat) : Bool :=
  let H := d / 2
  let k := (h + H - 1) / H
  let a := h / k
  let r := h % k
  let numF := 2709 * (k - 1) * (d - a) * (d - a - 1) +
    1709 * ((k - r) * a * (d - a - 1) + r * (a + 1) * (d - a))
  let denF := 1000 * (d - a) * (d - a - 1)
  (1 ≤ k) && (a + 1 < d) && (902000 * d * numF ≤ 7651547 * h * denF)

/-- Check all `1 ≤ h ≤ (2709 * d) / 1000` for a given `d`. -/
def checkIntermD (d : Nat) : Bool :=
  let hmax := (2709 * d) / 1000
  (List.range hmax).all (fun i => checkIntermPair d (i + 1))

/-- Check all `16 ≤ d < 50` (exact 2,977 rational inequalities). -/
def checkAllInterm : Bool :=
  (List.range 34).all (fun j => checkIntermD (j + 16))

/-- Count of checked pairs across `16 ≤ d < 50`. -/
def countIntermPairs : Nat :=
  ((List.range 34).map (fun j => (2709 * (j + 16)) / 1000)).sum

/-- Pure kernel verification of the exact count (2,977) and all 2,977 inequalities (zero `native_decide`). -/
theorem interm_pair_count : countIntermPairs = 2977 := by decide
theorem checkAllInterm_true : checkAllInterm = true := by decide

/-- Helper: extract individual `checkIntermPair d h = true` from `checkAllInterm = true`. -/
theorem checkIntermPair_true_of_range {d h : Nat}
    (hd1 : 16 ≤ d) (hd2 : d < 50) (hh1 : 1 ≤ h) (hh2 : h ≤ (2709 * d) / 1000) :
    checkIntermPair d h = true := by
  have hall := List.all_eq_true.mp checkAllInterm_true (d - 16) (List.mem_range.mpr (by omega))
  rw [show d - 16 + 16 = d by omega] at hall
  have hh := List.all_eq_true.mp hall (h - 1) (List.mem_range.mpr (by omega))
  rwa [show h - 1 + 1 = h by omega] at hh

/-- **Intermediate-Dimension Certificate (`native-lower.tex` §4, `16 ≤ d < 50`)**:
    For EVERY `16 ≤ d < 50` and EVERY `1 ≤ h ≤ ⌊L d⌋`, with `k = ⌈h / ⌊d/2⌋⌉`:
    `C * L + (F_d(h, k) - L) / (h / d) ≤ 67579951 / 4510000 < 15`. -/
theorem interm_2977_cert {d h : Nat}
    (hd1 : 16 ≤ d) (hd2 : d < 50) (hh1 : 1 ≤ h) (hh2 : h ≤ (2709 * d) / 1000) :
    let k := (h + d / 2 - 1) / (d / 2)
    Cval K * Lval K + (balancedCost (Lval K) d h k - Lval K) / (ofNat K h / ofNat K d) ≤
      ofNat K 67579951 / ofNat K 4510000 ∧
    ofNat K 67579951 / ofNat K 4510000 < ofNat K 15 := by
  intro k
  constructor
  · have hchk := checkIntermPair_true_of_range hd1 hd2 hh1 hh2
    unfold checkIntermPair at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hk1, ha1_lt⟩, hineq⟩ := hchk
    let a := h / k
    let r := h % k
    have ha1_lt' : a + 1 < d := ha1_lt
    have hr_le : r ≤ k := Nat.le_of_lt (Nat.mod_lt h (by omega))
    have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
    have hd_ne : ofNat K d ≠ 0 := ne_of_gt hd_pos
    have hh_pos : (0 : K) < ofNat K h := ofNat_pos (by omega)
    have hh_ne : ofNat K h ≠ 0 := ne_of_gt hh_pos
    have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
    have hda_pos : (0 : K) < ofNat K (d - a) := ofNat_pos (by omega : 0 < d - a)
    have hda_ne : ofNat K (d - a) ≠ 0 := ne_of_gt hda_pos
    have hda1_pos : (0 : K) < ofNat K (d - a - 1) := ofNat_pos (by omega)
    have hda1_ne : ofNat K (d - a - 1) ≠ 0 := ne_of_gt hda1_pos
    -- Express `gCost (Lval K) (j / d)` as `Lval K + (1709/1000) * (j / (d - j))`
    have hg_eq : ∀ j : Nat, j < d →
        gCost (Lval K) (ofNat K j / ofNat K d) =
          ofNat K 2709 / ofNat K 1000 + ofNat K 1709 * ofNat K j / (ofNat K 1000 * ofNat K (d - j)) := by
      intro j hj
      unfold gCost
      rw [Lval_sub_one]
      have h1j : 1 - ofNat K j / ofNat K d = ofNat K (d - j) / ofNat K d := by
        rw [← div_self hd_ne, ← sub_div, ← ofNat_sub (by omega : j ≤ d)]
      rw [h1j]
      congr 1
      have hdj_ne : ofNat K (d - j) ≠ 0 := ofNat_ne_zero (by omega)
      rw [div_mul_div _ _ _ _ h1000 hd_ne,
          div_eq_div_iff (ne_of_gt (div_pos (ofNat_pos (by omega)) hd_pos)) (mul_ne_zero h1000 hdj_ne)]
      rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_div_iff (mul_ne_zero h1000 hd_ne) hd_ne]
      ac_rfl
    let numF := 2709 * (k - 1) * (d - a) * (d - a - 1) +
      1709 * ((k - r) * a * (d - a - 1) + r * (a + 1) * (d - a))
    let denF := 1000 * (d - a) * (d - a - 1)
    have hdenF_pos : (0 : K) < ofNat K denF := ofNat_pos (by
      dsimp only [denF]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hdenF_ne : ofNat K denF ≠ 0 := ne_of_gt hdenF_pos
    have hbal_sub : balancedCost (Lval K) d h k - Lval K = ofNat K numF / ofNat K denF := by
      unfold balancedCost
      change ofNat K (k - r) * gCost (Lval K) (ofNat K a / ofNat K d) +
             ofNat K r * gCost (Lval K) (ofNat K (a + 1) / ofNat K d) - Lval K = _
      rw [hg_eq a (by omega), hg_eq (a + 1) (by omega)]
      have hkr : ofNat K (k - r) + ofNat K r = ofNat K k := by
        rw [← ofNat_add, show k - r + r = k by omega]
      have hk1_sub : ofNat K k - 1 = ofNat K (k - 1) := by
        rw [← ofNat_one (K := K), ← ofNat_sub hk1]
      have hsplit :
          ofNat K (k - r) * (ofNat K 2709 / ofNat K 1000 + ofNat K 1709 * ofNat K a / (ofNat K 1000 * ofNat K (d - a))) +
          ofNat K r * (ofNat K 2709 / ofNat K 1000 + ofNat K 1709 * ofNat K (a + 1) / (ofNat K 1000 * ofNat K (d - (a + 1)))) -
          Lval K =
          ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) +
          (ofNat K (k - r) * (ofNat K 1709 * ofNat K a / (ofNat K 1000 * ofNat K (d - a))) +
           ofNat K r * (ofNat K 1709 * ofNat K (a + 1) / (ofNat K 1000 * ofNat K (d - a - 1)))) := by
        rw [left_distrib, left_distrib, show d - (a + 1) = d - a - 1 by omega]
        unfold Lval
        have hLpart : ofNat K (k - r) * (ofNat K 2709 / ofNat K 1000) +
            ofNat K r * (ofNat K 2709 / ofNat K 1000) - ofNat K 2709 / ofNat K 1000 =
            ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) := by
          rw [← right_distrib, hkr]
          calc ofNat K k * (ofNat K 2709 / ofNat K 1000) - ofNat K 2709 / ofNat K 1000
              = ofNat K k * (ofNat K 2709 / ofNat K 1000) - 1 * (ofNat K 2709 / ofNat K 1000) := by rw [one_mul']
            _ = (ofNat K k - 1) * (ofNat K 2709 / ofNat K 1000) := (sub_mul ..).symm
            _ = ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) := by rw [hk1_sub]
        rw [← hLpart, sub_eq_add_neg, sub_eq_add_neg]
        ac_rfl
      rw [hsplit]
      -- Put all three terms over common denominator `ofNat K denF = 1000 * (d - a) * (d - a - 1)`!
      have hden_eq : ofNat K denF = ofNat K 1000 * ofNat K (d - a) * ofNat K (d - a - 1) := by
        dsimp only [denF]; rw [ofNat_mul, ofNat_mul]
      have ht1 : ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) =
          ofNat K (2709 * (k - 1) * (d - a) * (d - a - 1)) / ofNat K denF := by
        rw [mul_div_assoc, div_eq_div_iff h1000 hdenF_ne, hden_eq,
            ofNat_mul, ofNat_mul, ofNat_mul]; ac_rfl
      have ht2 : ofNat K (k - r) * (ofNat K 1709 * ofNat K a / (ofNat K 1000 * ofNat K (d - a))) =
          ofNat K (1709 * ((k - r) * a * (d - a - 1))) / ofNat K denF := by
        rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero h1000 hda_ne) hdenF_ne, hden_eq,
            ofNat_mul, ofNat_mul, ofNat_mul]; ac_rfl
      have ht3 : ofNat K r * (ofNat K 1709 * ofNat K (a + 1) / (ofNat K 1000 * ofNat K (d - a - 1))) =
          ofNat K (1709 * (r * (a + 1) * (d - a))) / ofNat K denF := by
        rw [mul_div_assoc, div_eq_div_iff (mul_ne_zero h1000 hda1_ne) hdenF_ne, hden_eq,
            ofNat_mul, ofNat_mul, ofNat_mul]; ac_rfl
      rw [ht1, ht2, ht3, ← add_div, ← add_div, ← ofNat_add, ← ofNat_add]
      congr 2; dsimp only [numF]; rw [Nat.mul_add 1709]
    rw [hbal_sub]
    -- Now use `C * L + (numF / denF) / (h / d) ≤ 67579951 / 4510000`
    -- `↔ (numF * d) / (denF * h) ≤ 7651547 / 902000`!
    have hCL : ofNat K 67579951 / ofNat K 4510000 =
        Cval K * Lval K + ofNat K 7651547 / ofNat K 902000 := by
      unfold Cval Lval
      rw [div_mul_div _ _ _ _ (ofNat_ne_zero (by omega)) h1000,
          div_add_div _ _ _ _ (mul_ne_zero (ofNat_ne_zero (by omega)) h1000) (ofNat_ne_zero (by omega)),
          div_eq_div_iff (ofNat_ne_zero (by omega)) (mul_ne_zero (mul_ne_zero (ofNat_ne_zero (by omega)) h1000) (ofNat_ne_zero (by omega)))]
      simp only [← ofNat_mul, ← ofNat_add]
    rw [hCL]
    apply add_le_add_left
    have hdiv_hd : (ofNat K numF / ofNat K denF) / (ofNat K h / ofNat K d) =
        (ofNat K numF * ofNat K d) / (ofNat K denF * ofNat K h) := by
      rw [div_eq_div_iff (ne_of_gt (div_pos hh_pos hd_pos)) (mul_ne_zero hdenF_ne hh_ne)]
      rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_div_iff hdenF_ne hd_ne]
      ac_rfl
    rw [hdiv_hd, div_le_iff (mul_pos hdenF_pos hh_pos), div_mul_eq_mul_div,
        le_div_iff (ofNat_pos (by omega))]
    have hL : ofNat K numF * ofNat K d * ofNat K 902000 = ofNat K (902000 * d * numF) := by
      rw [ofNat_mul, ofNat_mul]; ac_rfl
    have hR : ofNat K 7651547 * (ofNat K denF * ofNat K h) = ofNat K (7651547 * h * denF) := by
      rw [ofNat_mul (7651547 * h) denF, ofNat_mul 7651547 h]; ac_rfl
    rw [hL, hR]
    exact ofNat_le_ofNat hineq
  · rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

/-- Exact attainment of the worst intermediate bound `67579951 / 4510000` at `(d, h) = (17, 41)`. -/
theorem interm_attained_17_41 :
    let d := 17; let h := 41; let k := (h + d / 2 - 1) / (d / 2)
    902000 * d * (2709 * (k - 1) * (d - h / k) * (d - h / k - 1) +
      1709 * ((k - h % k) * (h / k) * (d - h / k - 1) + (h % k) * (h / k + 1) * (d - h / k))) =
    7651547 * h * (1000 * (d - h / k) * (d - h / k - 1)) := by decide

/-! ### Tail Range (`d ≥ 50`, `q = 25/51`) and Asymptotic Range (`d → ∞`, `q = 1/2`) -/

/-- Endpoint check for `G_k(x) ≤ L + B x` at rational `x = xn / xd`, `B = bn / bd`:
    `k * (2709/1000 + (1709/1000) * xn / (k * xd - xn)) ≤ 2709/1000 + (bn / bd) * (xn / xd)`. -/
theorem Gk_le_affine_of_nat_check {k xn xd bn bd : Nat}
    (hk : 1 ≤ k) (hxd : 1 ≤ xd) (hbd : 1 ≤ bd) (hdom : xn < k * xd)
    (hineq : (2709 * (k - 1) * (k * xd - xn) + 1709 * k * xn) * bd * xd ≤
             1000 * bn * xn * (k * xd - xn)) :
    Gk (Lval K) k (ofNat K xn / ofNat K xd) ≤
      Lval K + (ofNat K bn / ofNat K bd) * (ofNat K xn / ofNat K xd) := by
  have hk_pos : (0 : K) < ofNat K k := ofNat_pos (by omega)
  have hk_ne : ofNat K k ≠ 0 := ne_of_gt hk_pos
  have hxd_pos : (0 : K) < ofNat K xd := ofNat_pos (by omega)
  have hxd_ne : ofNat K xd ≠ 0 := ne_of_gt hxd_pos
  have hbd_pos : (0 : K) < ofNat K bd := ofNat_pos (by omega)
  have hbd_ne : ofNat K bd ≠ 0 := ne_of_gt hbd_pos
  have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
  have hrem_pos : (0 : K) < ofNat K (k * xd - xn) := ofNat_pos (by omega)
  have hrem_ne : ofNat K (k * xd - xn) ≠ 0 := ne_of_gt hrem_pos
  -- Compute `Gk L k (xn / xd) - L`
  have hGk_sub : Gk (Lval K) k (ofNat K xn / ofNat K xd) - Lval K =
      ofNat K (2709 * (k - 1) * (k * xd - xn) + 1709 * k * xn) /
        (ofNat K 1000 * ofNat K (k * xd - xn)) := by
    unfold Gk gCost
    rw [Lval_sub_one, div_div _ _ _ hxd_ne hk_ne, mul_comm (ofNat K xd) (ofNat K k)]
    have h1y : 1 - ofNat K xn / (ofNat K k * ofNat K xd) =
        ofNat K (k * xd - xn) / (ofNat K k * ofNat K xd) := by
      rw [← div_self (mul_ne_zero hk_ne hxd_ne), ← sub_div, ← ofNat_mul, ← ofNat_sub (by omega : xn ≤ k * xd)]
    rw [h1y, left_distrib]
    have hLpart : ofNat K k * Lval K - Lval K = ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) := by
      unfold Lval
      calc ofNat K k * (ofNat K 2709 / ofNat K 1000) - ofNat K 2709 / ofNat K 1000
          = ofNat K k * (ofNat K 2709 / ofNat K 1000) - 1 * (ofNat K 2709 / ofNat K 1000) := by rw [one_mul']
        _ = (ofNat K k - 1) * (ofNat K 2709 / ofNat K 1000) := (sub_mul ..).symm
        _ = ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) := by rw [← ofNat_one (K := K), ← ofNat_sub hk]
    have hre : ofNat K k * Lval K + ofNat K k * (ofNat K 1709 / ofNat K 1000 * (ofNat K xn / (ofNat K k * ofNat K xd)) /
        (ofNat K (k * xd - xn) / (ofNat K k * ofNat K xd))) - Lval K =
        (ofNat K k * Lval K - Lval K) + ofNat K k * (ofNat K 1709 / ofNat K 1000 * (ofNat K xn / (ofNat K k * ofNat K xd)) /
        (ofNat K (k * xd - xn) / (ofNat K k * ofNat K xd))) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
    rw [hre, hLpart]
    have hterm2 : ofNat K k * (ofNat K 1709 / ofNat K 1000 * (ofNat K xn / (ofNat K k * ofNat K xd)) /
        (ofNat K (k * xd - xn) / (ofNat K k * ofNat K xd))) =
        ofNat K (1709 * k * xn) / (ofNat K 1000 * ofNat K (k * xd - xn)) := by
      rw [div_mul_div _ _ _ _ h1000 (mul_ne_zero hk_ne hxd_ne), mul_div_assoc (ofNat K k),
          div_eq_div_iff (ne_of_gt (div_pos hrem_pos (mul_pos hk_pos hxd_pos))) (mul_ne_zero h1000 hrem_ne),
          mul_div_assoc (ofNat K k), div_mul_eq_mul_div, mul_div_assoc (ofNat K (1709 * k * xn)),
          div_eq_div_iff (mul_ne_zero h1000 (mul_ne_zero hk_ne hxd_ne)) (mul_ne_zero hk_ne hxd_ne),
          ofNat_mul, ofNat_mul]
      ac_rfl
    have hterm1 : ofNat K (k - 1) * (ofNat K 2709 / ofNat K 1000) =
        ofNat K (2709 * (k - 1) * (k * xd - xn)) / (ofNat K 1000 * ofNat K (k * xd - xn)) := by
      rw [mul_div_assoc, div_eq_div_iff h1000 (mul_ne_zero h1000 hrem_ne), ofNat_mul, ofNat_mul]
      ac_rfl
    rw [hterm1, hterm2, ← add_div, ← ofNat_add]
  -- Move `Lval K` to LHS
  have hgoal : Gk (Lval K) k (ofNat K xn / ofNat K xd) - Lval K ≤
      (ofNat K bn / ofNat K bd) * (ofNat K xn / ofNat K xd) := by
    rw [hGk_sub, div_mul_div _ _ _ _ hbd_ne hxd_ne,
        div_le_iff (mul_pos (ofNat_pos (by omega)) hrem_pos),
        div_mul_eq_mul_div, le_div_iff (mul_pos hbd_pos hxd_pos)]
    have hL : ofNat K (2709 * (k - 1) * (k * xd - xn) + 1709 * k * xn) * (ofNat K bd * ofNat K xd) =
        ofNat K ((2709 * (k - 1) * (k * xd - xn) + 1709 * k * xn) * bd * xd) := by
      rw [ofNat_mul, ofNat_mul]; ac_rfl
    have hR : ofNat K bn * ofNat K xn * (ofNat K 1000 * ofNat K (k * xd - xn)) =
        ofNat K (1000 * bn * xn * (k * xd - xn)) := by
      rw [ofNat_mul, ofNat_mul, ofNat_mul]; ac_rfl
    rw [hL, hR]
    exact ofNat_le_ofNat hineq
  have hadd := add_le_add_left (Lval K) hgoal
  rwa [add_comm (Lval K), sub_add_cancel] at hadd

/-- **Tail Endpoint & Convex Envelope Bound (`native-lower.tex` §4, `q = 25/51`, `B = 421/50`)**:
    For ALL `k ∈ {1, 2, 3, 4, 5, 6}` and ALL `x ∈ [(k - 1)*(25/51), min(k*(25/51), L)]`,
    `G_k(x) ≤ L + (421 / 50) * x`. -/
theorem tail_Gk_bound {k : Nat} {x : K} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hx_lo : ofNat K (25 * (k - 1)) / ofNat K 51 ≤ x)
    (hx_hi_q : x ≤ ofNat K (25 * k) / ofNat K 51)
    (hx_hi_L : x ≤ Lval K) :
    Gk (Lval K) k x ≤ Lval K + (ofNat K 421 / ofNat K 50) * x := by
  have hL : (1 : K) ≤ Lval K := le_of_lt Lval_gt_one
  -- Split by `k ∈ {1, 2, 3, 4, 5, 6}`: for `k ≤ 5`, upper endpoint is `25k/51`; for `k = 6`, upper endpoint is `L = 2709/1000`!
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · -- k = 1: `[0, 25/51]`
    apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- k = 2: `[25/51, 50/51]`
    apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- k = 3: `[50/51, 75/51]`
    apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- k = 4: `[75/51, 100/51]`
    apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- k = 5: `[100/51, 125/51]`
    apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · -- k = 6: `[125/51, 2709/1000]`
    apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_L
      (by unfold Lval; rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)

/-- **Tail Balanced Cost & Inverse-Visibility Bound (`native-lower.tex` §4, ALL `d ≥ 50`)**:
    For EVERY `d ≥ 50` and EVERY `1 ≤ h ≤ ⌊L d⌋`, letting `k = ⌈(h/d) / (25/51)⌉`:
    1. `1 ≤ k ≤ 6`,
    2. Both rounded subgroup sizes `h / k` and (when `h % k > 0`) `h / k + 1` are `≤ d / 2`,
    3. `F_d(h, k) ≤ L + (421/50)(h/d) + 12(L - 1) / 50²`, and
    4. `C * (L + 12(L - 1) / 50²) + 421/50 = 11672881 / 781250 < 15`. -/
theorem tail_balanced_cost_bound {d h : Nat} (hd : 50 ≤ d) (hh1 : 1 ≤ h) (hh2 : h ≤ (2709 * d) / 1000) :
    let k := (51 * h + 25 * d - 1) / (25 * d)
    (1 ≤ k ∧ k ≤ 6) ∧
    (h / k ≤ d / 2 ∧ (0 < h % k → h / k + 1 ≤ d / 2)) ∧
    balancedCost (Lval K) d h k ≤
      Lval K + (ofNat K 421 / ofNat K 50) * (ofNat K h / ofNat K d) +
      ofNat K 12 * (Lval K - 1) / ofNat K 2500 := by
  intro k
  have h51h_le : 51 * h ≤ 6 * (25 * d) := by omega
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have h1 : 1 * (25 * d) ≤ 51 * h + 25 * d - 1 := by omega
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr h1
  have hk6 : k ≤ 6 := by
    dsimp only [k]
    have h1 : 51 * h + 25 * d - 1 < 7 * (25 * d) := by omega
    have hlt := Nat.div_lt_iff_lt_mul (by omega : 0 < 25 * d) |>.mpr h1
    omega
  have hlo_nat : 25 * (k - 1) * d ≤ 51 * h := by
    have h1 : k * (25 * d) ≤ 51 * h + 25 * d - 1 := Nat.div_mul_le_self _ _
    have h2 : (k - 1) * (25 * d) + 25 * d = k * (25 * d) := by
      have : k = (k - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.add_mul, Nat.one_mul]
    have h3 : (k - 1) * (25 * d) = 25 * (k - 1) * d := by ac_rfl
    omega
  have hhi_nat : 51 * h ≤ 25 * k * d := by
    have hdiv := Nat.lt_div_mul_add (a := 51 * h + 25 * d - 1) (b := 25 * d) (by omega)
    have hmul : k * (25 * d) = 25 * k * d := by ac_rfl
    change 51 * h + 25 * d - 1 < k * (25 * d) + 25 * d at hdiv
    rw [hmul] at hdiv
    omega
  -- Prove `51 * (d / 2) ≥ 25 * d` for all `d ≥ 50`!
  have hq_le_half : 25 * d ≤ 51 * (d / 2) := by omega
  -- Hence `h ≤ k * (d / 2)`!
  have hh_le_kH : h ≤ k * (d / 2) := by
    have h1 : 51 * h ≤ 51 * (k * (d / 2)) := by
      calc 51 * h ≤ 25 * k * d := hhi_nat
        _ = k * (25 * d) := by ac_rfl
        _ ≤ k * (51 * (d / 2)) := Nat.mul_le_mul_left k hq_le_half
        _ = 51 * (k * (d / 2)) := by ac_rfl
    omega
  have ha_le : h / k ≤ d / 2 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have ha1_le : 0 < h % k → h / k + 1 ≤ d / 2 := by
    intro hr
    have hdivmod := Nat.div_add_mod h k
    have hlt : k * (h / k) < k * (d / 2) := by omega
    have hlt' : h / k < d / 2 := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hh_half : 2 * h ≤ k * d := by
    have : 2 * (d / 2) ≤ d := by omega
    have h1 : 2 * h ≤ 2 * (k * (d / 2)) := Nat.mul_le_mul_left 2 hh_le_kH
    have h2 : 2 * (k * (d / 2)) = k * (2 * (d / 2)) := by ac_rfl
    have h3 : k * (2 * (d / 2)) ≤ k * d := Nat.mul_le_mul_left k this
    omega
  refine ⟨⟨hk1, hk6⟩, ⟨ha_le, ha1_le⟩, ?_⟩
  have hL : (1 : K) ≤ Lval K := le_of_lt Lval_gt_one
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have h51_pos : (0 : K) < ofNat K 51 := ofNat_pos (by omega)
  have hround := balanced_rounding_bound hL (by omega : 1 ≤ d) hk1 (by omega) (fun hr => by have := ha1_le hr; omega) hh_half
  have hx_lo : ofNat K (25 * (k - 1)) / ofNat K 51 ≤ ofNat K h / ofNat K d := by
    rw [div_le_iff h51_pos, div_mul_eq_mul_div, le_div_iff hd_pos, ← ofNat_mul,
        mul_comm (ofNat K h), ← ofNat_mul]
    exact ofNat_le_ofNat hlo_nat
  have hx_hi_q : ofNat K h / ofNat K d ≤ ofNat K (25 * k) / ofNat K 51 := by
    rw [div_le_iff hd_pos, div_mul_eq_mul_div, le_div_iff h51_pos, mul_comm (ofNat K h),
        ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat hhi_nat
  have hx_hi_L : ofNat K h / ofNat K d ≤ Lval K := by
    unfold Lval
    rw [div_le_iff hd_pos, div_mul_eq_mul_div, le_div_iff (ofNat_pos (by omega)), ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  have hGk := tail_Gk_bound hk1 hk6 hx_lo hx_hi_q hx_hi_L
  -- Bound the rounding error `2(L - 1) k / d² ≤ 12 (L - 1) / 2500`
  have herr : ofNat K 2 * (Lval K - 1) * ofNat K k / (ofNat K d * ofNat K d) ≤
      ofNat K 12 * (Lval K - 1) / ofNat K 2500 := by
    have hnum_le : ofNat K 2 * (Lval K - 1) * ofNat K k ≤ ofNat K 12 * (Lval K - 1) := by
      have h12 : ofNat K 12 * (Lval K - 1) = ofNat K 2 * (Lval K - 1) * ofNat K 6 := by
        have : ofNat K 2 * ofNat K 6 = ofNat K 12 := by rw [← ofNat_mul]
        rw [← this]; ac_rfl
      rw [h12]
      exact mul_le_mul_of_nonneg_left (ofNat_le_ofNat hk6)
        (mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hL))
    have hden_ge : ofNat K 2500 ≤ ofNat K d * ofNat K d := by
      rw [← ofNat_mul]; exact ofNat_le_ofNat (Nat.mul_le_mul hd hd)
    exact le_trans (div_le_div_of_nonneg_right hnum_le (mul_pos hd_pos hd_pos))
      (div_le_div_of_nonneg_left (mul_nonneg (ofNat_nonneg 12) (sub_nonneg.mpr hL))
        (ofNat_pos (by omega)) hden_ge)
  exact le_trans hround (add_le_add hGk herr)

/-- Exact tail inverse visibility bound (`native-lower.tex` §4):
    `C * (L + 12(L - 1)/50²) + 421/50 = 11672881 / 781250 < 15`. -/
theorem tail_inv_vis_lt_15 :
    Cval K * (Lval K + ofNat K 12 * (Lval K - 1) / ofNat K 2500) + ofNat K 421 / ofNat K 50 =
      ofNat K 11672881 / ofNat K 781250 ∧
    ofNat K 11672881 / ofNat K 781250 < ofNat K 15 := by
  constructor
  · unfold Cval
    rw [Lval_sub_one]; unfold Lval
    have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
    have h50 : ofNat K 50 ≠ 0 := ofNat_ne_zero (by omega)
    have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
    have h2500 : ofNat K 2500 ≠ 0 := ofNat_ne_zero (by omega)
    have h781250 : ofNat K 781250 ≠ 0 := ofNat_ne_zero (by omega)
    rw [mul_div_assoc, div_div _ _ _ h1000 h2500,
        div_add_div _ _ _ _ h1000 (mul_ne_zero h1000 h2500),
        div_mul_div _ _ _ _ h5 (mul_ne_zero h1000 (mul_ne_zero h1000 h2500)),
        div_add_div _ _ _ _ (mul_ne_zero h5 (mul_ne_zero h1000 (mul_ne_zero h1000 h2500))) h50,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero h5 (mul_ne_zero h1000 (mul_ne_zero h1000 h2500))) h50) h781250]
    simp only [← ofNat_mul, ← ofNat_add]
  · rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

/-! ### Asymptotic Large-Dimension Bound (`native-lower.tex` §4, `q = 1/2`, `17500 / 259863`) -/

/-- **Asymptotic Convex Envelope Bound (`native-lower.tex` §4, `q = 1/2`, `B = 29217/3500`)**:
    For ALL `k ∈ {1, 2, 3, 4, 5, 6}` and ALL `x ∈ [(k - 1)/2, min(k/2, L)]`,
    `G_k(x) ≤ L + (29217 / 3500) * x` (equality attained at `k = 6, x = 5/2`). -/
theorem asymptotic_Gk_bound {k : Nat} {x : K} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hx_lo : ofNat K (k - 1) / ofNat K 2 ≤ x)
    (hx_hi_q : x ≤ ofNat K k / ofNat K 2)
    (hx_hi_L : x ≤ Lval K) :
    Gk (Lval K) k x ≤ Lval K + (ofNat K 29217 / ofNat K 3500) * x := by
  have hL : (1 : K) ≤ Lval K := le_of_lt Lval_gt_one
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_q
      (by rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
  · apply Gk_affine_of_endpoints hL (by omega) hx_lo hx_hi_L
      (by unfold Lval; rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul]; exact ofNat_lt_ofNat (by decide))
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)
    · exact Gk_le_affine_of_nat_check (by omega) (by omega) (by omega) (by decide) (by decide)

/-- Exact asymptotic inverse visibility identity (`native-lower.tex` Theorem 1 & §4):
    `C * L + 29217 / 3500 = 259863 / 17500` (giving `liminf u_d ≥ 17500 / 259863 > 1 / 15`). -/
theorem asymptotic_inv_vis_eq :
    Cval K * Lval K + ofNat K 29217 / ofNat K 3500 = ofNat K 259863 / ofNat K 17500 ∧
    1 / ofNat K 15 < ofNat K 17500 / ofNat K 259863 := by
  constructor
  · unfold Cval Lval
    have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
    have h1000 : ofNat K 1000 ≠ 0 := ofNat_ne_zero (by omega)
    have h3500 : ofNat K 3500 ≠ 0 := ofNat_ne_zero (by omega)
    have h17500 : ofNat K 17500 ≠ 0 := ofNat_ne_zero (by omega)
    rw [div_mul_div _ _ _ _ h5 h1000,
        div_add_div _ _ _ _ (mul_ne_zero h5 h1000) h3500,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero h5 h1000) h3500) h17500]
    simp only [← ofNat_mul, ← ofNat_add]
  · rw [div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div,
        lt_div_iff (ofNat_pos (by omega)), one_mul', ← ofNat_mul]
    exact ofNat_lt_ofNat (by decide)

end BalancedCost

end FlaggedPOVM
