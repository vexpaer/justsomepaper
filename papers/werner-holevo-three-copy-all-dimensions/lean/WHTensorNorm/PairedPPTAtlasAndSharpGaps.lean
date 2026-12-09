import WHTensorNorm.RatBasic

/-!
# Paired PPT Chambers, Atlas Exhaustion, Qubit Endpoint, and Sharp Five-Factor Gap

Standalone, zero-dependency Lean 4.33.1 formalization of the four companion papers
`mixed-ppt-five-chambers/five-ppt-chambers.tex` (v1.29.0),
`mixed-ppt-paired-atlas/paired-ppt-atlas.tex` (v1.30.0),
`mixed-ppt-paired-qubit/paired-ppt-qubit-endpoint.tex` (v1.31.0), and
`mixed-ppt-sharp-gap/sharp-five-factor-ppt-gap.tex` (v1.32.0):

* **Section 0**: `Lean.Grind.CommRing` bridge over `[OrderedField K]`, ordered-field
  arithmetic helpers, and general finite-dimensional linear programming weak & strong
  duality (`lp_weak_duality`, `lp_strong_duality_certificate`).
* **Section 1 (v1.29.0)**: Five-factor paired PPT chambers `(D, b, b, d, d)`:
  exact chamber thresholds `0 < r1 < r2 < r3 < r4 < x`, exact gap identities,
  strict positivity of all four chamber weights `a1, a2, a3, a4`, boundary continuity
  of the 5-chamber PPT denominator, exact rational evaluations at `(D, 9, 9, 3, 3)`
  for `D = 60, 12, 9`, and pair-averaged orbit matrix determinant `det(L(v)) = 4`.
* **Section 2 (v1.30.0)**: Paired PPT atlas thresholds `A, B, H, K` and switch
  polynomial `f`, complete natural-number domain exhaustion for all `D ≥ b ≥ d ≥ 3`,
  and exact finite exception count `264 + 330 = 594`.
* **Section 3 (v1.31.0)**: Qubit endpoint `(D, b, b, 2, 2)`: exact thresholds
  `0 < r1 < r2 < r3 < x` and weights `a1, a2, a3 > 0` for `0 < x ≤ 1/6`, finite
  exception count `202`, and isotropic constraint equivalence.
* **Section 4 (v1.32.0)**: Sharp five-factor PPT gap `h_P / h_S ≥ 96/89`:
  complete 6-sector `(b, b, 2, 2, 2)` LP primal-dual optimality certificates across
  all three regimes (`1/4 ≤ x ≤ 1/3`, `1/8 ≤ x ≤ 1/4`, `0 < x ≤ 1/8`), exact
  minimum `h_P(3, 3, 2, 2, 2) = 4/89` and ratio `96/89`, zero-calculus algebraic
  monotonicity of `(1 - x)(1 + K(1 + 2x)^2)`, and strict `> 96/89` verification
  of every non-extremal branch bound.
-/

namespace WHTensorNorm

open OrderedField

-- ============================================================================
-- Section 0: CommRing Bridge for `grind`, Helpers & General Finite LP Duality
-- ============================================================================

section GrindBridge

/-- Power by repeated multiplication over `OrderedField K`. -/
def fpow {K : Type} [OrderedField K] (a : K) : Nat → K
  | 0 => 1
  | n + 1 => fpow a n * a

/-- Instance-reducible `Lean.Grind.CommRing` bridge for `OrderedField K`, enabling
`grind` to close arbitrary polynomial identities with zero external dependencies. -/
@[instance_reducible]
def orderedFieldGrindCommRing {K : Type} [inst : OrderedField K] : Lean.Grind.CommRing K where
  toAdd := inst.toAdd
  toMul := inst.toMul
  toNeg := inst.toNeg
  toSub := inst.toSub
  natCast := ⟨ofNat K⟩
  ofNat n := ⟨match n with | 0 => 0 | 1 => 1 | k => ofNat K k⟩
  nsmul := ⟨fun n a => ofNat K n * a⟩
  npow := ⟨fpow⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul'
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    cases n with
    | zero => exact (zero_add (1 : K)).symm
    | succ k =>
      cases k with
      | zero =>
        change (0 : K) + 1 + 1 = 1 + 1
        rw [zero_add']
      | succ m =>
        show ofNat K (m + 2 + 1) = ofNat K (m + 2) + 1
        rw [ofNat_add, ofNat_one]
  ofNat_eq_natCast n := by
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact ofNat_one.symm
      | succ m => rfl
  nsmul_eq_natCast_mul _ _ := rfl
  intCast := ⟨ofInt K⟩
  zsmul := ⟨fun z a => ofInt K z * a⟩
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul z a := by
    show ofInt K (-z) * a = -(ofInt K z * a)
    rw [ofInt_neg, neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat n := by
    cases n with
    | zero => exact ofInt_zero
    | succ k =>
      cases k with
      | zero => exact ofInt_one
      | succ m => rfl
  intCast_neg z := ofInt_neg z
  mul_comm := mul_comm

attribute [local instance] orderedFieldGrindCommRing

variable {K : Type} [OrderedField K]

theorem of_add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have := add_le_add ha hb
  rwa [add_zero] at this

theorem of_add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 := add_lt_add_left a hb
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem of_add_pos_of_nonneg_of_pos {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) :
    (0 : K) < a + b := by
  have h1 := add_lt_add_left a hb
  rw [add_zero] at h1
  exact lt_of_le_of_lt ha h1

theorem of_add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) :
    (0 : K) < a + b := by
  rw [add_comm]
  exact of_add_pos_of_nonneg_of_pos hb ha

/-- Exact rational comparison over any ordered field `K`:
`a / b < c / d` whenever `b > 0`, `d > 0`, and `a * d < c * b` in `Nat`. -/
theorem ofNat_div_lt_ofNat_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    ofNat K a / ofNat K b < ofNat K c / ofNat K d := by
  rw [div_lt_iff (ofNat_pos hb), div_mul_eq_mul_div, lt_div_iff (ofNat_pos hd)]
  rw [← ofNat_mul, ← ofNat_mul]
  exact ofNat_lt_ofNat h

/-- Exact `1 / n < 1` for `1 < n`. -/
theorem one_div_ofNat_lt_one {n : Nat} (hn : 1 < n) :
    (1 : K) / ofNat K n < 1 := by
  rw [div_lt_iff (ofNat_pos (by omega)), one_mul', ← ofNat_one]
  exact ofNat_lt_ofNat hn

/-- Exact `k * (1 / n) < 1` for `k < n`. -/
theorem ofNat_mul_one_div_lt_one {k n : Nat} (hkn : k < n) :
    ofNat K k * (1 / ofNat K n) < 1 := by
  rw [mul_div_assoc, mul_one, div_lt_iff (ofNat_pos (by omega)), one_mul']
  exact ofNat_lt_ofNat hkn

/-- Exact `n * x ≤ 1` from `x ≤ 1 / n`. -/
theorem ofNat_mul_le_one_of_le_inv {x : K} {n : Nat} (hn : 0 < n) (hx : x ≤ 1 / ofNat K n) :
    ofNat K n * x ≤ 1 := by
  have := mul_le_mul_of_nonneg_left hx (ofNat_nonneg n)
  rwa [mul_div_assoc, mul_one, div_self (ofNat_ne_zero hn)] at this

/-- Exact `1 ≤ n * x` from `1 / n ≤ x`. -/
theorem one_le_ofNat_mul_of_inv_le {x : K} {n : Nat} (hn : 0 < n) (hx : 1 / ofNat K n ≤ x) :
    (1 : K) ≤ ofNat K n * x := by
  have := mul_le_mul_of_nonneg_left hx (ofNat_nonneg n)
  rwa [mul_div_assoc, mul_one, div_self (ofNat_ne_zero hn)] at this

end GrindBridge

attribute [local instance] orderedFieldGrindCommRing

section GeneralLPDuality

variable {K : Type} [OrderedField K]

/-- Double finite sum swap: `∑_i ∑_j f i j = ∑_j ∑_i f i j`. -/
theorem fsum_comm : (m n : Nat) → (f : Fin m → Fin n → K) →
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j))
  | 0, n, _ => by
      simp only [fsum]
      symm
      exact fsum_zero n
  | m + 1, n, f => by
      simp only [fsum]
      rw [fsum_comm m n (fun i j => f i.castSucc j)]
      rw [← fsum_add]

/-- Splitting off index `0` from `fsum (n + 1)`. -/
theorem fsum_succ_zero : (n : Nat) → (f : Fin (n + 1) → K) →
    fsum (n + 1) f = f 0 + fsum n (fun j => f j.succ)
  | 0, f => by
      simp only [fsum, zero_add', add_zero]
      rfl
  | n + 1, f => by
      change fsum (n + 1) (fun k => f k.castSucc) + f (Fin.last (n + 1)) =
        f 0 + (fsum n (fun j => f j.succ.castSucc) + f (Fin.last (n + 1)))
      rw [fsum_succ_zero n (fun k => f k.castSucc), add_assoc]
      rfl

/-- General finite-dimensional LP weak duality:
for `M : Fin m → Fin (n + 1) → K`, `w q : Fin (n + 1) → K`, `lam : Fin m → K`,
if `q 0 = 1`, `q ≥ 0`, `M q ≥ 0`, `lam ≥ 0`, and reduced costs
`w j - (M^T lam) j ≥ 0` for all `j ≠ 0`, then
`w 0 - (M^T lam) 0 ≤ w^T q`. -/
theorem lp_weak_duality {m n : Nat}
    (M : Fin m → Fin (n + 1) → K)
    (w q : Fin (n + 1) → K)
    (lam : Fin m → K)
    (hq0 : q 0 = 1)
    (hq_nonneg : ∀ j : Fin n, (0 : K) ≤ q j.succ)
    (hMq : ∀ i : Fin m, (0 : K) ≤ fsum (n + 1) (fun j => M i j * q j))
    (hlam : ∀ i : Fin m, (0 : K) ≤ lam i)
    (hrc : ∀ j : Fin n, (0 : K) ≤ w j.succ - fsum m (fun i => M i j.succ * lam i)) :
    w 0 - fsum m (fun i => M i 0 * lam i) ≤ fsum (n + 1) (fun j => w j * q j) := by
  have h1 : (0 : K) ≤ fsum m (fun i => lam i * fsum (n + 1) (fun j => M i j * q j)) := by
    apply fsum_nonneg
    intro i
    exact mul_nonneg (hlam i) (hMq i)
  have h2 : (0 : K) ≤ fsum n (fun j => (w j.succ - fsum m (fun i => M i j.succ * lam i)) * q j.succ) := by
    apply fsum_nonneg
    intro j
    exact mul_nonneg (hrc j) (hq_nonneg j)
  have hswap :
      fsum m (fun i => lam i * fsum (n + 1) (fun j => M i j * q j)) =
      fsum (n + 1) (fun j => fsum m (fun i => M i j * lam i) * q j) := by
    calc fsum m (fun i => lam i * fsum (n + 1) (fun j => M i j * q j))
        = fsum m (fun i => fsum (n + 1) (fun j => lam i * (M i j * q j))) := by
            apply fsum_congr; intro i; exact (fsum_mul_left (n + 1) (lam i) _).symm
      _ = fsum (n + 1) (fun j => fsum m (fun i => lam i * (M i j * q j))) :=
            fsum_comm m (n + 1) _
      _ = fsum (n + 1) (fun j => fsum m (fun i => (M i j * lam i) * q j)) := by
            apply fsum_congr; intro j; apply fsum_congr; intro i
            rw [← mul_assoc, mul_comm (lam i) (M i j)]
      _ = fsum (n + 1) (fun j => fsum m (fun i => M i j * lam i) * q j) := by
            apply fsum_congr; intro j; exact fsum_mul_right m _ (q j)
  have hsplit :
      fsum (n + 1) (fun j => w j * q j) -
        fsum (n + 1) (fun j => fsum m (fun i => M i j * lam i) * q j) =
      (w 0 - fsum m (fun i => M i 0 * lam i)) +
        fsum n (fun j => (w j.succ - fsum m (fun i => M i j.succ * lam i)) * q j.succ) := by
    rw [← fsum_sub]
    have hcongr :
        fsum (n + 1) (fun j => w j * q j - fsum m (fun i => M i j * lam i) * q j) =
        fsum (n + 1) (fun j => (w j - fsum m (fun i => M i j * lam i)) * q j) := by
      apply fsum_congr; intro j; exact (sub_mul _ _ _).symm
    rw [hcongr, fsum_succ_zero, hq0, mul_one]
  have hdiff :
      fsum (n + 1) (fun j => w j * q j) - (w 0 - fsum m (fun i => M i 0 * lam i)) =
      fsum m (fun i => lam i * fsum (n + 1) (fun j => M i j * q j)) +
        fsum n (fun j => (w j.succ - fsum m (fun i => M i j.succ * lam i)) * q j.succ) := by
    rw [hswap]
    grind
  exact sub_nonneg.mp (by rw [hdiff]; exact of_add_nonneg h1 h2)

/-- Strong duality certificate: if `(q_star, lam_star)` are primal/dual feasible and
achieve equal objective value `v`, then `v` is both achieved by `q_star` and is a
global lower bound on `w^T q` for every primal-feasible `q`. -/
theorem lp_strong_duality_certificate {m n : Nat}
    (M : Fin m → Fin (n + 1) → K)
    (w q_star : Fin (n + 1) → K)
    (lam_star : Fin m → K)
    (v : K)
    (hlam : ∀ i : Fin m, (0 : K) ≤ lam_star i)
    (hrc : ∀ j : Fin n, (0 : K) ≤ w j.succ - fsum m (fun i => M i j.succ * lam_star i))
    (hdual_eq : w 0 - fsum m (fun i => M i 0 * lam_star i) = v)
    (hprimal_eq : fsum (n + 1) (fun j => w j * q_star j) = v) :
    fsum (n + 1) (fun j => w j * q_star j) = v ∧
    ∀ q : Fin (n + 1) → K,
      q 0 = 1 →
      (∀ j : Fin n, (0 : K) ≤ q j.succ) →
      (∀ i : Fin m, (0 : K) ≤ fsum (n + 1) (fun j => M i j * q j)) →
      v ≤ fsum (n + 1) (fun j => w j * q j) := by
  refine ⟨hprimal_eq, ?_⟩
  intro q hq0 hqn hMq
  rw [← hdual_eq]
  exact lp_weak_duality M w q lam_star hq0 hqn hMq hlam hrc

end GeneralLPDuality

-- ============================================================================
-- Section 1: Five-Factor Paired PPT Chambers (v1.29.0)
-- ============================================================================

section FivePPTChambers

variable {K : Type} [OrderedField K]

/-- `P = x^2 y^2`. -/
def fiveP (x y : K) : K := x * x * (y * y)

/-- `E = 1 + 2x + y^2`. -/
def fiveE (x y : K) : K := 1 + ofNat K 2 * x + y * y

/-- `Q = (1 + 2x)^2 (1 + 2y)^2`. -/
def fiveQ (x y : K) : K :=
  (1 + ofNat K 2 * x) * (1 + ofNat K 2 * x) *
  ((1 + ofNat K 2 * y) * (1 + ofNat K 2 * y))

/-- Chamber thresholds `r1, r2, r3, r4` for `(D, b, b, d, d)` with `x = 1/b, y = 1/d`. -/
def fiveR1 (x y : K) : K := fiveP x y
def fiveR2 (x y : K) : K := x * x * y
def fiveR3 (x y : K) : K := x * (y * y)
def fiveR4 (x y : K) : K := (x * x * (1 + y * y) + ofNat K 2 * x * (y * y)) / fiveE x y

/-- Chamber weights `a1, a2, a3, a4`. -/
def fiveA1 (x y : K) : K := ofNat K 16 * fiveP x y
def fiveA2 (x y : K) : K := ofNat K 8 * (x * x) * (1 - ofNat K 2 * y) * (1 + y)
def fiveA3 (x y : K) : K := ofNat K 8 * x * (1 + x) * (ofNat K 2 * y - ofNat K 2 * (y * y) - x)
def fiveA4 (x y : K) : K := ofNat K 4 * (x * x) * fiveE x y

/-- Pair-averaged orbit matrix `L(v, i, j)` for `i, j ∈ {0, 1, 2}`. -/
def pairOrbitL (v : K) (i j : Fin 3) : K :=
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => v - 1
  | 0, 2 => (v - 1) * (v - 1)
  | 1, 0 => 1
  | 1, 1 => v
  | 1, 2 => v * v - 1
  | 2, 0 => 1
  | 2, 1 => v + 1
  | _, _ => (v + 1) * (v + 1)

/-- The determinant of the 3×3 pair-averaged orbit matrix `L(v)` is identically `4`. -/
theorem pairOrbitL_det_eq_four (v : K) :
    pairOrbitL v 0 0 * (pairOrbitL v 1 1 * pairOrbitL v 2 2 - pairOrbitL v 1 2 * pairOrbitL v 2 1) -
    pairOrbitL v 0 1 * (pairOrbitL v 1 0 * pairOrbitL v 2 2 - pairOrbitL v 1 2 * pairOrbitL v 2 0) +
    pairOrbitL v 0 2 * (pairOrbitL v 1 0 * pairOrbitL v 2 1 - pairOrbitL v 1 1 * pairOrbitL v 2 0) =
    ofNat K 4 := by
  simp only [pairOrbitL, ofNat]
  grind

/-- Exact denominator positivity `fiveE x y > 0` for `x > 0, y > 0`. -/
theorem fiveE_pos {x y : K} (hx : (0 : K) < x) (hy : (0 : K) < y) :
    (0 : K) < fiveE x y := by
  unfold fiveE
  exact of_add_pos (of_add_pos zero_lt_one (mul_pos (ofNat_pos (by omega)) hx)) (mul_pos hy hy)

/-- Exact algebraic gap `r4 - r3 = x (x + y^2) (1 - y^2) / E`. -/
theorem fiveR4_sub_fiveR3 {x y : K} (hE : fiveE x y ≠ 0) :
    fiveR4 x y - fiveR3 x y =
    x * (x + y * y) * (1 - y * y) / fiveE x y := by
  unfold fiveR4 fiveR3
  have h1 : x * (y * y) = (x * (y * y) * fiveE x y) / fiveE x y := (mul_div_cancel hE).symm
  rw [h1, ← sub_div]
  congr 1
  unfold fiveE
  simp only [ofNat]
  grind

/-- Exact algebraic gap `x - r4 = x (1 + x) (1 - y^2) / E`. -/
theorem x_sub_fiveR4 {x y : K} (hE : fiveE x y ≠ 0) :
    x - fiveR4 x y =
    x * (1 + x) * (1 - y * y) / fiveE x y := by
  have hmul : (x - fiveR4 x y) * fiveE x y = x * (1 + x) * (1 - y * y) := by
    unfold fiveR4
    rw [sub_mul, div_mul_cancel hE]
    unfold fiveE
    simp only [ofNat]
    grind
  have := congrArg (· / fiveE x y) hmul
  rwa [mul_div_cancel hE] at this

/-- Strict ordering `0 < r1 < r2 < r3 < r4 < x` for `0 < y ≤ 1/3`, `0 < x ≤ y^2`. -/
theorem five_chamber_thresholds_ordered {x y : K}
    (hy0 : (0 : K) < y) (hy1 : y ≤ 1 / ofNat K 3)
    (hx0 : (0 : K) < x) (hxy : x ≤ y * y) :
    (0 : K) < fiveR1 x y ∧
    fiveR1 x y < fiveR2 x y ∧
    fiveR2 x y < fiveR3 x y ∧
    fiveR3 x y < fiveR4 x y ∧
    fiveR4 x y < x := by
  have hy_lt1 : y < 1 := lt_of_le_of_lt hy1 (one_div_ofNat_lt_one (by omega))
  have h1my : (0 : K) < 1 - y := sub_pos.mpr hy_lt1
  have hy2_lt1 : y * y < 1 := by
    have := mul_lt_mul_of_pos_left hy_lt1 hy0
    rw [mul_one] at this
    exact lt_trans this hy_lt1
  have h1my2 : (0 : K) < 1 - y * y := sub_pos.mpr hy2_lt1
  have hx_lt_y : x < y := by
    have h1 : y * y < y := by
      have := mul_lt_mul_of_pos_left hy_lt1 hy0
      rwa [mul_one] at this
    exact lt_of_le_of_lt hxy h1
  have hE_pos : (0 : K) < fiveE x y := fiveE_pos hx0 hy0
  have hE_ne : fiveE x y ≠ 0 := ne_of_gt hE_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fiveR1 fiveP
    exact mul_pos (mul_pos hx0 hx0) (mul_pos hy0 hy0)
  · apply sub_pos.mp
    have hid : fiveR2 x y - fiveR1 x y = x * x * y * (1 - y) := by
      unfold fiveR2 fiveR1 fiveP; grind
    rw [hid]
    exact mul_pos (mul_pos (mul_pos hx0 hx0) hy0) h1my
  · apply sub_pos.mp
    have hid : fiveR3 x y - fiveR2 x y = x * y * (y - x) := by
      unfold fiveR3 fiveR2; grind
    rw [hid]
    exact mul_pos (mul_pos hx0 hy0) (sub_pos.mpr hx_lt_y)
  · apply sub_pos.mp
    rw [fiveR4_sub_fiveR3 hE_ne]
    exact div_pos (mul_pos (mul_pos hx0 (of_add_pos hx0 (mul_pos hy0 hy0))) h1my2) hE_pos
  · apply sub_pos.mp
    rw [x_sub_fiveR4 hE_ne]
    exact div_pos (mul_pos (mul_pos hx0 (of_add_pos zero_lt_one hx0)) h1my2) hE_pos

/-- Strict positivity of all four chamber weights `a1, a2, a3, a4` for
`0 < y ≤ 1/3`, `0 < x ≤ y^2`. -/
theorem five_chamber_weights_pos {x y : K}
    (hy0 : (0 : K) < y) (hy1 : y ≤ 1 / ofNat K 3)
    (hx0 : (0 : K) < x) (hxy : x ≤ y * y) :
    (0 : K) < fiveA1 x y ∧
    (0 : K) < fiveA2 x y ∧
    (0 : K) < fiveA3 x y ∧
    (0 : K) < fiveA4 x y := by
  have h2y_lt1 : ofNat K 2 * y < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy1 (ofNat_nonneg 2)) (ofNat_mul_one_div_lt_one (by omega))
  have h3y_le1 : ofNat K 3 * y ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) hy1
  have h2m3y : (1 : K) ≤ ofNat K 2 - ofNat K 3 * y := by
    have hsub : (0 : K) ≤ 1 - ofNat K 3 * y := sub_nonneg.mpr h3y_le1
    have hid : ofNat K 2 - ofNat K 3 * y - 1 = 1 - ofNat K 3 * y := by simp only [ofNat]; grind
    exact sub_nonneg.mp (by rw [hid]; exact hsub)
  have hfactor : y ≤ ofNat K 2 * y - ofNat K 2 * (y * y) - x := by
    have h1 : y * (ofNat K 2 - ofNat K 3 * y) ≤ ofNat K 2 * y - ofNat K 2 * (y * y) - x := by
      apply sub_nonneg.mp
      have hid : ofNat K 2 * y - ofNat K 2 * (y * y) - x - y * (ofNat K 2 - ofNat K 3 * y) =
          y * y - x := by simp only [ofNat]; grind
      rw [hid]
      exact sub_nonneg.mpr hxy
    have h2 : y ≤ y * (ofNat K 2 - ofNat K 3 * y) := by
      have := mul_le_mul_of_nonneg_left h2m3y (le_of_lt hy0)
      rwa [mul_one] at this
    exact le_trans h2 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fiveA1 fiveP
    exact mul_pos (ofNat_pos (by omega)) (mul_pos (mul_pos hx0 hx0) (mul_pos hy0 hy0))
  · unfold fiveA2
    exact mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) (mul_pos hx0 hx0))
      (sub_pos.mpr h2y_lt1)) (of_add_pos zero_lt_one hy0)
  · unfold fiveA3
    exact mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) hx0) (of_add_pos zero_lt_one hx0))
      (lt_of_lt_of_le hy0 hfactor)
  · unfold fiveA4
    exact mul_pos (mul_pos (ofNat_pos (by omega)) (mul_pos hx0 hx0)) (fiveE_pos hx0 hy0)

/-- The 5-chamber PPT denominator `L_k(x, y, z)` for chambers `k = 1..5`. -/
def fiveChamberL1 (x y z : K) : K :=
  (1 - x) * (1 - x) * ((1 - y) * (1 - y)) * (fiveQ x y + 1 - ofNat K 2 * z)
def fiveChamberL2 (x y z : K) : K :=
  fiveChamberL1 x y z + fiveA1 x y * (z - fiveR1 x y)
def fiveChamberL3 (x y z : K) : K :=
  fiveChamberL2 x y z + fiveA2 x y * (z - fiveR2 x y)
def fiveChamberL4 (x y z : K) : K :=
  fiveChamberL3 x y z + fiveA3 x y * (z - fiveR3 x y)
def fiveChamberL5 (x y z : K) : K :=
  fiveChamberL4 x y z + fiveA4 x y * (z - fiveR4 x y)

/-- Exact continuity across all four chamber boundaries `z = r1, r2, r3, r4`. -/
theorem five_chamber_boundary_continuity (x y : K) :
    fiveChamberL2 x y (fiveR1 x y) = fiveChamberL1 x y (fiveR1 x y) ∧
    fiveChamberL3 x y (fiveR2 x y) = fiveChamberL2 x y (fiveR2 x y) ∧
    fiveChamberL4 x y (fiveR3 x y) = fiveChamberL3 x y (fiveR3 x y) ∧
    fiveChamberL5 x y (fiveR4 x y) = fiveChamberL4 x y (fiveR4 x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fiveChamberL2; rw [sub_self, mul_zero, add_zero]
  · unfold fiveChamberL3; rw [sub_self, mul_zero, add_zero]
  · unfold fiveChamberL4; rw [sub_self, mul_zero, add_zero]
  · unfold fiveChamberL5; rw [sub_self, mul_zero, add_zero]

/-- Exact evaluations of the 5-chamber PPT overlap `(1-z)(1-x)^2(1-y)^2 / L_k`
at `(D, 9, 9, 3, 3)` (`x = 1/9, y = 1/3`) over any ordered field `K`:
`D = 60` (Chamber 4, `1/81 < 1/60 < 7/243`) `= 12744/66391`,
`D = 12` (Chamber 5, `7/243 < 1/12 < 1/9`) `= 528/2923`,
`D = 9` (Chamber 5, `z = 1/9`) `= 16/91`. -/
theorem five_chamber_concrete_9_9_3_3 :
    let x : K := 1 / ofNat K 9
    let y : K := 1 / ofNat K 3
    let num (z : K) : K := (1 - z) * ((1 - x) * (1 - x)) * ((1 - y) * (1 - y))
    num (1 / ofNat K 60) / fiveChamberL4 x y (1 / ofNat K 60) =
      ofNat K 12744 / ofNat K 66391 ∧
    num (1 / ofNat K 12) / fiveChamberL5 x y (1 / ofNat K 12) =
      ofNat K 528 / ofNat K 2923 ∧
    num (1 / ofNat K 9) / fiveChamberL5 x y (1 / ofNat K 9) =
      ofNat K 16 / ofNat K 91 := by
  intro x y num
  have hx9 : ofNat K 9 * x = 1 := by
    change ofNat K 9 * (1 / ofNat K 9) = 1
    rw [mul_div_assoc, mul_one, div_self (ofNat_ne_zero (by omega))]
  have hy3 : ofNat K 3 * y = 1 := by
    change ofNat K 3 * (1 / ofNat K 3) = 1
    rw [mul_div_assoc, mul_one, div_self (ofNat_ne_zero (by omega))]
  have h3ne : ofNat K 3 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h9ne : ofNat K 9 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h12ne : ofNat K 12 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h60ne : ofNat K 60 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h243ne : ofNat K 243 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h729ne : ofNat K 729 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h729 : ofNat K 729 = ofNat K 9 * ofNat K 9 * (ofNat K 3 * ofNat K 3) := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  have hr1_eq : fiveR1 x y = 1 / ofNat K 729 := by
    have hmul : fiveR1 x y * ofNat K 729 = 1 := by
      unfold fiveR1 fiveP; rw [h729]
      have : x * x * (y * y) * (ofNat K 9 * ofNat K 9 * (ofNat K 3 * ofNat K 3)) =
          (ofNat K 9 * x) * (ofNat K 9 * x) * ((ofNat K 3 * y) * (ofNat K 3 * y)) := by grind
      rw [this, hx9, hy3, mul_one, mul_one]
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have hr2_eq : fiveR2 x y = ofNat K 3 / ofNat K 729 := by
    have hmul : fiveR2 x y * ofNat K 729 = ofNat K 3 := by
      unfold fiveR2; rw [h729]
      have : x * x * y * (ofNat K 9 * ofNat K 9 * (ofNat K 3 * ofNat K 3)) =
          (ofNat K 9 * x) * (ofNat K 9 * x) * (ofNat K 3 * y) * ofNat K 3 := by grind
      rw [this, hx9, hy3, mul_one, mul_one, one_mul']
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have hr3_eq : fiveR3 x y = ofNat K 9 / ofNat K 729 := by
    have hmul : fiveR3 x y * ofNat K 729 = ofNat K 9 := by
      unfold fiveR3; rw [h729]
      have : x * (y * y) * (ofNat K 9 * ofNat K 9 * (ofNat K 3 * ofNat K 3)) =
          (ofNat K 9 * x) * ((ofNat K 3 * y) * (ofNat K 3 * y)) * ofNat K 9 := by grind
      rw [this, hx9, hy3, mul_one, mul_one, one_mul']
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have hE_eq : fiveE x y = ofNat K 4 / ofNat K 3 := by
    unfold fiveE
    have hmul : (1 + ofNat K 2 * x + y * y) * ofNat K 9 = ofNat K 12 := by
      have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
      have hid : (1 + ofNat K 2 * x + y * y) * ofNat K 9 =
          ofNat K 9 + ofNat K 2 * (ofNat K 9 * x) + (ofNat K 3 * y) * (ofNat K 3 * y) := by
        rw [h9]; grind
      rw [hid, hx9, hy3, mul_one, mul_one, ← ofNat_one, ← ofNat_add, ← ofNat_add]
    have hdiv := congrArg (· / ofNat K 9) hmul
    rw [mul_div_cancel h9ne] at hdiv
    rw [hdiv]
    exact (div_eq_div_iff h9ne h3ne).mpr (by simp only [← ofNat_mul])
  have hr4_eq : fiveR4 x y = ofNat K 21 / ofNat K 729 := by
    unfold fiveR4; rw [hE_eq]
    have hnum : (x * x * (1 + y * y) + ofNat K 2 * x * (y * y)) * ofNat K 729 = ofNat K 28 := by
      have hid : (x * x * (1 + y * y) + ofNat K 2 * x * (y * y)) * ofNat K 729 =
          (ofNat K 9 * x) * (ofNat K 9 * x) * (ofNat K 3 * ofNat K 3 + (ofNat K 3 * y) * (ofNat K 3 * y)) +
          ofNat K 2 * ofNat K 9 * (ofNat K 9 * x) * ((ofNat K 3 * y) * (ofNat K 3 * y)) := by
        rw [h729]; grind
      rw [hid, hx9, hy3]; simp only [ofNat]; grind
    have hnum_eq : x * x * (1 + y * y) + ofNat K 2 * x * (y * y) = ofNat K 28 / ofNat K 729 := by
      have := congrArg (· / ofNat K 729) hnum
      rwa [mul_div_cancel h729ne] at this
    rw [hnum_eq]
    have h43ne : ofNat K 4 / ofNat K 3 ≠ (0 : K) :=
      ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
    apply (div_eq_div_iff h43ne h729ne).mpr
    rw [div_mul_cancel h729ne, mul_div_assoc]
    have := congrArg (· / ofNat K 3) (show ofNat K 28 * ofNat K 3 = ofNat K 21 * ofNat K 4 by
      simp only [← ofNat_mul])
    rwa [mul_div_cancel h3ne] at this
  have hQ_eq : fiveQ x y = ofNat K 3025 / ofNat K 729 := by
    unfold fiveQ
    have hmul : fiveQ x y * ofNat K 729 = ofNat K 3025 := by
      unfold fiveQ
      have hid : (1 + ofNat K 2 * x) * (1 + ofNat K 2 * x) *
          ((1 + ofNat K 2 * y) * (1 + ofNat K 2 * y)) * ofNat K 729 =
          (ofNat K 9 + ofNat K 2 * (ofNat K 9 * x)) * (ofNat K 9 + ofNat K 2 * (ofNat K 9 * x)) *
          ((ofNat K 3 + ofNat K 2 * (ofNat K 3 * y)) * (ofNat K 3 + ofNat K 2 * (ofNat K 3 * y))) := by
        rw [h729]; grind
      rw [hid, hx9, hy3, mul_one]
      simp only [← ofNat_add, ← ofNat_mul]
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have h1x1y : (1 - x) * (1 - x) * ((1 - y) * (1 - y)) = ofNat K 256 / ofNat K 729 := by
    have hmul : (1 - x) * (1 - x) * ((1 - y) * (1 - y)) * ofNat K 729 = ofNat K 256 := by
      have hid : (1 - x) * (1 - x) * ((1 - y) * (1 - y)) * ofNat K 729 =
          (ofNat K 9 - ofNat K 9 * x) * (ofNat K 9 - ofNat K 9 * x) *
          ((ofNat K 3 - ofNat K 3 * y) * (ofNat K 3 - ofNat K 3 * y)) := by
        rw [h729]; grind
      rw [hid, hx9, hy3, ← ofNat_one, ← ofNat_sub (by omega), ← ofNat_sub (by omega)]
      simp only [← ofNat_mul]
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have hA1 : fiveA1 x y = ofNat K 16 / ofNat K 729 := by
    unfold fiveA1; change ofNat K 16 * fiveR1 x y = ofNat K 16 / ofNat K 729
    rw [hr1_eq, mul_div_assoc, mul_one]
  have hA2 : fiveA2 x y = ofNat K 32 / ofNat K 729 := by
    have hmul : fiveA2 x y * ofNat K 729 = ofNat K 32 := by
      unfold fiveA2
      have hid : ofNat K 8 * (x * x) * (1 - ofNat K 2 * y) * (1 + y) * ofNat K 729 =
          ofNat K 8 * ((ofNat K 9 * x) * (ofNat K 9 * x)) *
          (ofNat K 3 - ofNat K 2 * (ofNat K 3 * y)) * (ofNat K 3 + ofNat K 3 * y) := by
        rw [h729]; grind
      rw [hid, hx9, hy3, mul_one, mul_one, mul_one, ← ofNat_sub (by omega), ← ofNat_one, ← ofNat_add]
      simp only [← ofNat_mul]
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have hA3 : fiveA3 x y = ofNat K 240 / ofNat K 729 := by
    have hmul : fiveA3 x y * ofNat K 729 = ofNat K 240 := by
      unfold fiveA3
      have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
      have hid : ofNat K 8 * x * (1 + x) * (ofNat K 2 * y - ofNat K 2 * (y * y) - x) * ofNat K 729 =
          ofNat K 8 * (ofNat K 9 * x) * (ofNat K 9 + ofNat K 9 * x) *
          (ofNat K 2 * ofNat K 3 * (ofNat K 3 * y) - ofNat K 2 * ((ofNat K 3 * y) * (ofNat K 3 * y)) -
           ofNat K 9 * x) := by
        rw [h729, h9]; grind
      rw [hid, hx9, hy3]
      simp only [← ofNat_one, ← ofNat_add, ← ofNat_mul]
      rw [← ofNat_sub (by omega), ← ofNat_sub (by omega)]
      simp only [← ofNat_mul]
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  have hA4 : fiveA4 x y = ofNat K 48 / ofNat K 729 := by
    unfold fiveA4; rw [hE_eq]
    have hmul : ofNat K 4 * (x * x) * (ofNat K 4 / ofNat K 3) * ofNat K 729 = ofNat K 48 := by
      have h729b : ofNat K 729 = ofNat K 9 * ofNat K 9 * ofNat K 3 * ofNat K 3 := by
        simp only [← ofNat_mul]
      rw [h729b, mul_div_assoc, div_mul_eq_mul_div]
      have hnum : ofNat K 4 * (x * x) * ofNat K 4 * (ofNat K 9 * ofNat K 9 * ofNat K 3 * ofNat K 3) =
          ofNat K 48 * ofNat K 3 := by
        have hid : ofNat K 4 * (x * x) * ofNat K 4 * (ofNat K 9 * ofNat K 9 * ofNat K 3 * ofNat K 3) =
            ofNat K 4 * ofNat K 4 * ofNat K 3 * ((ofNat K 9 * x) * (ofNat K 9 * x)) * ofNat K 3 := by grind
        rw [hid, hx9, mul_one, mul_one]; simp only [← ofNat_mul]
      rw [hnum, mul_div_cancel h3ne]
    have := congrArg (· / ofNat K 729) hmul
    rwa [mul_div_cancel h729ne] at this
  -- General denominator clearing for `L4(1/D)` and `L5(1/D)` by multiplying by `D * 729 * 729`
  have hclear729 (D : Nat) (hD : 0 < D) (u v : K) :
      (u / ofNat K 729) * (v / ofNat K 729) * (ofNat K D * ofNat K 729 * ofNat K 729) = u * v * ofNat K D := by
    rw [div_mul_div _ _ _ _ h729ne h729ne, mul_assoc (ofNat K D), mul_comm (ofNat K D),
        ← mul_assoc, div_mul_cancel (mul_ne_zero h729ne h729ne)]
  have hclearD (D : Nat) (hD : 0 < D) (u v : K) :
      (u / ofNat K 729) * (v / ofNat K D) * (ofNat K D * ofNat K 729 * ofNat K 729) = u * v * ofNat K 729 := by
    rw [div_mul_div _ _ _ _ h729ne (ofNat_ne_zero hD), mul_comm (ofNat K D) (ofNat K 729),
        ← mul_assoc, div_mul_cancel (mul_ne_zero h729ne (ofNat_ne_zero hD))]
  have hclear1 (D : Nat) (u : K) :
      (u / ofNat K 729) * (ofNat K D * ofNat K 729 * ofNat K 729) = u * (ofNat K D * ofNat K 729) := by
    rw [mul_assoc (ofNat K D), mul_comm (ofNat K 729) (ofNat K 729), mul_comm (ofNat K D),
        ← mul_assoc, ← mul_assoc, div_mul_cancel h729ne, mul_assoc, mul_comm (ofNat K 729) (ofNat K D)]
  have h1mD (D : Nat) (hD : 1 < D) : (1 : K) - 1 / ofNat K D = ofNat K (D - 1) / ofNat K D := by
    have hDne : ofNat K D ≠ (0 : K) := ofNat_ne_zero (by omega)
    have hmul : ((1 : K) - 1 / ofNat K D) * ofNat K D = ofNat K (D - 1) := by
      rw [sub_mul, one_mul', div_mul_cancel hDne, ← ofNat_one, ← ofNat_sub (by omega)]
    have := congrArg (· / ofNat K D) hmul
    rwa [mul_div_cancel hDne] at this
  refine ⟨?_, ?_, ?_⟩
  · -- D = 60, Chamber 4
    have hnum60 : num (1 / ofNat K 60) * (ofNat K 60 * ofNat K 729 * ofNat K 729) =
        ofNat K (59 * 256 * 729) := by
      dsimp only [num]; rw [mul_assoc (1 - 1 / ofNat K 60), h1x1y, h1mD 60 (by omega)]
      rw [div_mul_div _ _ _ _ h60ne h729ne, ← mul_assoc,
          div_mul_cancel (mul_ne_zero h60ne h729ne)]
      simp only [← ofNat_mul]
    have hL4_60 : fiveChamberL4 x y (1 / ofNat K 60) * (ofNat K 60 * ofNat K 729 * ofNat K 729) =
        ofNat K (57361824) := by
      unfold fiveChamberL4 fiveChamberL3 fiveChamberL2 fiveChamberL1
      rw [h1x1y, hQ_eq, hA1, hA2, hA3, hr1_eq, hr2_eq, hr3_eq]
      rw [right_distrib, right_distrib, right_distrib,
          mul_sub, left_distrib, mul_one, mul_sub, mul_sub, mul_sub,
          sub_mul, right_distrib, sub_mul, sub_mul, sub_mul,
          hclear729 60 (by omega), hclear1 60,
          show ofNat K 256 / ofNat K 729 * (ofNat K 2 * (1 / ofNat K 60)) =
            ofNat K 256 / ofNat K 729 * (ofNat K 2 / ofNat K 60) by rw [mul_div_assoc, mul_one],
          hclearD 60 (by omega), hclearD 60 (by omega), hclear729 60 (by omega),
          hclearD 60 (by omega), hclear729 60 (by omega),
          hclearD 60 (by omega), hclear729 60 (by omega)]
      simp only [mul_one, ← ofNat_mul, ← ofNat_add]
      rw [← ofNat_sub (by omega), ← ofNat_sub (by omega), ← ofNat_sub (by omega),
          ← ofNat_sub (by omega), ← ofNat_add, ← ofNat_add, ← ofNat_add]
    have hDne : ofNat K 60 * ofNat K 729 * ofNat K 729 ≠ (0 : K) :=
      mul_ne_zero (mul_ne_zero h60ne h729ne) h729ne
    have hLne : fiveChamberL4 x y (1 / ofNat K 60) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hL4_60
      exact ofNat_ne_zero (K := K) (by omega : 0 < 57361824) hL4_60.symm
    apply (div_eq_div_iff hLne (ofNat_ne_zero (by omega))).mpr
    have hmul := congrArg (· * (ofNat K 60 * ofNat K 729 * ofNat K 729))
      (show num (1 / ofNat K 60) * ofNat K 66391 = ofNat K 12744 * fiveChamberL4 x y (1 / ofNat K 60) by
        have h1 : (num (1 / ofNat K 60) * ofNat K 66391) * (ofNat K 60 * ofNat K 729 * ofNat K 729) =
            (ofNat K 12744 * fiveChamberL4 x y (1 / ofNat K 60)) * (ofNat K 60 * ofNat K 729 * ofNat K 729) := by
          rw [mul_comm (num (1 / ofNat K 60)), mul_assoc, hnum60,
              mul_assoc (ofNat K 12744), hL4_60, ← ofNat_mul, ← ofNat_mul]
        have h2 := congrArg (· / (ofNat K 60 * ofNat K 729 * ofNat K 729)) h1
        rwa [mul_div_cancel hDne, mul_div_cancel hDne] at h2)
    have h3 := congrArg (· / (ofNat K 60 * ofNat K 729 * ofNat K 729)) hmul
    rwa [mul_div_cancel hDne, mul_div_cancel hDne] at h3
  · -- D = 12, Chamber 5
    have hnum12 : num (1 / ofNat K 12) * (ofNat K 12 * ofNat K 729 * ofNat K 729) =
        ofNat K (11 * 256 * 729) := by
      dsimp only [num]; rw [mul_assoc (1 - 1 / ofNat K 12), h1x1y, h1mD 12 (by omega)]
      rw [div_mul_div _ _ _ _ h12ne h729ne, ← mul_assoc,
          div_mul_cancel (mul_ne_zero h12ne h729ne)]
      simp only [← ofNat_mul]
    have hL5_12 : fiveChamberL5 x y (1 / ofNat K 12) * (ofNat K 12 * ofNat K 729 * ofNat K 729) =
        ofNat K (11364624) := by
      unfold fiveChamberL5 fiveChamberL4 fiveChamberL3 fiveChamberL2 fiveChamberL1
      rw [h1x1y, hQ_eq, hA1, hA2, hA3, hA4, hr1_eq, hr2_eq, hr3_eq, hr4_eq]
      rw [right_distrib, right_distrib, right_distrib, right_distrib,
          mul_sub, left_distrib, mul_one, mul_sub, mul_sub, mul_sub, mul_sub,
          sub_mul, right_distrib, sub_mul, sub_mul, sub_mul, sub_mul,
          hclear729 12 (by omega), hclear1 12,
          show ofNat K 256 / ofNat K 729 * (ofNat K 2 * (1 / ofNat K 12)) =
            ofNat K 256 / ofNat K 729 * (ofNat K 2 / ofNat K 12) by rw [mul_div_assoc, mul_one],
          hclearD 12 (by omega), hclearD 12 (by omega), hclear729 12 (by omega),
          hclearD 12 (by omega), hclear729 12 (by omega),
          hclearD 12 (by omega), hclear729 12 (by omega),
          hclearD 12 (by omega), hclear729 12 (by omega)]
      simp only [mul_one, ← ofNat_mul, ← ofNat_add]
      rw [← ofNat_sub (by omega), ← ofNat_sub (by omega), ← ofNat_sub (by omega),
          ← ofNat_sub (by omega), ← ofNat_sub (by omega),
          ← ofNat_add, ← ofNat_add, ← ofNat_add, ← ofNat_add]
    have hDne : ofNat K 12 * ofNat K 729 * ofNat K 729 ≠ (0 : K) :=
      mul_ne_zero (mul_ne_zero h12ne h729ne) h729ne
    have hLne : fiveChamberL5 x y (1 / ofNat K 12) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hL5_12
      exact ofNat_ne_zero (K := K) (by omega : 0 < 11364624) hL5_12.symm
    apply (div_eq_div_iff hLne (ofNat_ne_zero (by omega))).mpr
    have h1 : (num (1 / ofNat K 12) * ofNat K 2923) * (ofNat K 12 * ofNat K 729 * ofNat K 729) =
        (ofNat K 528 * fiveChamberL5 x y (1 / ofNat K 12)) * (ofNat K 12 * ofNat K 729 * ofNat K 729) := by
      rw [mul_comm (num (1 / ofNat K 12)), mul_assoc, hnum12,
          mul_assoc (ofNat K 528), hL5_12, ← ofNat_mul, ← ofNat_mul]
    have h2 := congrArg (· / (ofNat K 12 * ofNat K 729 * ofNat K 729)) h1
    rwa [mul_div_cancel hDne, mul_div_cancel hDne] at h2
  · -- D = 9, Chamber 5
    have hnum9 : num (1 / ofNat K 9) * (ofNat K 9 * ofNat K 729 * ofNat K 729) =
        ofNat K (8 * 256 * 729) := by
      dsimp only [num]; rw [mul_assoc (1 - 1 / ofNat K 9), h1x1y, h1mD 9 (by omega)]
      rw [div_mul_div _ _ _ _ h9ne h729ne, ← mul_assoc,
          div_mul_cancel (mul_ne_zero h9ne h729ne)]
      simp only [← ofNat_mul]
    have hL5_9 : fiveChamberL5 x y (1 / ofNat K 9) * (ofNat K 9 * ofNat K 729 * ofNat K 729) =
        ofNat K (8491392) := by
      unfold fiveChamberL5 fiveChamberL4 fiveChamberL3 fiveChamberL2 fiveChamberL1
      rw [h1x1y, hQ_eq, hA1, hA2, hA3, hA4, hr1_eq, hr2_eq, hr3_eq, hr4_eq]
      rw [right_distrib, right_distrib, right_distrib, right_distrib,
          mul_sub, left_distrib, mul_one, mul_sub, mul_sub, mul_sub, mul_sub,
          sub_mul, right_distrib, sub_mul, sub_mul, sub_mul, sub_mul,
          hclear729 9 (by omega), hclear1 9,
          show ofNat K 256 / ofNat K 729 * (ofNat K 2 * (1 / ofNat K 9)) =
            ofNat K 256 / ofNat K 729 * (ofNat K 2 / ofNat K 9) by rw [mul_div_assoc, mul_one],
          hclearD 9 (by omega), hclearD 9 (by omega), hclear729 9 (by omega),
          hclearD 9 (by omega), hclear729 9 (by omega),
          hclearD 9 (by omega), hclear729 9 (by omega),
          hclearD 9 (by omega), hclear729 9 (by omega)]
      simp only [mul_one, ← ofNat_mul, ← ofNat_add]
      rw [← ofNat_sub (by omega), ← ofNat_sub (by omega), ← ofNat_sub (by omega),
          ← ofNat_sub (by omega), ← ofNat_sub (by omega),
          ← ofNat_add, ← ofNat_add, ← ofNat_add, ← ofNat_add]
    have hDne : ofNat K 9 * ofNat K 729 * ofNat K 729 ≠ (0 : K) :=
      mul_ne_zero (mul_ne_zero h9ne h729ne) h729ne
    have hLne : fiveChamberL5 x y (1 / ofNat K 9) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hL5_9
      exact ofNat_ne_zero (K := K) (by omega : 0 < 8491392) hL5_9.symm
    apply (div_eq_div_iff hLne (ofNat_ne_zero (by omega))).mpr
    have h1 : (num (1 / ofNat K 9) * ofNat K 91) * (ofNat K 9 * ofNat K 729 * ofNat K 729) =
        (ofNat K 16 * fiveChamberL5 x y (1 / ofNat K 9)) * (ofNat K 9 * ofNat K 729 * ofNat K 729) := by
      rw [mul_comm (num (1 / ofNat K 9)), mul_assoc, hnum9,
          mul_assoc (ofNat K 16), hL5_9, ← ofNat_mul, ← ofNat_mul]
    have h2 := congrArg (· / (ofNat K 9 * ofNat K 729 * ofNat K 729)) h1
    rwa [mul_div_cancel hDne, mul_div_cancel hDne] at h2

end FivePPTChambers

-- ============================================================================
-- Section 2: Paired PPT Atlas & Domain Exhaustion (v1.30.0)
-- ============================================================================

section PairedPPTAtlas

variable {K : Type} [OrderedField K]

/-- Paired PPT atlas threshold functions `A, B, H, K` and switch polynomial `f`. -/
def atlasA (x y : K) : K := (ofNat K 2 * x * y - x + y) / (ofNat K 2 + x - y)
def atlasB (x y : K) : K := (x * x * (1 + y * y) + ofNat K 2 * x * y) / (1 + ofNat K 2 * x * y + y * y)
def atlasH (x y : K) : K := (x * (y * y) + ofNat K 2 * x * y + y * y) / (1 + x + ofNat K 2 * y)
def atlasK (x y : K) : K :=
  (x * x * (ofNat K 2 * (y * y) + ofNat K 2 * y + 1) +
    ofNat K 2 * x * (y * y) + ofNat K 4 * x * y + y * y) /
  (x * x + ofNat K 4 * x * y + ofNat K 2 * x + y * y + ofNat K 2 * y + ofNat K 2)

/-- Region-B/C switch polynomial `f(x, y)`. -/
def atlasSwitchF (x y : K) : K :=
  x * x * (1 + y * y) - x * (y * y * y) - ofNat K 3 * x * (y * y) +
  ofNat K 3 * x * y + x - y * y * y - y

/-- Exact factorization of `atlasSwitchF` along the diagonal `x = y`. -/
theorem atlasSwitchF_diag (y : K) :
    atlasSwitchF y y = y * (y * (1 - ofNat K 3 * y)) + y * y * (ofNat K 3 - y) := by
  unfold atlasSwitchF
  simp only [ofNat]
  grind

/-- Along `x = y` with `0 < y ≤ 1/3`, the switch polynomial is strictly positive. -/
theorem atlasSwitchF_diag_pos {y : K} (hy0 : (0 : K) < y) (hy1 : y ≤ 1 / ofNat K 3) :
    (0 : K) < atlasSwitchF y y := by
  rw [atlasSwitchF_diag]
  have h1 : (0 : K) ≤ 1 - ofNat K 3 * y :=
    sub_nonneg.mpr (ofNat_mul_le_one_of_le_inv (by omega) hy1)
  have h2 : (0 : K) < ofNat K 3 - y := by
    apply sub_pos.mpr
    have hlt : (1 : K) / ofNat K 3 < ofNat K 3 := by
      rw [div_lt_iff (ofNat_pos (by omega)), ← ofNat_mul, ← ofNat_one]
      exact ofNat_lt_ofNat (by omega)
    exact lt_of_le_of_lt hy1 hlt
  exact of_add_pos_of_nonneg_of_pos
    (mul_nonneg (le_of_lt hy0) (mul_nonneg (le_of_lt hy0) h1))
    (mul_pos (mul_pos hy0 hy0) h2)

/-- Complete natural-number domain exhaustion for all `(D, b, b, d, d)` with
`D ≥ b ≥ d ≥ 3` into Initial (`D ≥ b d^2`), Region A (`b ≥ d^2`),
Region B (`d ≥ 4, 2d ≤ b < d^2`), Region C (`d ≥ 5, b < 2d`), and the two finite
exception families (`d = 3, 3 ≤ b ≤ 8` and `d = 4, 4 ≤ b ≤ 7`). -/
theorem paired_atlas_domain_exhaustion (d b D : Nat)
    (hd : 3 ≤ d) (hdb : d ≤ b) (hbD : b ≤ D) :
    b * (d * d) ≤ D ∨
    d * d ≤ b ∨
    (4 ≤ d ∧ 2 * d ≤ b ∧ b < d * d) ∨
    (5 ≤ d ∧ b < 2 * d) ∨
    (d = 3 ∧ 3 ≤ b ∧ b ≤ 8 ∧ b ≤ D ∧ D < 9 * b) ∨
    (d = 4 ∧ 4 ≤ b ∧ b ≤ 7 ∧ b ≤ D ∧ D < 16 * b) := by
  by_cases hInit : b * (d * d) ≤ D
  · exact Or.inl hInit
  · by_cases hA : d * d ≤ b
    · exact Or.inr (Or.inl hA)
    · by_cases hd5 : 5 ≤ d
      · by_cases hb2d : 2 * d ≤ b
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hb2d, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd5, by omega⟩)))
      · have hd34 : d = 3 ∨ d = 4 := by omega
        rcases hd34 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hdb, by omega, hbD, by omega⟩))))
        · by_cases hb8 : 8 ≤ b
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hdb, by omega, hbD, by omega⟩))))

/-- Exact finite exception count `∑_{b=3}^8 (9b - b) + ∑_{b=4}^7 (16b - b) = 264 + 330 = 594`. -/
theorem paired_atlas_finite_exception_count :
    (8 * (3 + 4 + 5 + 6 + 7 + 8)) = 264 ∧
    (15 * (4 + 5 + 6 + 7)) = 330 ∧
    264 + 330 = 594 := by
  decide

end PairedPPTAtlas

-- ============================================================================
-- Section 3: Qubit Endpoint `(D, b, b, 2, 2)` (v1.31.0)
-- ============================================================================

section PairedQubitEndpoint

variable {K : Type} [OrderedField K]

def qubitR1 (x : K) : K := x * x / ofNat K 4
def qubitR2 (x : K) : K := x / ofNat K 4
def qubitR3 (x : K) : K := x * (ofNat K 5 * x + ofNat K 2) / (ofNat K 8 * x + ofNat K 5)

def qubitA1 (x : K) : K := ofNat K 16 * (x * x)
def qubitA2 (x : K) : K := ofNat K 16 * x * (x + 1) * (1 - ofNat K 2 * x)
def qubitA3 (x : K) : K := ofNat K 4 * (x * x) * (ofNat K 8 * x + ofNat K 5)

/-- Exact gap `r3 - r2 = x (12x + 3) / (4 (8x + 5))`. -/
theorem qubitR3_sub_qubitR2 {x : K} (hden : ofNat K 8 * x + ofNat K 5 ≠ 0) :
    qubitR3 x - qubitR2 x =
    x * (ofNat K 12 * x + ofNat K 3) / (ofNat K 4 * (ofNat K 8 * x + ofNat K 5)) := by
  unfold qubitR3 qubitR2
  rw [div_sub_div _ _ _ _ hden (ofNat_ne_zero (by omega))]
  rw [mul_comm (ofNat K 8 * x + ofNat K 5) (ofNat K 4)]
  congr 1
  simp only [ofNat]
  grind

/-- Exact gap `x - r3 = 3 x (x + 1) / (8x + 5)`. -/
theorem x_sub_qubitR3 {x : K} (hden : ofNat K 8 * x + ofNat K 5 ≠ 0) :
    x - qubitR3 x =
    ofNat K 3 * x * (x + 1) / (ofNat K 8 * x + ofNat K 5) := by
  have hmul : (x - qubitR3 x) * (ofNat K 8 * x + ofNat K 5) = ofNat K 3 * x * (x + 1) := by
    unfold qubitR3
    rw [sub_mul, div_mul_cancel hden]
    simp only [ofNat]
    grind
  have := congrArg (· / (ofNat K 8 * x + ofNat K 5)) hmul
  rwa [mul_div_cancel hden] at this

/-- Strict ordering `0 < r1 < r2 < r3 < x` and positivity of `a1, a2, a3`
for all `0 < x ≤ 1/6`. -/
theorem qubit_endpoint_thresholds_and_weights {x : K}
    (hx0 : (0 : K) < x) (hx1 : x ≤ 1 / ofNat K 6) :
    (0 : K) < qubitR1 x ∧
    qubitR1 x < qubitR2 x ∧
    qubitR2 x < qubitR3 x ∧
    qubitR3 x < x ∧
    (0 : K) < qubitA1 x ∧
    (0 : K) < qubitA2 x ∧
    (0 : K) < qubitA3 x := by
  have hx_lt1 : x < 1 := lt_of_le_of_lt hx1 (one_div_ofNat_lt_one (by omega))
  have h2x_lt1 : ofNat K 2 * x < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx1 (ofNat_nonneg 2)) (ofNat_mul_one_div_lt_one (by omega))
  have hden_pos : (0 : K) < ofNat K 8 * x + ofNat K 5 :=
    of_add_pos (mul_pos (ofNat_pos (by omega)) hx0) (ofNat_pos (by omega))
  have hden_ne : ofNat K 8 * x + ofNat K 5 ≠ 0 := ne_of_gt hden_pos
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold qubitR1; exact div_pos (mul_pos hx0 hx0) h4_pos
  · apply sub_pos.mp
    have hid : qubitR2 x - qubitR1 x = x * (1 - x) / ofNat K 4 := by
      unfold qubitR2 qubitR1; rw [← sub_div]; congr 1; grind
    rw [hid]
    exact div_pos (mul_pos hx0 (sub_pos.mpr hx_lt1)) h4_pos
  · apply sub_pos.mp
    rw [qubitR3_sub_qubitR2 hden_ne]
    exact div_pos
      (mul_pos hx0 (of_add_pos (mul_pos (ofNat_pos (by omega)) hx0) (ofNat_pos (by omega))))
      (mul_pos h4_pos hden_pos)
  · apply sub_pos.mp
    rw [x_sub_qubitR3 hden_ne]
    exact div_pos (mul_pos (mul_pos (ofNat_pos (by omega)) hx0) (of_add_pos hx0 zero_lt_one)) hden_pos
  · unfold qubitA1; exact mul_pos (ofNat_pos (by omega)) (mul_pos hx0 hx0)
  · unfold qubitA2
    exact mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) hx0) (of_add_pos hx0 zero_lt_one))
      (sub_pos.mpr h2x_lt1)
  · unfold qubitA3
    exact mul_pos (mul_pos h4_pos (mul_pos hx0 hx0)) hden_pos

/-- Exact finite exception count `∑_{b=2}^5 (4b^2 - b) = 202`. -/
theorem qubit_endpoint_finite_count :
    (4 * 2 * 2 - 2) + (4 * 3 * 3 - 3) + (4 * 4 * 4 - 4) + (4 * 5 * 5 - 5) = 202 := by
  decide

/-- Isotropic pair constraints `U + 5V ≥ 0` and `U - 3V ≥ 0` force `U ≥ 0`. -/
theorem qubit_isotropic_constraints_nonneg {U V : K}
    (h1 : (0 : K) ≤ U + ofNat K 5 * V)
    (h2 : (0 : K) ≤ U - ofNat K 3 * V) :
    (0 : K) ≤ U := by
  have hcomb : (0 : K) ≤ ofNat K 3 * (U + ofNat K 5 * V) + ofNat K 5 * (U - ofNat K 3 * V) :=
    of_add_nonneg (mul_nonneg (ofNat_nonneg 3) h1) (mul_nonneg (ofNat_nonneg 5) h2)
  have hid : ofNat K 3 * (U + ofNat K 5 * V) + ofNat K 5 * (U - ofNat K 3 * V) =
      ofNat K 8 * U := by simp only [ofNat]; grind
  rw [hid] at hcomb
  have hdiv := div_nonneg hcomb (ofNat_pos (K := K) (by omega : 0 < 8))
  rwa [mul_comm, mul_div_cancel (ofNat_ne_zero (K := K) (by omega : 0 < 8))] at hdiv

end PairedQubitEndpoint

-- ============================================================================
-- Section 4: Sharp Five-Factor PPT Gap `h_P / h_S ≥ 96/89` (v1.32.0)
-- ============================================================================

section SharpFiveFactorGap

variable {K : Type} [OrderedField K]

/-- 2×2 qubit-block matrix `c = [[9, 1], [-7, 1]]` for `(b, b, 2, 2, 2)`. -/
def cQubit3 (i j : Fin 2) : K :=
  match i.val, j.val with
  | 0, 0 => ofNat K 9
  | 0, 1 => 1
  | 1, 0 => -(ofNat K 7)
  | _, _ => 1

private def idxDiv3 : Nat → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 0
  | _ => 1

private def idxMod3 : Nat → Fin 3
  | 0 => 0 | 3 => 0
  | 1 => 1 | 4 => 1
  | _ => 2

/-- 6×6 PPT constraint matrix `M = cQubit3 ⊗ (pairOrbitL x)ᵀ` for `(b, b, 2, 2, 2)`. -/
def M_bb222 (x : K) (row col : Fin 6) : K :=
  cQubit3 (idxDiv3 row.val) (idxDiv3 col.val) *
  pairOrbitL x (idxMod3 col.val) (idxMod3 row.val)


private theorem fin2_val_0 : (0 : Fin 2).val = 0 := rfl
private theorem fin2_val_1 : (1 : Fin 2).val = 1 := rfl
private theorem fin3_val_0 : (0 : Fin 3).val = 0 := rfl
private theorem fin3_val_1 : (1 : Fin 3).val = 1 := rfl
private theorem fin3_val_2 : (2 : Fin 3).val = 2 := rfl
private theorem fin6_val_0 : (0 : Fin 6).val = 0 := rfl
private theorem fin6_val_1 : (1 : Fin 6).val = 1 := rfl
private theorem fin6_val_2 : (2 : Fin 6).val = 2 := rfl
private theorem fin6_val_3 : (3 : Fin 6).val = 3 := rfl
private theorem fin6_val_4 : (4 : Fin 6).val = 4 := rfl
private theorem fin6_val_5 : (5 : Fin 6).val = 5 := rfl

theorem forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5

theorem forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i : Fin 5, P i := by
  intro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

theorem forall_fin5_succ {P : Fin 6 → Prop}
    (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ j : Fin 5, P j.succ := by
  intro ⟨j, hj⟩
  match j with
  | 0 => exact h1
  | 1 => exact h2
  | 2 => exact h3
  | 3 => exact h4
  | 4 => exact h5

/-- 6-sector weight vector `w_{u, i} = (1 - x)^{2 - i} (1 + x)^i`. -/
def w_bb222 (x : K) (col : Fin 6) : K :=
  match col.val with
  | 0 | 3 => (1 - x) * (1 - x)
  | 1 | 4 => (1 - x) * (1 + x)
  | _ => (1 + x) * (1 + x)

/-- Helper: expand `fsum 6 f` explicitly as 6 terms. -/
theorem fsum6_eq (f : Fin 6 → K) :
    fsum 6 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [fsum, zero_add']
  rfl

-- --- Regime 1: `b ≥ 8` (`0 < x ≤ 1/8`), exact LP value `F(x) = 5x + 9` ---

def q_bb222_tail (x : K) (j : Fin 6) : K :=
  match j.val with
  | 0 => 1
  | 2 => (1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))
  | 5 => ofNat K 63 / (ofNat K 8 * (x + 1))
  | _ => 0

def lam_bb222_tail (x : K) (i : Fin 6) : K :=
  match i.val with
  | 1 => (x + 1) / ofNat K 2
  | 3 => (x + 1) * (x + 1) / ofNat K 2
  | _ => 0

/-- Exact primal-dual optimality of `F(x) = 5x + 9` for `(b, b, 2, 2, 2)` on `0 < x ≤ 1/8`. -/
theorem bb222_lp_exact_tail {x : K} (hx0 : (0 : K) < x) (hx1 : x ≤ 1 / ofNat K 8) :
    (∀ j : Fin 5, (0 : K) ≤ q_bb222_tail x j.succ) ∧
    (∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q_bb222_tail x j)) ∧
    fsum 6 (fun j => w_bb222 x j * q_bb222_tail x j) = ofNat K 5 * x + ofNat K 9 ∧
    (∀ q : Fin 6 → K, q 0 = 1 → (∀ j : Fin 5, (0 : K) ≤ q j.succ) →
      (∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q j)) →
      ofNat K 5 * x + ofNat K 9 ≤ fsum 6 (fun j => w_bb222 x j * q j)) := by
  have hx1_pos : (0 : K) < x + 1 := of_add_pos hx0 zero_lt_one
  have h8x1_pos : (0 : K) < ofNat K 8 * (x + 1) := mul_pos (ofNat_pos (by omega)) hx1_pos
  have h8x1_ne : ofNat K 8 * (x + 1) ≠ 0 := ne_of_gt h8x1_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h8x_le1 : ofNat K 8 * x ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) hx1
  have h1m8x : (0 : K) ≤ 1 - ofNat K 8 * x := sub_nonneg.mpr h8x_le1
  have h1m4x : (0 : K) ≤ 1 - ofNat K 4 * x := by
    have : ofNat K 4 * x ≤ ofNat K 8 * x :=
      mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hx0)
    exact sub_nonneg.mpr (le_trans this h8x_le1)
  have h1m3x : (0 : K) ≤ 1 - ofNat K 3 * x := by
    have : ofNat K 3 * x ≤ ofNat K 8 * x :=
      mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hx0)
    exact sub_nonneg.mpr (le_trans this h8x_le1)
  have h9m4x : (0 : K) ≤ ofNat K 9 - ofNat K 4 * x := by
    have h4x_le1 : ofNat K 4 * x ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hx0)) h8x_le1
    have h1_le9 : (1 : K) ≤ ofNat K 9 := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
    exact sub_nonneg.mpr (le_trans h4x_le1 h1_le9)
  have h1mx : (0 : K) ≤ 1 - x := by
    have : x ≤ ofNat K 8 * x := by
      have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (K := K) (by omega : 1 ≤ 8)) (le_of_lt hx0)
      rwa [ofNat_one, one_mul'] at this
    exact sub_nonneg.mpr (le_trans this h8x_le1)
  have hq_nn : ∀ j : Fin 5, (0 : K) ≤ q_bb222_tail x j.succ := by
    intro ⟨j, hj⟩
    match j with
    | 0 => exact le_refl 0
    | 1 => exact div_nonneg h1m8x h8x1_pos
    | 2 => exact le_refl 0
    | 3 => exact le_refl 0
    | 4 => exact div_nonneg (ofNat_nonneg 63) h8x1_pos
  have hMq : ∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q_bb222_tail x j) := by
    refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fsum6_eq]
      have hid : M_bb222 x 0 0 * q_bb222_tail x 0 + M_bb222 x 0 1 * q_bb222_tail x 1 +
          M_bb222 x 0 2 * q_bb222_tail x 2 + M_bb222 x 0 3 * q_bb222_tail x 3 +
          M_bb222 x 0 4 * q_bb222_tail x 4 + M_bb222 x 0 5 * q_bb222_tail x 5 =
          ofNat K 18 / (x + 1) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (ofNat K 9 + ofNat K 9 * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
            ofNat K 63 / (ofNat K 8 * (x + 1)) - ofNat K 18 / (x + 1)) * (ofNat K 8 * (x + 1)) = 0 := by
          have hlast : ofNat K 18 / (x + 1) * (ofNat K 8 * (x + 1)) = ofNat K 18 * ofNat K 8 := by
            rw [mul_comm (ofNat K 8) (x + 1), ← mul_assoc, div_mul_cancel (ne_of_gt hx1_pos)]
          rw [sub_mul, right_distrib, right_distrib, mul_assoc (ofNat K 9), div_mul_cancel h8x1_ne,
              div_mul_cancel h8x1_ne, hlast]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 18 / (x + 1)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h8x1_ne
      rw [hid]; exact div_nonneg (ofNat_nonneg 18) hx1_pos
    · rw [fsum6_eq]
      have hid : M_bb222 x 1 0 * q_bb222_tail x 0 + M_bb222 x 1 1 * q_bb222_tail x 1 +
          M_bb222 x 1 2 * q_bb222_tail x 2 + M_bb222 x 1 3 * q_bb222_tail x 3 +
          M_bb222 x 1 4 * q_bb222_tail x 4 + M_bb222 x 1 5 * q_bb222_tail x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (ofNat K 9 * (x - 1) + ofNat K 9 * (x + 1) * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
            (x + 1) * (ofNat K 63 / (ofNat K 8 * (x + 1)))) * (ofNat K 8 * (x + 1)) = 0 := by
          rw [right_distrib, right_distrib, mul_assoc (ofNat K 9 * (x + 1)), div_mul_cancel h8x1_ne,
              mul_assoc (x + 1), div_mul_cancel h8x1_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h8x1_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : M_bb222 x 2 0 * q_bb222_tail x 0 + M_bb222 x 2 1 * q_bb222_tail x 1 +
          M_bb222 x 2 2 * q_bb222_tail x 2 + M_bb222 x 2 3 * q_bb222_tail x 3 +
          M_bb222 x 2 4 * q_bb222_tail x 4 + M_bb222 x 2 5 * q_bb222_tail x 5 =
          ofNat K 18 * (1 - x) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (ofNat K 9 * ((x - 1) * (x - 1)) +
            ofNat K 9 * ((x + 1) * (x + 1)) * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
            (x + 1) * (x + 1) * (ofNat K 63 / (ofNat K 8 * (x + 1))) - ofNat K 18 * (1 - x)) *
            (ofNat K 8 * (x + 1)) = 0 := by
          rw [sub_mul, right_distrib, right_distrib,
              mul_assoc (ofNat K 9 * ((x + 1) * (x + 1))), div_mul_cancel h8x1_ne,
              mul_assoc ((x + 1) * (x + 1)), div_mul_cancel h8x1_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 18 * (1 - x)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h8x1_ne
      rw [hid]; exact mul_nonneg (ofNat_nonneg 18) h1mx
    · rw [fsum6_eq]
      have hid : M_bb222 x 3 0 * q_bb222_tail x 0 + M_bb222 x 3 1 * q_bb222_tail x 1 +
          M_bb222 x 3 2 * q_bb222_tail x 2 + M_bb222 x 3 3 * q_bb222_tail x 3 +
          M_bb222 x 3 4 * q_bb222_tail x 4 + M_bb222 x 3 5 * q_bb222_tail x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (-(ofNat K 7) + -(ofNat K 7) * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
            ofNat K 63 / (ofNat K 8 * (x + 1))) * (ofNat K 8 * (x + 1)) = 0 := by
          rw [right_distrib, right_distrib, mul_assoc (-(ofNat K 7)), div_mul_cancel h8x1_ne,
              div_mul_cancel h8x1_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h8x1_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : M_bb222 x 4 0 * q_bb222_tail x 0 + M_bb222 x 4 1 * q_bb222_tail x 1 +
          M_bb222 x 4 2 * q_bb222_tail x 2 + M_bb222 x 4 3 * q_bb222_tail x 3 +
          M_bb222 x 4 4 * q_bb222_tail x 4 + M_bb222 x 4 5 * q_bb222_tail x 5 = ofNat K 14 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (-(ofNat K 7) * (x - 1) + -(ofNat K 7) * (x + 1) * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
            (x + 1) * (ofNat K 63 / (ofNat K 8 * (x + 1))) - ofNat K 14) * (ofNat K 8 * (x + 1)) = 0 := by
          rw [sub_mul, right_distrib, right_distrib,
              mul_assoc (-(ofNat K 7) * (x + 1)), div_mul_cancel h8x1_ne,
              mul_assoc (x + 1), div_mul_cancel h8x1_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 14) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h8x1_ne
      rw [hid]; exact ofNat_nonneg 14
    · rw [fsum6_eq]
      have hid : M_bb222 x 5 0 * q_bb222_tail x 0 + M_bb222 x 5 1 * q_bb222_tail x 1 +
          M_bb222 x 5 2 * q_bb222_tail x 2 + M_bb222 x 5 3 * q_bb222_tail x 3 +
          M_bb222 x 5 4 * q_bb222_tail x 4 + M_bb222 x 5 5 * q_bb222_tail x 5 =
          ofNat K 28 * x := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (-(ofNat K 7) * ((x - 1) * (x - 1)) +
            -(ofNat K 7) * ((x + 1) * (x + 1)) * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
            (x + 1) * (x + 1) * (ofNat K 63 / (ofNat K 8 * (x + 1))) - ofNat K 28 * x) *
            (ofNat K 8 * (x + 1)) = 0 := by
          rw [sub_mul, right_distrib, right_distrib,
              mul_assoc (-(ofNat K 7) * ((x + 1) * (x + 1))), div_mul_cancel h8x1_ne,
              mul_assoc ((x + 1) * (x + 1)), div_mul_cancel h8x1_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 28 * x) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h8x1_ne
      rw [hid]; exact mul_nonneg (ofNat_nonneg 28) (le_of_lt hx0)
  have hprimal : fsum 6 (fun j => w_bb222 x j * q_bb222_tail x j) = ofNat K 5 * x + ofNat K 9 := by
    rw [fsum6_eq]
    simp only [w_bb222, q_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one]
    have hmul : ((1 - x) * (1 - x) +
        (1 + x) * (1 + x) * ((1 - ofNat K 8 * x) / (ofNat K 8 * (x + 1))) +
        (1 + x) * (1 + x) * (ofNat K 63 / (ofNat K 8 * (x + 1))) -
        (ofNat K 5 * x + ofNat K 9)) * (ofNat K 8 * (x + 1)) = 0 := by
      rw [sub_mul, right_distrib, right_distrib,
          mul_assoc ((1 + x) * (1 + x)), div_mul_cancel h8x1_ne,
          mul_assoc ((1 + x) * (1 + x)), div_mul_cancel h8x1_ne]
      simp only [ofNat]; grind
    rcases mul_eq_zero_iff.mp hmul with h | h
    · have := congrArg (· + (ofNat K 5 * x + ofNat K 9)) h
      simpa [sub_add_cancel, zero_add'] using this
    · exact absurd h h8x1_ne
  have hlam : ∀ i : Fin 6, (0 : K) ≤ lam_bb222_tail x i := by
    intro ⟨i, hi⟩
    match i with
    | 0 => exact le_refl 0
    | 1 => exact div_nonneg (le_of_lt hx1_pos) h2_pos
    | 2 => exact le_refl 0
    | 3 => exact div_nonneg (mul_nonneg (le_of_lt hx1_pos) (le_of_lt hx1_pos)) h2_pos
    | 4 => exact le_refl 0
    | 5 => exact le_refl 0
  have hrc : ∀ j : Fin 5, (0 : K) ≤ w_bb222 x j.succ - fsum 6 (fun i => M_bb222 x i j.succ * lam_bb222_tail x i) := by
    refine forall_fin5_succ (P := fun j => (0 : K) ≤ w_bb222 x j - fsum 6 (fun i => M_bb222 x i j * lam_bb222_tail x i)) ?_ ?_ ?_ ?_ ?_
    · rw [fsum6_eq]
      have hid : w_bb222 x 1 - (M_bb222 x 0 1 * lam_bb222_tail x 0 + M_bb222 x 1 1 * lam_bb222_tail x 1 +
          M_bb222 x 2 1 * lam_bb222_tail x 2 + M_bb222 x 3 1 * lam_bb222_tail x 3 +
          M_bb222 x 4 1 * lam_bb222_tail x 4 + M_bb222 x 5 1 * lam_bb222_tail x 5) =
          (x + 1) * (ofNat K 9 - ofNat K 4 * x) / ofNat K 2 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one]
        have hmul : ((1 - x) * (1 + x) - (ofNat K 9 * x * ((x + 1) / ofNat K 2) +
            -(ofNat K 7) * ((x + 1) * (x + 1) / ofNat K 2)) -
            (x + 1) * (ofNat K 9 - ofNat K 4 * x) / ofNat K 2) * ofNat K 2 = 0 := by
          rw [sub_mul, sub_mul, right_distrib,
              mul_assoc (ofNat K 9 * x), div_mul_cancel h2_ne,
              mul_assoc (-(ofNat K 7)), div_mul_cancel h2_ne,
              div_mul_cancel h2_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + (x + 1) * (ofNat K 9 - ofNat K 4 * x) / ofNat K 2) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h2_ne
      rw [hid]; exact div_nonneg (mul_nonneg (le_of_lt hx1_pos) h9m4x) h2_pos
    · rw [fsum6_eq]
      have hid : w_bb222 x 2 - (M_bb222 x 0 2 * lam_bb222_tail x 0 + M_bb222 x 1 2 * lam_bb222_tail x 1 +
          M_bb222 x 2 2 * lam_bb222_tail x 2 + M_bb222 x 3 2 * lam_bb222_tail x 3 +
          M_bb222 x 4 2 * lam_bb222_tail x 4 + M_bb222 x 5 2 * lam_bb222_tail x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one]
        have hmul : ((1 + x) * (1 + x) - (ofNat K 9 * (x + 1) * ((x + 1) / ofNat K 2) +
            -(ofNat K 7) * ((x + 1) * (x + 1) / ofNat K 2))) * ofNat K 2 = 0 := by
          have hinner : (ofNat K 9 * (x + 1) * ((x + 1) / ofNat K 2) +
              -(ofNat K 7) * ((x + 1) * (x + 1) / ofNat K 2)) * ofNat K 2 =
              ofNat K 9 * (x + 1) * (x + 1) + -(ofNat K 7) * ((x + 1) * (x + 1)) := by
            rw [right_distrib, mul_assoc (ofNat K 9 * (x + 1)), div_mul_cancel h2_ne,
                mul_assoc (-(ofNat K 7)), div_mul_cancel h2_ne]
          rw [sub_mul, hinner]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h2_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : w_bb222 x 3 - (M_bb222 x 0 3 * lam_bb222_tail x 0 + M_bb222 x 1 3 * lam_bb222_tail x 1 +
          M_bb222 x 2 3 * lam_bb222_tail x 2 + M_bb222 x 3 3 * lam_bb222_tail x 3 +
          M_bb222 x 4 3 * lam_bb222_tail x 4 + M_bb222 x 5 3 * lam_bb222_tail x 5) =
          1 - ofNat K 3 * x := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one, one_mul']
        have hmul : ((1 - x) * (1 - x) - ((x - 1) * ((x + 1) / ofNat K 2) +
            (x + 1) * (x + 1) / ofNat K 2) - (1 - ofNat K 3 * x)) * ofNat K 2 = 0 := by
          rw [sub_mul, sub_mul, right_distrib,
              mul_assoc (x - 1), div_mul_cancel h2_ne,
              div_mul_cancel h2_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + (1 - ofNat K 3 * x)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h2_ne
      rw [hid]; exact h1m3x
    · rw [fsum6_eq]
      have hid : w_bb222 x 4 - (M_bb222 x 0 4 * lam_bb222_tail x 0 + M_bb222 x 1 4 * lam_bb222_tail x 1 +
          M_bb222 x 2 4 * lam_bb222_tail x 2 + M_bb222 x 3 4 * lam_bb222_tail x 3 +
          M_bb222 x 4 4 * lam_bb222_tail x 4 + M_bb222 x 5 4 * lam_bb222_tail x 5) =
          (x + 1) * (1 - ofNat K 4 * x) / ofNat K 2 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one, one_mul']
        have hmul : ((1 - x) * (1 + x) - (x * ((x + 1) / ofNat K 2) +
            (x + 1) * (x + 1) / ofNat K 2) -
            (x + 1) * (1 - ofNat K 4 * x) / ofNat K 2) * ofNat K 2 = 0 := by
          rw [sub_mul, sub_mul, right_distrib,
              mul_assoc x, div_mul_cancel h2_ne,
              div_mul_cancel h2_ne,
              div_mul_cancel h2_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + (x + 1) * (1 - ofNat K 4 * x) / ofNat K 2) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h2_ne
      rw [hid]; exact div_nonneg (mul_nonneg (le_of_lt hx1_pos) h1m4x) h2_pos
    · rw [fsum6_eq]
      have hid : w_bb222 x 5 - (M_bb222 x 0 5 * lam_bb222_tail x 0 + M_bb222 x 1 5 * lam_bb222_tail x 1 +
          M_bb222 x 2 5 * lam_bb222_tail x 2 + M_bb222 x 3 5 * lam_bb222_tail x 3 +
          M_bb222 x 4 5 * lam_bb222_tail x 4 + M_bb222 x 5 5 * lam_bb222_tail x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one, one_mul']
        have hmul : ((1 + x) * (1 + x) - ((x + 1) * ((x + 1) / ofNat K 2) +
            (x + 1) * (x + 1) / ofNat K 2)) * ofNat K 2 = 0 := by
          have hinner : ((x + 1) * ((x + 1) / ofNat K 2) +
              (x + 1) * (x + 1) / ofNat K 2) * ofNat K 2 =
              (x + 1) * (x + 1) + (x + 1) * (x + 1) := by
            rw [right_distrib, mul_assoc (x + 1), div_mul_cancel h2_ne, div_mul_cancel h2_ne]
          rw [sub_mul, hinner]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h2_ne
      rw [hid]; exact le_refl 0
  have hdual_eq : w_bb222 x 0 - fsum 6 (fun i => M_bb222 x i 0 * lam_bb222_tail x i) =
      ofNat K 5 * x + ofNat K 9 := by
    rw [fsum6_eq]
    simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_tail, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one]
    have hmul : ((1 - x) * (1 - x) - (ofNat K 9 * (x - 1) * ((x + 1) / ofNat K 2) +
        -(ofNat K 7) * ((x + 1) * (x + 1) / ofNat K 2)) -
        (ofNat K 5 * x + ofNat K 9)) * ofNat K 2 = 0 := by
      rw [sub_mul, sub_mul, right_distrib,
          mul_assoc (ofNat K 9 * (x - 1)), div_mul_cancel h2_ne,
          mul_assoc (-(ofNat K 7)), div_mul_cancel h2_ne]
      simp only [ofNat]; grind
    rcases mul_eq_zero_iff.mp hmul with h | h
    · have := congrArg (· + (ofNat K 5 * x + ofNat K 9)) h
      simpa [sub_add_cancel, zero_add'] using this
    · exact absurd h h2_ne
  have hcert := lp_strong_duality_certificate (M_bb222 x) (w_bb222 x) (q_bb222_tail x)
    (lam_bb222_tail x) (ofNat K 5 * x + ofNat K 9) hlam hrc hdual_eq hprimal
  exact ⟨hq_nn, hMq, hcert.1, hcert.2⟩

-- --- Regime 2: `4 ≤ b ≤ 8` (`1/8 ≤ x ≤ 1/4`), exact LP value `-4(8x^3 + 5x^2 - 4x - 2)` ---

def q_bb222_mid (x : K) (j : Fin 6) : K :=
  match j.val with
  | 0 => 1
  | 4 => ofNat K 2 * (ofNat K 8 * x - 1)
  | 5 => ofNat K 9 - ofNat K 16 * x
  | _ => 0

def lam_bb222_mid (x : K) (i : Fin 6) : K :=
  match i.val with
  | 1 => ofNat K 2 * x * (x + 1)
  | 3 => (x + 1) * (x + 1) * (1 - ofNat K 2 * x)
  | _ => 0

/-- Exact primal-dual optimality of `F(x) = -4(8x^3 + 5x^2 - 4x - 2)` on `1/8 ≤ x ≤ 1/4`. -/
theorem bb222_lp_exact_mid {x : K} (hxlo : 1 / ofNat K 8 ≤ x) (hxhi : x ≤ 1 / ofNat K 4) :
    let Fmid := -(ofNat K 4) * (ofNat K 8 * (x * x * x) + ofNat K 5 * (x * x) - ofNat K 4 * x - ofNat K 2)
    (∀ j : Fin 5, (0 : K) ≤ q_bb222_mid x j.succ) ∧
    (∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q_bb222_mid x j)) ∧
    fsum 6 (fun j => w_bb222 x j * q_bb222_mid x j) = Fmid ∧
    (∀ q : Fin 6 → K, q 0 = 1 → (∀ j : Fin 5, (0 : K) ≤ q j.succ) →
      (∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q j)) →
      Fmid ≤ fsum 6 (fun j => w_bb222 x j * q j)) := by
  intro Fmid
  have hx0 : (0 : K) < x := lt_of_lt_of_le (div_pos zero_lt_one (ofNat_pos (by omega))) hxlo
  have hx1_pos : (0 : K) < x + 1 := of_add_pos hx0 zero_lt_one
  have h8x_ge1 : (1 : K) ≤ ofNat K 8 * x := one_le_ofNat_mul_of_inv_le (by omega) hxlo
  have h4x_le1 : ofNat K 4 * x ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) hxhi
  have h2x_le1 : ofNat K 2 * x ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hx0)) h4x_le1
  have h16x_le4 : ofNat K 16 * x ≤ ofNat K 4 := by
    have := mul_le_mul_of_nonneg_left h4x_le1 (ofNat_nonneg 4)
    have hid : ofNat K 4 * (ofNat K 4 * x) = ofNat K 16 * x := by simp only [ofNat]; grind
    rwa [hid, mul_one] at this
  have h9m16x : (0 : K) ≤ ofNat K 9 - ofNat K 16 * x :=
    sub_nonneg.mpr (le_trans h16x_le4 (ofNat_le_ofNat (by omega)))
  have hx_le1 : x ≤ 1 := by
    have : x ≤ ofNat K 4 * x := by
      have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (K := K) (by omega : 1 ≤ 4)) (le_of_lt hx0)
      rwa [ofNat_one, one_mul'] at this
    exact le_trans this h4x_le1
  have h1mx : (0 : K) ≤ 1 - x := sub_nonneg.mpr hx_le1
  have h4x2_le_x : ofNat K 4 * (x * x) ≤ x := by
    have := mul_le_mul_of_nonneg_right h4x_le1 (le_of_lt hx0)
    rwa [one_mul', mul_assoc] at this
  have h1m_x_4x2 : (0 : K) ≤ 1 - x - ofNat K 4 * (x * x) := by
    have hsum : x + ofNat K 4 * (x * x) ≤ ofNat K 2 * x := by
      have := add_le_add_left x h4x2_le_x
      have hid : x + x = ofNat K 2 * x := by simp only [ofNat]; grind
      rwa [hid] at this
    have hid : 1 - x - ofNat K 4 * (x * x) = 1 - (x + ofNat K 4 * (x * x)) := by grind
    rw [hid]
    exact sub_nonneg.mpr (le_trans hsum h2x_le1)
  have h8x2_le1 : ofNat K 8 * (x * x) ≤ 1 := by
    have h1 : ofNat K 8 * (x * x) = ofNat K 2 * (ofNat K 4 * (x * x)) := by simp only [ofNat]; grind
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left h4x2_le_x (ofNat_nonneg 2)) h2x_le1
  have h5_poly : (0 : K) ≤ ofNat K 5 - ofNat K 8 * x - ofNat K 4 * (x * x) := by
    have h8x_le2 : ofNat K 8 * x ≤ ofNat K 2 := by
      have := mul_le_mul_of_nonneg_left h4x_le1 (ofNat_nonneg 2)
      have hid : ofNat K 2 * (ofNat K 4 * x) = ofNat K 8 * x := by simp only [ofNat]; grind
      rwa [hid, mul_one] at this
    have hsum : ofNat K 8 * x + ofNat K 4 * (x * x) ≤ ofNat K 5 := by
      have h1 : ofNat K 4 * (x * x) ≤ 1 := le_trans h4x2_le_x hx_le1
      have h2 := add_le_add h8x_le2 h1
      have h21 : ofNat K 2 + (1 : K) = ofNat K 3 := by simp only [ofNat]
      rw [h21] at h2
      exact le_trans h2 (ofNat_le_ofNat (by omega))
    have hid : ofNat K 5 - ofNat K 8 * x - ofNat K 4 * (x * x) =
        ofNat K 5 - (ofNat K 8 * x + ofNat K 4 * (x * x)) := by grind
    rw [hid]
    exact sub_nonneg.mpr hsum
  have hq_nn : ∀ j : Fin 5, (0 : K) ≤ q_bb222_mid x j.succ := by
    intro ⟨j, hj⟩
    match j with
    | 0 => exact le_refl 0
    | 1 => exact le_refl 0
    | 2 => exact le_refl 0
    | 3 => exact mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr h8x_ge1)
    | 4 => exact h9m16x
  have hMq : ∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q_bb222_mid x j) := by
    refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fsum6_eq]
      have hid : M_bb222 x 0 0 * q_bb222_mid x 0 + M_bb222 x 0 1 * q_bb222_mid x 1 +
          M_bb222 x 0 2 * q_bb222_mid x 2 + M_bb222 x 0 3 * q_bb222_mid x 3 +
          M_bb222 x 0 4 * q_bb222_mid x 4 + M_bb222 x 0 5 * q_bb222_mid x 5 = ofNat K 16 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact ofNat_nonneg 16
    · rw [fsum6_eq]
      have hid : M_bb222 x 1 0 * q_bb222_mid x 0 + M_bb222 x 1 1 * q_bb222_mid x 1 +
          M_bb222 x 1 2 * q_bb222_mid x 2 + M_bb222 x 1 3 * q_bb222_mid x 3 +
          M_bb222 x 1 4 * q_bb222_mid x 4 + M_bb222 x 1 5 * q_bb222_mid x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : M_bb222 x 2 0 * q_bb222_mid x 0 + M_bb222 x 2 1 * q_bb222_mid x 1 +
          M_bb222 x 2 2 * q_bb222_mid x 2 + M_bb222 x 2 3 * q_bb222_mid x 3 +
          M_bb222 x 2 4 * q_bb222_mid x 4 + M_bb222 x 2 5 * q_bb222_mid x 5 =
          ofNat K 4 * (ofNat K 5 - ofNat K 8 * x - ofNat K 4 * (x * x)) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact mul_nonneg (ofNat_nonneg 4) h5_poly
    · rw [fsum6_eq]
      have hid : M_bb222 x 3 0 * q_bb222_mid x 0 + M_bb222 x 3 1 * q_bb222_mid x 1 +
          M_bb222 x 3 2 * q_bb222_mid x 2 + M_bb222 x 3 3 * q_bb222_mid x 3 +
          M_bb222 x 3 4 * q_bb222_mid x 4 + M_bb222 x 3 5 * q_bb222_mid x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : M_bb222 x 4 0 * q_bb222_mid x 0 + M_bb222 x 4 1 * q_bb222_mid x 1 +
          M_bb222 x 4 2 * q_bb222_mid x 2 + M_bb222 x 4 3 * q_bb222_mid x 3 +
          M_bb222 x 4 4 * q_bb222_mid x 4 + M_bb222 x 4 5 * q_bb222_mid x 5 =
          ofNat K 16 * (1 - x) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact mul_nonneg (ofNat_nonneg 16) h1mx
    · rw [fsum6_eq]
      have hid : M_bb222 x 5 0 * q_bb222_mid x 0 + M_bb222 x 5 1 * q_bb222_mid x 1 +
          M_bb222 x 5 2 * q_bb222_mid x 2 + M_bb222 x 5 3 * q_bb222_mid x 3 +
          M_bb222 x 5 4 * q_bb222_mid x 4 + M_bb222 x 5 5 * q_bb222_mid x 5 =
          ofNat K 4 * (1 - ofNat K 8 * (x * x)) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact mul_nonneg (ofNat_nonneg 4) (sub_nonneg.mpr h8x2_le1)
  have hprimal : fsum 6 (fun j => w_bb222 x j * q_bb222_mid x j) = Fmid := by
    rw [fsum6_eq]
    simp only [w_bb222, q_bb222_mid, Fmid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
  have hlam : ∀ i : Fin 6, (0 : K) ≤ lam_bb222_mid x i := by
    intro ⟨i, hi⟩
    match i with
    | 0 => exact le_refl 0
    | 1 => exact mul_nonneg (mul_nonneg (ofNat_nonneg 2) (le_of_lt hx0)) (le_of_lt hx1_pos)
    | 2 => exact le_refl 0
    | 3 => exact mul_nonneg (mul_nonneg (le_of_lt hx1_pos) (le_of_lt hx1_pos)) (sub_nonneg.mpr h2x_le1)
    | 4 => exact le_refl 0
    | 5 => exact le_refl 0
  have hrc : ∀ j : Fin 5, (0 : K) ≤ w_bb222 x j.succ - fsum 6 (fun i => M_bb222 x i j.succ * lam_bb222_mid x i) := by
    refine forall_fin5_succ (P := fun j => (0 : K) ≤ w_bb222 x j - fsum 6 (fun i => M_bb222 x i j * lam_bb222_mid x i)) ?_ ?_ ?_ ?_ ?_
    · rw [fsum6_eq]
      have hid : w_bb222 x 1 - (M_bb222 x 0 1 * lam_bb222_mid x 0 + M_bb222 x 1 1 * lam_bb222_mid x 1 +
          M_bb222 x 2 1 * lam_bb222_mid x 2 + M_bb222 x 3 1 * lam_bb222_mid x 3 +
          M_bb222 x 4 1 * lam_bb222_mid x 4 + M_bb222 x 5 1 * lam_bb222_mid x 5) =
          ofNat K 8 * (x + 1) * (1 - x - ofNat K 4 * (x * x)) := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 8) (le_of_lt hx1_pos)) h1m_x_4x2
    · rw [fsum6_eq]
      have hid : w_bb222 x 2 - (M_bb222 x 0 2 * lam_bb222_mid x 0 + M_bb222 x 1 2 * lam_bb222_mid x 1 +
          M_bb222 x 2 2 * lam_bb222_mid x 2 + M_bb222 x 3 2 * lam_bb222_mid x 3 +
          M_bb222 x 4 2 * lam_bb222_mid x 4 + M_bb222 x 5 2 * lam_bb222_mid x 5) =
          ofNat K 8 * ((x + 1) * (x + 1)) * (1 - ofNat K 4 * x) := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (le_of_lt hx1_pos) (le_of_lt hx1_pos)))
        (sub_nonneg.mpr h4x_le1)
    · rw [fsum6_eq]
      have hid : w_bb222 x 3 - (M_bb222 x 0 3 * lam_bb222_mid x 0 + M_bb222 x 1 3 * lam_bb222_mid x 1 +
          M_bb222 x 2 3 * lam_bb222_mid x 2 + M_bb222 x 3 3 * lam_bb222_mid x 3 +
          M_bb222 x 4 3 * lam_bb222_mid x 4 + M_bb222 x 5 3 * lam_bb222_mid x 5) =
          ofNat K 4 * (x * x) := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact mul_nonneg (ofNat_nonneg 4) (sq_nonneg x)
    · rw [fsum6_eq]
      have hid : w_bb222 x 4 - (M_bb222 x 0 4 * lam_bb222_mid x 0 + M_bb222 x 1 4 * lam_bb222_mid x 1 +
          M_bb222 x 2 4 * lam_bb222_mid x 2 + M_bb222 x 3 4 * lam_bb222_mid x 3 +
          M_bb222 x 4 4 * lam_bb222_mid x 4 + M_bb222 x 5 4 * lam_bb222_mid x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : w_bb222 x 5 - (M_bb222 x 0 5 * lam_bb222_mid x 0 + M_bb222 x 1 5 * lam_bb222_mid x 1 +
          M_bb222 x 2 5 * lam_bb222_mid x 2 + M_bb222 x 3 5 * lam_bb222_mid x 3 +
          M_bb222 x 4 5 * lam_bb222_mid x 4 + M_bb222 x 5 5 * lam_bb222_mid x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_mid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
      rw [hid]; exact le_refl 0
  have hdual_eq : w_bb222 x 0 - fsum 6 (fun i => M_bb222 x i 0 * lam_bb222_mid x i) = Fmid := by
    rw [fsum6_eq]
    simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_mid, Fmid, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, ofNat]; grind
  have hcert := lp_strong_duality_certificate (M_bb222 x) (w_bb222 x) (q_bb222_mid x)
    (lam_bb222_mid x) Fmid hlam hrc hdual_eq hprimal
  exact ⟨hq_nn, hMq, hcert.1, hcert.2⟩

-- --- Regime 3: `b = 3` (`1/4 ≤ x ≤ 1/3`), exact LP value `-28x^2 + 12x + 9` ---

def q_bb222_b3 (x : K) (j : Fin 6) : K :=
  match j.val with
  | 0 => 1
  | 2 => (1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))
  | 4 => ofNat K 14 * x / (x + 1)
  | 5 => ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
         (ofNat K 8 * ((x + 1) * (x + 1)))
  | _ => 0

def lam_bb222_b3 (x : K) (i : Fin 6) : K :=
  match i.val with
  | 1 => (x + 1) / ofNat K 2
  | 3 => (x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4
  | 5 => (ofNat K 4 * x - 1) / ofNat K 4
  | _ => 0

/-- Exact primal-dual optimality of `F(x) = -28x^2 + 12x + 9` on `1/4 ≤ x ≤ 1/3`,
covering the extremal point `(3, 3, 2, 2, 2)` at `x = 1/3`. -/
theorem bb222_lp_exact_b3 {x : K} (hxlo : 1 / ofNat K 4 ≤ x) (hxhi : x ≤ 1 / ofNat K 3) :
    let Fb3 := -(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9
    (∀ j : Fin 5, (0 : K) ≤ q_bb222_b3 x j.succ) ∧
    (∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q_bb222_b3 x j)) ∧
    fsum 6 (fun j => w_bb222 x j * q_bb222_b3 x j) = Fb3 ∧
    (∀ q : Fin 6 → K, q 0 = 1 → (∀ j : Fin 5, (0 : K) ≤ q j.succ) →
      (∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q j)) →
      Fb3 ≤ fsum 6 (fun j => w_bb222 x j * q j)) := by
  intro Fb3
  have hx0 : (0 : K) < x := lt_of_lt_of_le (div_pos zero_lt_one (ofNat_pos (by omega))) hxlo
  have hx1_pos : (0 : K) < x + 1 := of_add_pos hx0 zero_lt_one
  have hx1_ne : x + 1 ≠ 0 := ne_of_gt hx1_pos
  have hx1sq_pos : (0 : K) < (x + 1) * (x + 1) := mul_pos hx1_pos hx1_pos
  have hD_pos : (0 : K) < ofNat K 8 * ((x + 1) * (x + 1)) := mul_pos (ofNat_pos (by omega)) hx1sq_pos
  have hD_ne : ofNat K 8 * ((x + 1) * (x + 1)) ≠ 0 := ne_of_gt hD_pos
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt h4_pos
  have h4x_ge1 : (1 : K) ≤ ofNat K 4 * x := one_le_ofNat_mul_of_inv_le (by omega) hxlo
  have h3x_le1 : ofNat K 3 * x ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) hxhi
  have h2x_le1 : ofNat K 2 * x ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hx0)) h3x_le1
  have h4x_le3 : ofNat K 4 * x ≤ ofNat K 3 := by
    have h1 := mul_le_mul_of_nonneg_left h3x_le1 (ofNat_nonneg 4)
    rw [mul_one] at h1
    have h3 : ofNat K 3 * (ofNat K 4 * x) ≤ ofNat K 3 * ofNat K 3 := by
      have hid : ofNat K 3 * (ofNat K 4 * x) = ofNat K 4 * (ofNat K 3 * x) := by grind
      rw [hid, ← ofNat_mul]
      exact le_trans h1 (ofNat_le_ofNat (by omega))
    have hdiv := div_le_div_of_nonneg_right h3 (ofNat_pos (K := K) (by omega : 0 < 3))
    rw [mul_comm (ofNat K 3) (ofNat K 4 * x),
        mul_div_cancel (ofNat_ne_zero (by omega)),
        mul_div_cancel (ofNat_ne_zero (by omega))] at hdiv
    exact hdiv
  have h8x2_le1 : ofNat K 8 * (x * x) ≤ 1 := by
    have h9x2_le1 : ofNat K 9 * (x * x) ≤ 1 := by
      have hid : ofNat K 9 * (x * x) = (ofNat K 3 * x) * (ofNat K 3 * x) := by
        simp only [ofNat]; grind
      rw [hid]
      have h1 := mul_le_mul_of_nonneg_left h3x_le1 (mul_nonneg (ofNat_nonneg 3) (le_of_lt hx0))
      rw [mul_one] at h1
      exact le_trans h1 h3x_le1
    exact le_trans (mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (sq_nonneg x)) h9x2_le1
  have h32x_le18 : ofNat K 32 * x ≤ ofNat K 18 := by
    have h1 := mul_le_mul_of_nonneg_left h3x_le1 (ofNat_nonneg 11)
    rw [mul_one] at h1
    have h2 : ofNat K 32 * x ≤ ofNat K 11 * (ofNat K 3 * x) := by
      have hid : ofNat K 11 * (ofNat K 3 * x) = ofNat K 33 * x := by
        rw [← mul_assoc, ← ofNat_mul]
      rw [hid]
      exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt hx0)
    exact le_trans (le_trans h2 h1) (ofNat_le_ofNat (by omega))
  have hq_nn : ∀ j : Fin 5, (0 : K) ≤ q_bb222_b3 x j.succ := by
    intro ⟨j, hj⟩
    match j with
    | 0 => exact le_refl 0
    | 1 => exact div_nonneg (sub_nonneg.mpr h8x2_le1) hD_pos
    | 2 => exact le_refl 0
    | 3 => exact div_nonneg (mul_nonneg (ofNat_nonneg 14) (le_of_lt hx0)) hx1_pos
    | 4 => exact div_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 7) (sub_nonneg.mpr h4x_le3))
        (of_add_nonneg (ofNat_nonneg 3) (mul_nonneg (ofNat_nonneg 4) (le_of_lt hx0)))) hD_pos
  have hclear1 (a : K) : a / (x + 1) * (ofNat K 8 * ((x + 1) * (x + 1))) = a * (ofNat K 8 * (x + 1)) := by
    have hsplit : ofNat K 8 * ((x + 1) * (x + 1)) = (x + 1) * (ofNat K 8 * (x + 1)) := by grind
    rw [hsplit, ← mul_assoc, div_mul_cancel hx1_ne]
  have hMq : ∀ i : Fin 6, (0 : K) ≤ fsum 6 (fun j => M_bb222 x i j * q_bb222_b3 x j) := by
    refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [fsum6_eq]
      have hid : M_bb222 x 0 0 * q_bb222_b3 x 0 + M_bb222 x 0 1 * q_bb222_b3 x 1 +
          M_bb222 x 0 2 * q_bb222_b3 x 2 + M_bb222 x 0 3 * q_bb222_b3 x 3 +
          M_bb222 x 0 4 * q_bb222_b3 x 4 + M_bb222 x 0 5 * q_bb222_b3 x 5 =
          ofNat K 2 * (ofNat K 16 * x + ofNat K 9) / ((x + 1) * (x + 1)) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (ofNat K 9 + ofNat K 9 * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
            ofNat K 14 * x / (x + 1) +
            ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) / (ofNat K 8 * ((x + 1) * (x + 1))) -
            ofNat K 2 * (ofNat K 16 * x + ofNat K 9) / ((x + 1) * (x + 1))) *
            (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
          have hlast : ofNat K 2 * (ofNat K 16 * x + ofNat K 9) / ((x + 1) * (x + 1)) *
              (ofNat K 8 * ((x + 1) * (x + 1))) = ofNat K 2 * (ofNat K 16 * x + ofNat K 9) * ofNat K 8 := by
            rw [mul_comm (ofNat K 8) ((x + 1) * (x + 1)), ← mul_assoc, div_mul_cancel (ne_of_gt hx1sq_pos)]
          rw [sub_mul, right_distrib, right_distrib, right_distrib,
              mul_assoc (ofNat K 9), div_mul_cancel hD_ne,
              hclear1, div_mul_cancel hD_ne, hlast]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 2 * (ofNat K 16 * x + ofNat K 9) / ((x + 1) * (x + 1))) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h hD_ne
      rw [hid]
      exact div_nonneg (mul_nonneg (ofNat_nonneg 2)
        (of_add_nonneg (mul_nonneg (ofNat_nonneg 16) (le_of_lt hx0)) (ofNat_nonneg 9))) hx1sq_pos
    · rw [fsum6_eq]
      have hid : M_bb222 x 1 0 * q_bb222_b3 x 0 + M_bb222 x 1 1 * q_bb222_b3 x 1 +
          M_bb222 x 1 2 * q_bb222_b3 x 2 + M_bb222 x 1 3 * q_bb222_b3 x 3 +
          M_bb222 x 1 4 * q_bb222_b3 x 4 + M_bb222 x 1 5 * q_bb222_b3 x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (ofNat K 9 * (x - 1) +
            ofNat K 9 * (x + 1) * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
            x * (ofNat K 14 * x / (x + 1)) +
            (x + 1) * (ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
              (ofNat K 8 * ((x + 1) * (x + 1))))) * (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
          rw [right_distrib, right_distrib, right_distrib,
              mul_assoc (ofNat K 9 * (x + 1)), div_mul_cancel hD_ne,
              mul_assoc x, hclear1,
              mul_assoc (x + 1), div_mul_cancel hD_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h hD_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : M_bb222 x 2 0 * q_bb222_b3 x 0 + M_bb222 x 2 1 * q_bb222_b3 x 1 +
          M_bb222 x 2 2 * q_bb222_b3 x 2 + M_bb222 x 2 3 * q_bb222_b3 x 3 +
          M_bb222 x 2 4 * q_bb222_b3 x 4 + M_bb222 x 2 5 * q_bb222_b3 x 5 =
          ofNat K 18 - ofNat K 32 * x := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (ofNat K 9 * ((x - 1) * (x - 1)) +
            ofNat K 9 * ((x + 1) * (x + 1)) * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
            (x * x - 1) * (ofNat K 14 * x / (x + 1)) +
            (x + 1) * (x + 1) * (ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
              (ofNat K 8 * ((x + 1) * (x + 1)))) - (ofNat K 18 - ofNat K 32 * x)) *
            (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
          rw [sub_mul, right_distrib, right_distrib, right_distrib,
              mul_assoc (ofNat K 9 * ((x + 1) * (x + 1))), div_mul_cancel hD_ne,
              mul_assoc (x * x - 1), hclear1,
              mul_assoc ((x + 1) * (x + 1)), div_mul_cancel hD_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + (ofNat K 18 - ofNat K 32 * x)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h hD_ne
      rw [hid]; exact sub_nonneg.mpr h32x_le18
    · rw [fsum6_eq]
      have hid : M_bb222 x 3 0 * q_bb222_b3 x 0 + M_bb222 x 3 1 * q_bb222_b3 x 1 +
          M_bb222 x 3 2 * q_bb222_b3 x 2 + M_bb222 x 3 3 * q_bb222_b3 x 3 +
          M_bb222 x 3 4 * q_bb222_b3 x 4 + M_bb222 x 3 5 * q_bb222_b3 x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (-(ofNat K 7) +
            -(ofNat K 7) * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
            ofNat K 14 * x / (x + 1) +
            ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
              (ofNat K 8 * ((x + 1) * (x + 1)))) * (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
          rw [right_distrib, right_distrib, right_distrib,
              mul_assoc (-(ofNat K 7)), div_mul_cancel hD_ne,
              hclear1, div_mul_cancel hD_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h hD_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : M_bb222 x 4 0 * q_bb222_b3 x 0 + M_bb222 x 4 1 * q_bb222_b3 x 1 +
          M_bb222 x 4 2 * q_bb222_b3 x 2 + M_bb222 x 4 3 * q_bb222_b3 x 3 +
          M_bb222 x 4 4 * q_bb222_b3 x 4 + M_bb222 x 4 5 * q_bb222_b3 x 5 =
          ofNat K 14 / (x + 1) := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (-(ofNat K 7) * (x - 1) +
            -(ofNat K 7) * (x + 1) * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
            x * (ofNat K 14 * x / (x + 1)) +
            (x + 1) * (ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
              (ofNat K 8 * ((x + 1) * (x + 1)))) - ofNat K 14 / (x + 1)) *
            (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
          rw [sub_mul, right_distrib, right_distrib, right_distrib,
              mul_assoc (-(ofNat K 7) * (x + 1)), div_mul_cancel hD_ne,
              mul_assoc x, hclear1,
              mul_assoc (x + 1), div_mul_cancel hD_ne, hclear1]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 14 / (x + 1)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h hD_ne
      rw [hid]; exact div_nonneg (ofNat_nonneg 14) hx1_pos
    · rw [fsum6_eq]
      have hid : M_bb222 x 5 0 * q_bb222_b3 x 0 + M_bb222 x 5 1 * q_bb222_b3 x 1 +
          M_bb222 x 5 2 * q_bb222_b3 x 2 + M_bb222 x 5 3 * q_bb222_b3 x 3 +
          M_bb222 x 5 4 * q_bb222_b3 x 4 + M_bb222 x 5 5 * q_bb222_b3 x 5 = 0 := by
        simp only [M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, q_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one, one_mul']
        have hmul : (-(ofNat K 7) * ((x - 1) * (x - 1)) +
            -(ofNat K 7) * ((x + 1) * (x + 1)) * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
            (x * x - 1) * (ofNat K 14 * x / (x + 1)) +
            (x + 1) * (x + 1) * (ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
              (ofNat K 8 * ((x + 1) * (x + 1))))) * (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
          rw [right_distrib, right_distrib, right_distrib,
              mul_assoc (-(ofNat K 7) * ((x + 1) * (x + 1))), div_mul_cancel hD_ne,
              mul_assoc (x * x - 1), hclear1,
              mul_assoc ((x + 1) * (x + 1)), div_mul_cancel hD_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h hD_ne
      rw [hid]; exact le_refl 0
  have hprimal : fsum 6 (fun j => w_bb222 x j * q_bb222_b3 x j) = Fb3 := by
    rw [fsum6_eq]
    simp only [w_bb222, q_bb222_b3, Fb3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, mul_one]
    have hmul : ((1 - x) * (1 - x) +
        (1 + x) * (1 + x) * ((1 - ofNat K 8 * (x * x)) / (ofNat K 8 * ((x + 1) * (x + 1)))) +
        (1 - x) * (1 + x) * (ofNat K 14 * x / (x + 1)) +
        (1 + x) * (1 + x) * (ofNat K 7 * (ofNat K 3 - ofNat K 4 * x) * (ofNat K 3 + ofNat K 4 * x) /
          (ofNat K 8 * ((x + 1) * (x + 1)))) -
        (-(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9)) *
        (ofNat K 8 * ((x + 1) * (x + 1))) = 0 := by
      rw [sub_mul, right_distrib, right_distrib, right_distrib,
          mul_assoc ((1 + x) * (1 + x)), div_mul_cancel hD_ne,
          mul_assoc ((1 - x) * (1 + x)), hclear1,
          mul_assoc ((1 + x) * (1 + x)), div_mul_cancel hD_ne]
      simp only [ofNat]; grind
    rcases mul_eq_zero_iff.mp hmul with h | h
    · have := congrArg (· + (-(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9)) h
      simpa [sub_add_cancel, zero_add'] using this
    · exact absurd h hD_ne
  have hlam : ∀ i : Fin 6, (0 : K) ≤ lam_bb222_b3 x i := by
    intro ⟨i, hi⟩
    match i with
    | 0 => exact le_refl 0
    | 1 => exact div_nonneg (le_of_lt hx1_pos) h2_pos
    | 2 => exact le_refl 0
    | 3 => exact div_nonneg (mul_nonneg (le_of_lt hx1sq_pos) (sub_nonneg.mpr h4x_le3)) h4_pos
    | 4 => exact le_refl 0
    | 5 => exact div_nonneg (sub_nonneg.mpr h4x_ge1) h4_pos
  have hclear2 (a : K) : a / ofNat K 2 * ofNat K 4 = a * ofNat K 2 := by
    have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := ofNat_mul 2 2
    rw [h4eq, ← mul_assoc, div_mul_cancel (ne_of_gt h2_pos)]
  have hrc : ∀ j : Fin 5, (0 : K) ≤ w_bb222 x j.succ - fsum 6 (fun i => M_bb222 x i j.succ * lam_bb222_b3 x i) := by
    refine forall_fin5_succ (P := fun j => (0 : K) ≤ w_bb222 x j - fsum 6 (fun i => M_bb222 x i j * lam_bb222_b3 x i)) ?_ ?_ ?_ ?_ ?_
    · rw [fsum6_eq]
      have hid : w_bb222 x 1 - (M_bb222 x 0 1 * lam_bb222_b3 x 0 + M_bb222 x 1 1 * lam_bb222_b3 x 1 +
          M_bb222 x 2 1 * lam_bb222_b3 x 2 + M_bb222 x 3 1 * lam_bb222_b3 x 3 +
          M_bb222 x 4 1 * lam_bb222_b3 x 4 + M_bb222 x 5 1 * lam_bb222_b3 x 5) =
          ofNat K 8 * (x + 1) * (1 - ofNat K 2 * x) := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one]
        have hmul : ((1 - x) * (1 + x) - (ofNat K 9 * x * ((x + 1) / ofNat K 2) +
            -(ofNat K 7) * ((x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4) +
            -(ofNat K 7) * (x * x - 1) * ((ofNat K 4 * x - 1) / ofNat K 4)) -
            ofNat K 8 * (x + 1) * (1 - ofNat K 2 * x)) * ofNat K 4 = 0 := by
          rw [sub_mul, sub_mul, right_distrib, right_distrib,
              mul_assoc (ofNat K 9 * x), hclear2,
              mul_assoc (-(ofNat K 7)), div_mul_cancel h4_ne,
              mul_assoc (-(ofNat K 7) * (x * x - 1)), div_mul_cancel h4_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + ofNat K 8 * (x + 1) * (1 - ofNat K 2 * x)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h4_ne
      rw [hid]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 8) (le_of_lt hx1_pos)) (sub_nonneg.mpr h2x_le1)
    · rw [fsum6_eq]
      have hid : w_bb222 x 2 - (M_bb222 x 0 2 * lam_bb222_b3 x 0 + M_bb222 x 1 2 * lam_bb222_b3 x 1 +
          M_bb222 x 2 2 * lam_bb222_b3 x 2 + M_bb222 x 3 2 * lam_bb222_b3 x 3 +
          M_bb222 x 4 2 * lam_bb222_b3 x 4 + M_bb222 x 5 2 * lam_bb222_b3 x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one]
        have hmul : ((1 + x) * (1 + x) - (ofNat K 9 * (x + 1) * ((x + 1) / ofNat K 2) +
            -(ofNat K 7) * ((x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4) +
            -(ofNat K 7) * ((x + 1) * (x + 1)) * ((ofNat K 4 * x - 1) / ofNat K 4))) * ofNat K 4 = 0 := by
          have hinner : (ofNat K 9 * (x + 1) * ((x + 1) / ofNat K 2) +
              -(ofNat K 7) * ((x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4) +
              -(ofNat K 7) * ((x + 1) * (x + 1)) * ((ofNat K 4 * x - 1) / ofNat K 4)) * ofNat K 4 =
              ofNat K 9 * (x + 1) * ((x + 1) * ofNat K 2) +
              -(ofNat K 7) * ((x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x)) +
              -(ofNat K 7) * ((x + 1) * (x + 1)) * (ofNat K 4 * x - 1) := by
            rw [right_distrib, right_distrib,
                mul_assoc (ofNat K 9 * (x + 1)), hclear2,
                mul_assoc (-(ofNat K 7)), div_mul_cancel h4_ne,
                mul_assoc (-(ofNat K 7) * ((x + 1) * (x + 1))), div_mul_cancel h4_ne]
          rw [sub_mul, hinner]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h4_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : w_bb222 x 3 - (M_bb222 x 0 3 * lam_bb222_b3 x 0 + M_bb222 x 1 3 * lam_bb222_b3 x 1 +
          M_bb222 x 2 3 * lam_bb222_b3 x 2 + M_bb222 x 3 3 * lam_bb222_b3 x 3 +
          M_bb222 x 4 3 * lam_bb222_b3 x 4 + M_bb222 x 5 3 * lam_bb222_b3 x 5) =
          (1 - ofNat K 2 * x) * (1 - ofNat K 2 * x) := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one, one_mul']
        have hmul : ((1 - x) * (1 - x) - ((x - 1) * ((x + 1) / ofNat K 2) +
            (x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4 +
            (x - 1) * (x - 1) * ((ofNat K 4 * x - 1) / ofNat K 4)) -
            (1 - ofNat K 2 * x) * (1 - ofNat K 2 * x)) * ofNat K 4 = 0 := by
          rw [sub_mul, sub_mul, right_distrib, right_distrib,
              mul_assoc (x - 1), hclear2,
              div_mul_cancel h4_ne,
              mul_assoc ((x - 1) * (x - 1)), div_mul_cancel h4_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · have := congrArg (· + (1 - ofNat K 2 * x) * (1 - ofNat K 2 * x)) h
          simpa [sub_add_cancel, zero_add'] using this
        · exact absurd h h4_ne
      rw [hid]; exact sq_nonneg _
    · rw [fsum6_eq]
      have hid : w_bb222 x 4 - (M_bb222 x 0 4 * lam_bb222_b3 x 0 + M_bb222 x 1 4 * lam_bb222_b3 x 1 +
          M_bb222 x 2 4 * lam_bb222_b3 x 2 + M_bb222 x 3 4 * lam_bb222_b3 x 3 +
          M_bb222 x 4 4 * lam_bb222_b3 x 4 + M_bb222 x 5 4 * lam_bb222_b3 x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one, one_mul']
        have hmul : ((1 - x) * (1 + x) - (x * ((x + 1) / ofNat K 2) +
            (x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4 +
            (x * x - 1) * ((ofNat K 4 * x - 1) / ofNat K 4))) * ofNat K 4 = 0 := by
          rw [sub_mul, right_distrib, right_distrib,
              mul_assoc x, hclear2,
              div_mul_cancel h4_ne,
              mul_assoc (x * x - 1), div_mul_cancel h4_ne]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h4_ne
      rw [hid]; exact le_refl 0
    · rw [fsum6_eq]
      have hid : w_bb222 x 5 - (M_bb222 x 0 5 * lam_bb222_b3 x 0 + M_bb222 x 1 5 * lam_bb222_b3 x 1 +
          M_bb222 x 2 5 * lam_bb222_b3 x 2 + M_bb222 x 3 5 * lam_bb222_b3 x 3 +
          M_bb222 x 4 5 * lam_bb222_b3 x 4 + M_bb222 x 5 5 * lam_bb222_b3 x 5) = 0 := by
        simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_b3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one, one_mul']
        have hmul : ((1 + x) * (1 + x) - ((x + 1) * ((x + 1) / ofNat K 2) +
            (x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4 +
            (x + 1) * (x + 1) * ((ofNat K 4 * x - 1) / ofNat K 4))) * ofNat K 4 = 0 := by
          have hinner : ((x + 1) * ((x + 1) / ofNat K 2) +
              (x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4 +
              (x + 1) * (x + 1) * ((ofNat K 4 * x - 1) / ofNat K 4)) * ofNat K 4 =
              (x + 1) * ((x + 1) * ofNat K 2) +
              (x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) +
              (x + 1) * (x + 1) * (ofNat K 4 * x - 1) := by
            rw [right_distrib, right_distrib,
                mul_assoc (x + 1), hclear2,
                div_mul_cancel h4_ne,
                mul_assoc ((x + 1) * (x + 1)), div_mul_cancel h4_ne]
          rw [sub_mul, hinner]
          simp only [ofNat]; grind
        rcases mul_eq_zero_iff.mp hmul with h | h
        · exact h
        · exact absurd h h4_ne
      rw [hid]; exact le_refl 0
  have hdual_eq : w_bb222 x 0 - fsum 6 (fun i => M_bb222 x i 0 * lam_bb222_b3 x i) = Fb3 := by
    rw [fsum6_eq]
    simp only [w_bb222, M_bb222, idxDiv3, idxMod3, cQubit3, pairOrbitL, fin2_val_0, fin2_val_1, fin3_val_0, fin3_val_1, fin3_val_2, lam_bb222_b3, Fb3, fin6_val_0, fin6_val_1, fin6_val_2, fin6_val_3, fin6_val_4, fin6_val_5, mul_zero, add_zero, zero_add', mul_one]
    have hmul : ((1 - x) * (1 - x) - (ofNat K 9 * (x - 1) * ((x + 1) / ofNat K 2) +
        -(ofNat K 7) * ((x + 1) * (x + 1) * (ofNat K 3 - ofNat K 4 * x) / ofNat K 4) +
        -(ofNat K 7) * ((x - 1) * (x - 1)) * ((ofNat K 4 * x - 1) / ofNat K 4)) -
        (-(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9)) * ofNat K 4 = 0 := by
      rw [sub_mul, sub_mul, right_distrib, right_distrib,
          mul_assoc (ofNat K 9 * (x - 1)), hclear2,
          mul_assoc (-(ofNat K 7)), div_mul_cancel h4_ne,
          mul_assoc (-(ofNat K 7) * ((x - 1) * (x - 1))), div_mul_cancel h4_ne]
      simp only [ofNat]; grind
    rcases mul_eq_zero_iff.mp hmul with h | h
    · have := congrArg (· + (-(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9)) h
      simpa [sub_add_cancel, zero_add'] using this
    · exact absurd h h4_ne
  have hcert := lp_strong_duality_certificate (M_bb222 x) (w_bb222 x) (q_bb222_b3 x)
    (lam_bb222_b3 x) Fb3 hlam hrc hdual_eq hprimal
  exact ⟨hq_nn, hMq, hcert.1, hcert.2⟩

/-- Exact extremal evaluation at `(3, 3, 2, 2, 2)` over any ordered field `K`:
`F(1/3) = 89/9`, `h_P(3, 3, 2, 2, 2) = (1 - 1/3)^2 / (89/9) = 4/89`,
`h_S(3, 3, 2, 2, 2) = 1/24`, and `h_P / h_S = 96/89`. -/
theorem sharp_five_factor_extremal_33222 :
    let x : K := 1 / ofNat K 3
    let F : K := -(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9
    let hP : K := (1 - x) * (1 - x) / F
    let hS : K := 1 / ofNat K 24
    F = ofNat K 89 / ofNat K 9 ∧
    hP = ofNat K 4 / ofNat K 89 ∧
    hP / hS = ofNat K 96 / ofNat K 89 := by
  intro x F hP hS
  have hx3 : ofNat K 3 * x = 1 := by
    change ofNat K 3 * (1 / ofNat K 3) = 1
    rw [mul_div_assoc, mul_one, div_self (ofNat_ne_zero (by omega))]
  have h9ne : ofNat K 9 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h89ne : ofNat K 89 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h24ne : ofNat K 24 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have hF : F = ofNat K 89 / ofNat K 9 := by
    have hmul : F * ofNat K 9 = ofNat K 89 := by
      dsimp only [F]
      have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
      have hid : (-(ofNat K 28) * (x * x) + ofNat K 12 * x + ofNat K 9) * ofNat K 9 =
          -(ofNat K 28) * ((ofNat K 3 * x) * (ofNat K 3 * x)) +
          ofNat K 12 * ofNat K 3 * (ofNat K 3 * x) + ofNat K 9 * ofNat K 9 := by
        rw [h9]; grind
      rw [hid, hx3, mul_one, mul_one, mul_one]
      simp only [ofNat]; grind
    have := congrArg (· / ofNat K 9) hmul
    rwa [mul_div_cancel h9ne] at this
  have hhP : hP = ofNat K 4 / ofNat K 89 := by
    dsimp only [hP]
    rw [hF]
    have h1mx : (1 - x) * (1 - x) = ofNat K 4 / ofNat K 9 := by
      have hmul : (1 - x) * (1 - x) * ofNat K 9 = ofNat K 4 := by
        have h9 : ofNat K 9 = ofNat K 3 * ofNat K 3 := ofNat_mul 3 3
        have hid : (1 - x) * (1 - x) * ofNat K 9 = (ofNat K 3 - ofNat K 3 * x) * (ofNat K 3 - ofNat K 3 * x) := by
          rw [h9]; grind
        rw [hid, hx3]; simp only [ofNat]; grind
      have := congrArg (· / ofNat K 9) hmul
      rwa [mul_div_cancel h9ne] at this
    rw [h1mx]
    have hFne : ofNat K 89 / ofNat K 9 ≠ (0 : K) :=
      ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
    apply (div_eq_div_iff hFne h89ne).mpr
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm (ofNat K 4) (ofNat K 89)]
  refine ⟨hF, hhP, ?_⟩
  rw [hhP]
  have hSne : hS ≠ (0 : K) := ne_of_gt (div_pos zero_lt_one (ofNat_pos (by omega)))
  apply (div_eq_div_iff hSne h89ne).mpr
  dsimp only [hS]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_one]
  apply (div_eq_div_iff h89ne h24ne).mpr
  simp only [← ofNat_mul]

/-- Zero-calculus algebraic monotonicity of `g(x) = (1 - x)(1 + K (1 + 2x)^2)` on
`0 ≤ x1 ≤ x2 ≤ 1/3` for any `K ≥ 1`. -/
theorem cubic_tail_monotone {x1 x2 cK : K}
    (hx1 : (0 : K) ≤ x1) (h12 : x1 ≤ x2) (hx2 : x2 ≤ 1 / ofNat K 3) (hK : (1 : K) ≤ cK) :
    (1 - x1) * (1 + cK * ((1 + ofNat K 2 * x1) * (1 + ofNat K 2 * x1))) ≤
    (1 - x2) * (1 + cK * ((1 + ofNat K 2 * x2) * (1 + ofNat K 2 * x2))) := by
  apply sub_nonneg.mp
  have hid :
      (1 - x2) * (1 + cK * ((1 + ofNat K 2 * x2) * (1 + ofNat K 2 * x2))) -
      (1 - x1) * (1 + cK * ((1 + ofNat K 2 * x1) * (1 + ofNat K 2 * x1))) =
      (x2 - x1) * (ofNat K 3 * cK - 1 - ofNat K 4 * cK * (x1 * x1 + x1 * x2 + x2 * x2)) := by
    simp only [ofNat]; grind
  rw [hid]
  have hx2_nn : (0 : K) ≤ x2 := le_trans hx1 h12
  have h3x1 : ofNat K 3 * x1 ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) (le_trans h12 hx2)
  have h3x2 : ofNat K 3 * x2 ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) hx2
  have h9sum : ofNat K 9 * (x1 * x1 + x1 * x2 + x2 * x2) ≤ ofNat K 3 := by
    have hsq1 : (ofNat K 3 * x1) * (ofNat K 3 * x1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3x1 (mul_nonneg (ofNat_nonneg 3) hx1)
      rw [mul_one] at this; exact le_trans this h3x1
    have hsq12 : (ofNat K 3 * x1) * (ofNat K 3 * x2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3x2 (mul_nonneg (ofNat_nonneg 3) hx1)
      rw [mul_one] at this; exact le_trans this h3x1
    have hsq2 : (ofNat K 3 * x2) * (ofNat K 3 * x2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3x2 (mul_nonneg (ofNat_nonneg 3) hx2_nn)
      rw [mul_one] at this; exact le_trans this h3x2
    have hadd := add_le_add (add_le_add hsq1 hsq12) hsq2
    have hlhs : (ofNat K 3 * x1) * (ofNat K 3 * x1) + (ofNat K 3 * x1) * (ofNat K 3 * x2) +
        (ofNat K 3 * x2) * (ofNat K 3 * x2) = ofNat K 9 * (x1 * x1 + x1 * x2 + x2 * x2) := by
      simp only [ofNat]; grind
    have hrhs : (1 : K) + 1 + 1 = ofNat K 3 := by simp only [ofNat]; grind
    rwa [hlhs, hrhs] at hadd
  have hfactor : (0 : K) ≤ ofNat K 3 * cK - 1 - ofNat K 4 * cK * (x1 * x1 + x1 * x2 + x2 * x2) := by
    have h9 : ofNat K 15 * cK - ofNat K 9 ≤
        ofNat K 9 * (ofNat K 3 * cK - 1 - ofNat K 4 * cK * (x1 * x1 + x1 * x2 + x2 * x2)) := by
      apply sub_nonneg.mp
      have hid2 : ofNat K 9 * (ofNat K 3 * cK - 1 - ofNat K 4 * cK * (x1 * x1 + x1 * x2 + x2 * x2)) -
          (ofNat K 15 * cK - ofNat K 9) =
          ofNat K 4 * cK * (ofNat K 3 - ofNat K 9 * (x1 * x1 + x1 * x2 + x2 * x2)) := by
        simp only [ofNat]; grind
      rw [hid2]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 4) (le_trans zero_le_one hK)) (sub_nonneg.mpr h9sum)
    have h15 : (0 : K) ≤ ofNat K 15 * cK - ofNat K 9 := by
      have := mul_le_mul_of_nonneg_left hK (ofNat_nonneg 15)
      rw [mul_one] at this
      exact sub_nonneg.mpr (le_trans (ofNat_le_ofNat (by omega)) this)
    have h9nn := le_trans h15 h9
    have hdiv := div_nonneg h9nn (ofNat_pos (K := K) (by omega : 0 < 9))
    rwa [mul_comm, mul_div_cancel (ofNat_ne_zero (K := K) (by omega : 0 < 9))] at hdiv
  exact mul_nonneg (sub_nonneg.mpr h12) hfactor

/-- Every non-extremal branch lower bound in Theorem 1 of `sharp-five-factor-ppt-gap.tex`
strictly exceeds the extremal ratio `96/89` (and strict neighbors of `(3,3,2,2,2)`
strictly exceed `4/89`) over any ordered field `K`. -/
theorem five_factor_all_case_bounds_gt_96_89 :
    ofNat K 96 / ofNat K 89 < ofNat K 19208 / ofNat K 15523 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 1458 / ofNat K 1331 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 1024 / ofNat K 801 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 15625 / ofNat K 10854 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 23328 / ofNat K 14825 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 96 / ofNat K 83 ∧
    ofNat K 4 / ofNat K 89 < ofNat K 9 / ofNat K 199 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 432 / ofNat K 301 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 48 / ofNat K 41 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 400 / ofNat K 317 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 300 / ofNat K 269 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ofNat_div_lt_ofNat_div (by omega) (by omega) (by decide)

end SharpFiveFactorGap

end WHTensorNorm
