/-
  PPTBell/OrderedLog.lean

  Provides:
  1. Computable exact rational type `RatC` with GCD reduction and an exact
     order-preserving field homomorphism `RatC.toField` into any `OrderedField K`,
     enabling zero-`native_decide` kernel verification of rational matrix and
     logarithmic interval certificates.
  2. `OrderedFieldWithLog K` extending `OrderedField K` with natural logarithm `log`,
     its multiplicative/convexity laws (`log_one`, `log_mul`, `log_le_sub_one`),
     and the degree-3 `2 atanh((z-1)/(z+1))` interval bound on `[1, 2]`.
  3. Unconditional derivations of `log_inv`, `log_div`, `log_mono`, `log_pow`,
     exact power-of-two range reduction, and the commuting dual support lower bound
     (Gibbs / normalized log-sum inequality) used in Section 4.
-/

import PPTBell.RatBasic

namespace PPTBell

open OrderedField

/-! ## Basic Field & Power Helpers -/

section FieldHelpers

variable {K : Type} [OrderedField K]

theorem add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rw [zero_add'] at h
  exact h

theorem add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h := add_lt_add_left a hb
  rw [add_zero] at h
  exact lt_trans ha h

theorem div_eq_iff {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, mul_div_cancel hb]

instance : Trans (· ≤ · : K → K → Prop) (· ≤ · : K → K → Prop) (· ≤ · : K → K → Prop) where
  trans := le_trans

instance : Trans (· ≤ · : K → K → Prop) (· < · : K → K → Prop) (· < · : K → K → Prop) where
  trans := lt_of_le_of_lt

instance : Trans (· < · : K → K → Prop) (· ≤ · : K → K → Prop) (· < · : K → K → Prop) where
  trans := lt_of_lt_of_le

instance : Trans (· < · : K → K → Prop) (· < · : K → K → Prop) (· < · : K → K → Prop) where
  trans := lt_trans

def powF (x : K) : Nat → K
  | 0 => 1
  | n + 1 => powF x n * x

theorem powF_zero (x : K) : powF x 0 = 1 := rfl
theorem powF_succ (x : K) (n : Nat) : powF x (n + 1) = powF x n * x := rfl

theorem powF_pos {x : K} (hx : (0 : K) < x) (n : Nat) : (0 : K) < powF x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => rw [powF_succ]; exact mul_pos ih hx

theorem powF_nonneg {x : K} (hx : (0 : K) ≤ x) (n : Nat) : (0 : K) ≤ powF x n := by
  induction n with
  | zero => exact zero_le_one
  | succ k ih => rw [powF_succ]; exact mul_nonneg ih hx

theorem neg_lt_zero' {x : K} (hx : (0 : K) < x) : -x < (0 : K) := by
  have h := add_lt_add_right (-x) hx
  rw [zero_add', add_neg_cancel'] at h
  exact h

theorem ofInt_le_ofInt' {a b : Int} (h : a ≤ b) : ofInt K a ≤ ofInt K b := by
  have hdiff : (0 : K) ≤ ofInt K (b - a) := by
    cases hba : (b - a) with
    | ofNat n => exact ofNat_nonneg n
    | negSucc n => omega
  have hsub : ofInt K (b - a) = ofInt K b - ofInt K a := by
    have : b - a = b + (-a) := by omega
    rw [this, ofInt_add, ofInt_neg, ← sub_eq_add_neg]
  rw [hsub] at hdiff
  exact sub_nonneg.mp hdiff

theorem ofInt_lt_ofInt' {a b : Int} (h : a < b) : ofInt K a < ofInt K b := by
  have hpos : (0 : K) < ofInt K (b - a) := by
    cases hba : (b - a) with
    | ofNat n =>
        have hn : 0 < n := by cases n with | zero => change b - a = 0 at hba; omega | succ _ => exact Nat.zero_lt_succ _
        exact ofNat_pos hn
    | negSucc n => omega
  have hsub : ofInt K (b - a) = ofInt K b - ofInt K a := by
    have : b - a = b + (-a) := by omega
    rw [this, ofInt_add, ofInt_neg, ← sub_eq_add_neg]
  rw [hsub] at hpos
  exact sub_pos.mp hpos

theorem ofInt_ne_zero' {a : Int} (h : a ≠ 0) : ofInt K a ≠ 0 := by
  by_cases hlt : a < 0
  · exact ne_of_lt (ofInt_lt_ofInt' hlt)
  · have hgt : 0 < a := by omega
    exact ne_of_gt (ofInt_lt_ofInt' hgt)

end FieldHelpers

/-! ## Computable Exact Rationals (`RatC`) -/

/-- Computable exact rational number `num / den` with `den > 0`. -/
structure RatC where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

namespace RatC

def mkNorm (n : Int) (d : Nat) (hd : 0 < d) : RatC :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    ⟨n / Int.ofNat g, d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩
  else
    ⟨n, d, hd⟩

def ofIntC (n : Int) : RatC := ⟨n, 1, Nat.zero_lt_one⟩
def ofNatC (n : Nat) : RatC := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩
def frac (n : Int) (d : Nat) (hd : 0 < d := by omega) : RatC := mkNorm n d hd

def zero : RatC := ofIntC 0
def one : RatC := ofIntC 1

def neg (a : RatC) : RatC := ⟨-a.num, a.den, a.hden⟩

def add (a b : RatC) : RatC :=
  mkNorm (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den) (Nat.mul_pos a.hden b.hden)

def sub (a b : RatC) : RatC :=
  mkNorm (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den) (Nat.mul_pos a.hden b.hden)

def mul (a b : RatC) : RatC :=
  mkNorm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.hden b.hden)

def inv (a : RatC) : RatC :=
  if h : a.num = 0 then zero
  else if a.num > 0 then
    mkNorm (Int.ofNat a.den) a.num.natAbs (Int.natAbs_pos.mpr h)
  else
    mkNorm (-(Int.ofNat a.den)) a.num.natAbs (Int.natAbs_pos.mpr h)

def div (a b : RatC) : RatC := mul a (inv b)

def powC (a : RatC) : Nat → RatC
  | 0 => one
  | n + 1 => mul (powC a n) a

def eqB (a b : RatC) : Bool := decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)
def leB (a b : RatC) : Bool := decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)
def ltB (a b : RatC) : Bool := decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

instance : Add RatC := ⟨RatC.add⟩
instance : Sub RatC := ⟨RatC.sub⟩
instance : Neg RatC := ⟨RatC.neg⟩
instance : Mul RatC := ⟨RatC.mul⟩
instance : Div RatC := ⟨RatC.div⟩
instance : OfNat RatC 0 := ⟨RatC.zero⟩
instance : OfNat RatC 1 := ⟨RatC.one⟩

/-- Canonical embedding of `RatC` into any `OrderedField K`. -/
def toField (K : Type) [OrderedField K] (q : RatC) : K :=
  ofInt K q.num / ofNat K q.den

section Homomorphism

variable {K : Type} [OrderedField K]

theorem toField_mkNorm (n : Int) (d : Nat) (hd : 0 < d) :
    (mkNorm n d hd).toField K = ofInt K n / ofNat K d := by
  unfold mkNorm toField
  dsimp only
  split
  · rename_i hg
    have hdvd_d : Nat.gcd n.natAbs d ∣ d := Nat.gcd_dvd_right _ _
    have hdvd_n_nat : Nat.gcd n.natAbs d ∣ n.natAbs := Nat.gcd_dvd_left _ _
    have hdvd_n : Int.ofNat (Nat.gcd n.natAbs d) ∣ n := Int.ofNat_dvd_left.mpr hdvd_n_nat
    have hmul_d : d / Nat.gcd n.natAbs d * Nat.gcd n.natAbs d = d := Nat.div_mul_cancel hdvd_d
    have hmul_n : (n / Int.ofNat (Nat.gcd n.natAbs d)) * Int.ofNat (Nat.gcd n.natAbs d) = n :=
      Int.ediv_mul_cancel hdvd_n
    have hd_pos : 0 < d / Nat.gcd n.natAbs d := Nat.div_pos (Nat.le_of_dvd hd hdvd_d) hg
    rw [div_eq_div_iff (ne_of_gt (ofNat_pos hd_pos)) (ne_of_gt (ofNat_pos hd))]
    have h1 : ofInt K (n / Int.ofNat (Nat.gcd n.natAbs d)) * ofNat K d =
        ofInt K ((n / Int.ofNat (Nat.gcd n.natAbs d)) * Int.ofNat (Nat.gcd n.natAbs d)) *
        ofNat K (d / Nat.gcd n.natAbs d) := by
      rw [ofInt_mul]
      change ofInt K (n / Int.ofNat (Nat.gcd n.natAbs d)) * ofNat K d =
             ofInt K (n / Int.ofNat (Nat.gcd n.natAbs d)) * ofNat K (Nat.gcd n.natAbs d) *
             ofNat K (d / Nat.gcd n.natAbs d)
      have hdm : ofNat K d = ofNat K (d / Nat.gcd n.natAbs d) * ofNat K (Nat.gcd n.natAbs d) := by
        rw [← ofNat_mul, hmul_d]
      conv => lhs; rhs; rw [hdm]
      ac_rfl
    rw [h1, hmul_n]
  · rfl

theorem toField_zero : (0 : RatC).toField K = 0 := by
  change ofInt K 0 / ofNat K 1 = 0
  rw [ofInt_zero, ofNat_one, div_one]

theorem toField_one : (1 : RatC).toField K = 1 := by
  change ofInt K 1 / ofNat K 1 = 1
  change ofNat K 1 / ofNat K 1 = 1
  rw [ofNat_one, div_one]

theorem toField_ofNatC (n : Nat) : (ofNatC n).toField K = ofNat K n := by
  change ofInt K (Int.ofNat n) / ofNat K 1 = ofNat K n
  change ofNat K n / ofNat K 1 = ofNat K n
  rw [ofNat_one, div_one]

theorem toField_ofIntC (n : Int) : (ofIntC n).toField K = ofInt K n := by
  change ofInt K n / ofNat K 1 = ofInt K n
  rw [ofNat_one, div_one]

theorem toField_neg (a : RatC) : (-a).toField K = -(a.toField K) := by
  change ofInt K (-a.num) / ofNat K a.den = -(ofInt K a.num / ofNat K a.den)
  rw [ofInt_neg, div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem toField_add (a b : RatC) : (a + b).toField K = a.toField K + b.toField K := by
  change (RatC.add a b).toField K = _
  unfold RatC.add
  rw [toField_mkNorm, ofInt_add, ofInt_mul, ofInt_mul, ofNat_mul]
  exact (div_add_div _ _ _ _ (ne_of_gt (ofNat_pos a.hden)) (ne_of_gt (ofNat_pos b.hden))).symm

theorem toField_sub (a b : RatC) : (a - b).toField K = a.toField K - b.toField K := by
  change (RatC.sub a b).toField K = _
  unfold RatC.sub
  have hsub : a.num * Int.ofNat b.den - b.num * Int.ofNat a.den =
      a.num * Int.ofNat b.den + -(b.num * Int.ofNat a.den) := by omega
  rw [toField_mkNorm, hsub, ofInt_add, ofInt_neg, ← sub_eq_add_neg,
      ofInt_mul, ofInt_mul, ofNat_mul]
  exact (div_sub_div _ _ _ _ (ne_of_gt (ofNat_pos a.hden)) (ne_of_gt (ofNat_pos b.hden))).symm

theorem toField_mul (a b : RatC) : (a * b).toField K = a.toField K * b.toField K := by
  change (RatC.mul a b).toField K = _
  unfold RatC.mul
  rw [toField_mkNorm, ofInt_mul, ofNat_mul]
  exact (div_mul_div _ _ _ _ (ne_of_gt (ofNat_pos a.hden)) (ne_of_gt (ofNat_pos b.hden))).symm

theorem toField_inv {a : RatC} (ha : a.num ≠ 0) : (inv a).toField K = 1 / a.toField K := by
  unfold inv
  rw [dif_neg ha]
  split
  · rename_i hpos
    rw [toField_mkNorm]
    have hna : Int.ofNat a.num.natAbs = a.num := Int.natAbs_of_nonneg (by omega)
    have ha_ne : ofInt K a.num ≠ 0 := ofInt_ne_zero' ha
    have hd_ne : ofNat K a.den ≠ 0 := ne_of_gt (ofNat_pos a.hden)
    have hna_eq : ofNat K a.num.natAbs = ofInt K a.num := by
      change ofInt K (Int.ofNat a.num.natAbs) = ofInt K a.num
      rw [hna]
    rw [hna_eq]
    unfold toField
    have h1 : ofInt K a.num / ofNat K a.den ≠ 0 := by
      intro h0
      have := congrArg (fun x => x * ofNat K a.den) h0
      rw [div_mul_cancel hd_ne, zero_mul] at this
      exact ha_ne this
    symm; rw [div_eq_iff h1]
    change (1 : K) = (ofNat K a.den / ofInt K a.num) * (ofInt K a.num / ofNat K a.den)
    symm
    rw [div_mul_div _ _ _ _ ha_ne hd_ne, mul_comm (ofNat K a.den), div_self (mul_ne_zero ha_ne hd_ne)]
  · rename_i hnpos
    rw [toField_mkNorm, ofInt_neg]
    have hna : Int.ofNat a.num.natAbs = -a.num := by
      have hneg : 0 ≤ -a.num := by omega
      have := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at this
      exact this
    have ha_ne : ofInt K a.num ≠ 0 := ofInt_ne_zero' ha
    have hd_ne : ofNat K a.den ≠ 0 := ne_of_gt (ofNat_pos a.hden)
    have hna_eq : ofNat K a.num.natAbs = -(ofInt K a.num) := by
      change ofInt K (Int.ofNat a.num.natAbs) = -(ofInt K a.num)
      rw [hna, ofInt_neg]
    rw [hna_eq]
    unfold toField
    have h1 : ofInt K a.num / ofNat K a.den ≠ 0 := by
      intro h0
      have := congrArg (fun x => x * ofNat K a.den) h0
      rw [div_mul_cancel hd_ne, zero_mul] at this
      exact ha_ne this
    symm; rw [div_eq_iff h1]
    have hneg_ne : -(ofInt K a.num) ≠ 0 := by
      intro h0; exact ha_ne (by rw [← neg_neg (ofInt K a.num), h0, neg_zero])
    change (1 : K) = (-(ofNat K a.den) / -(ofInt K a.num)) * (ofInt K a.num / ofNat K a.den)
    symm
    rw [div_mul_div _ _ _ _ hneg_ne hd_ne, neg_mul, mul_comm (ofNat K a.den), neg_mul,
        div_self (by intro h0; exact (mul_ne_zero ha_ne hd_ne) (by rw [← neg_neg (ofInt K a.num * ofNat K a.den), h0, neg_zero]))]

theorem toField_div {a b : RatC} (hb : b.num ≠ 0) : (a / b).toField K = a.toField K / b.toField K := by
  change (a * RatC.inv b).toField K = _
  rw [toField_mul, toField_inv hb, div_eq_mul_inv, div_eq_mul_inv, one_mul']

theorem toField_powC (a : RatC) (n : Nat) : (powC a n).toField K = powF (a.toField K) n := by
  induction n with
  | zero => exact toField_one
  | succ k ih =>
      change (powC a k * a).toField K = _
      rw [toField_mul, ih, powF_succ]

theorem toField_eq_of_eqB {a b : RatC} (h : eqB a b = true) : a.toField K = b.toField K := by
  unfold eqB at h
  have heq : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den := of_decide_eq_true h
  unfold toField
  rw [div_eq_div_iff (ne_of_gt (ofNat_pos a.hden)) (ne_of_gt (ofNat_pos b.hden))]
  have h1 := congrArg (ofInt K) heq
  rw [ofInt_mul, ofInt_mul] at h1
  exact h1

theorem toField_le_of_leB {a b : RatC} (h : leB a b = true) : a.toField K ≤ b.toField K := by
  unfold leB at h
  have hle : a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den := of_decide_eq_true h
  unfold toField
  rw [div_le_iff (ofNat_pos a.hden), div_mul_eq_mul_div, le_div_iff (ofNat_pos b.hden)]
  have h1 := ofInt_le_ofInt' (K := K) hle
  rw [ofInt_mul, ofInt_mul] at h1
  exact h1

theorem toField_lt_of_ltB {a b : RatC} (h : ltB a b = true) : a.toField K < b.toField K := by
  unfold ltB at h
  have hlt : a.num * Int.ofNat b.den < b.num * Int.ofNat a.den := of_decide_eq_true h
  unfold toField
  rw [div_lt_iff (ofNat_pos a.hden), div_mul_eq_mul_div, lt_div_iff (ofNat_pos b.hden)]
  have h1 := ofInt_lt_ofInt' (K := K) hlt
  rw [ofInt_mul, ofInt_mul] at h1
  exact h1

end Homomorphism

end RatC

/-! ## `OrderedFieldWithLog` & Degree-3 `atanh` Interval Bounds -/

/-- Degree-3 lower bound for `log z = 2 atanh((z-1)/(z+1))` on `[1, 2]`:
    `2 * (t + t^3/3 + t^5/5)` where `t = (z - 1) / (z + 1)`. -/
def logLo3 {K : Type} [OrderedField K] (z : K) : K :=
  let t := (z - 1) / (z + 1)
  ofNat K 2 * (t + powF t 3 / ofNat K 3 + powF t 5 / ofNat K 5)

/-- Degree-3 upper bound for `log z` on `[1, 2]`:
    `logLo3 z + 2 * t^7 / (7 * (1 - t^2))`. -/
def logHi3 {K : Type} [OrderedField K] (z : K) : K :=
  let t := (z - 1) / (z + 1)
  logLo3 z + ofNat K 2 * powF t 7 / (ofNat K 7 * (1 - t * t))

/-- Ordered field equipped with natural logarithm `log` satisfying its standard
    functional equation, convexity bound `log x ≤ x - 1`, and the degree-3
    `2 atanh` series enclosure on `[1, 2]`. -/
class OrderedFieldWithLog (K : Type) extends OrderedField K where
  log : K → K
  log_one : log 1 = 0
  log_mul : ∀ {x y : K}, (0 : K) < x → (0 : K) < y → log (x * y) = log x + log y
  log_le_sub_one : ∀ {x : K}, (0 : K) < x → log x ≤ x - 1
  log_atanh_bounds_3 : ∀ {z : K}, (1 : K) ≤ z → z ≤ ofNat K 2 →
      logLo3 z ≤ log z ∧ log z ≤ logHi3 z

namespace OrderedFieldWithLog

variable {K : Type} [OrderedFieldWithLog K]

theorem log_inv {x : K} (hx : (0 : K) < x) : log (1 / x) = -log x := by
  have h1 : log (x * (1 / x)) = log x + log (1 / x) :=
    log_mul hx (div_pos zero_lt_one hx)
  rw [mul_comm, div_mul_cancel (ne_of_gt hx), log_one] at h1
  have h2 := congrArg (fun u => -log x + u) h1
  rw [add_zero, ← add_assoc, neg_add_cancel, zero_add'] at h2
  exact h2.symm

theorem log_div {x y : K} (hx : (0 : K) < x) (hy : (0 : K) < y) :
    log (x / y) = log x - log y := by
  have h : x / y = x * (1 / y) := by rw [div_eq_mul_inv, div_eq_mul_inv, one_mul']
  rw [h, log_mul hx (div_pos zero_lt_one hy), log_inv hy, sub_eq_add_neg]

theorem log_mono {x y : K} (hx : (0 : K) < x) (hxy : x ≤ y) : log x ≤ log y := by
  have hy : (0 : K) < y := lt_of_lt_of_le hx hxy
  have hdiv : x / y ≤ 1 := by
    rw [div_le_iff hy, one_mul']; exact hxy
  have hle := log_le_sub_one (div_pos hx hy)
  rw [log_div hx hy] at hle
  have h0 : log x - log y ≤ 0 := by
    have hsub : x / y - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) hdiv
      rw [← sub_eq_add_neg, add_neg_cancel'] at this
      exact this
    exact le_trans hle hsub
  have h1 := add_le_add_right (log y) h0
  rw [sub_add_cancel, zero_add'] at h1
  exact h1

theorem log_nonneg {x : K} (hx : (1 : K) ≤ x) : (0 : K) ≤ log x := by
  rw [← log_one]
  exact log_mono zero_lt_one hx

theorem log_pow {x : K} (hx : (0 : K) < x) (n : Nat) : log (powF x n) = ofNat K n * log x := by
  induction n with
  | zero =>
      simp only [powF, ofNat]
      rw [log_one, zero_mul]
  | succ k ih =>
      rw [powF_succ, log_mul (powF_pos hx k) hx, ih]
      simp only [ofNat]
      rw [right_distrib, one_mul']

/-- Exact `RatC` rational computation of `logLo3` and `logHi3`. -/
def qLogLo3 (z : RatC) : RatC :=
  let t := (z - 1) / (z + 1)
  RatC.ofNatC 2 * (t + RatC.powC t 3 / RatC.ofNatC 3 + RatC.powC t 5 / RatC.ofNatC 5)

def qLogHi3 (z : RatC) : RatC :=
  let t := (z - 1) / (z + 1)
  qLogLo3 z + RatC.ofNatC 2 * RatC.powC t 7 / (RatC.ofNatC 7 * (1 - t * t))

theorem toField_qLogLo3 {z : RatC} (hlo : RatC.leB 1 z = true) :
    (qLogLo3 z).toField K = logLo3 (z.toField K) := by
  have hz1 : (1 : K) ≤ z.toField K := by
    have := RatC.toField_le_of_leB (K := K) hlo; rwa [RatC.toField_one] at this
  have hzp1_ne : (z + 1).num ≠ 0 := by
    intro h0
    have hz1' : (z + 1).toField K = 0 := by
      unfold RatC.toField; rw [h0, ofInt_zero, zero_div]
    rw [RatC.toField_add, RatC.toField_one] at hz1'
    have hpos : (0 : K) < z.toField K + 1 := add_pos (lt_of_lt_of_le zero_lt_one hz1) zero_lt_one
    exact ne_of_gt hpos hz1'
  unfold qLogLo3 logLo3
  rw [RatC.toField_mul, RatC.toField_ofNatC, RatC.toField_add, RatC.toField_add,
      RatC.toField_div (by decide : (RatC.ofNatC 3).num ≠ 0),
      RatC.toField_div (by decide : (RatC.ofNatC 5).num ≠ 0),
      RatC.toField_powC, RatC.toField_powC, RatC.toField_ofNatC, RatC.toField_ofNatC,
      RatC.toField_div hzp1_ne, RatC.toField_sub, RatC.toField_add, RatC.toField_one]

theorem toField_qLogHi3 {z : RatC} (hlo : RatC.leB 1 z = true) (_hhi : RatC.leB z (RatC.ofNatC 2) = true) :
    (qLogHi3 z).toField K = logHi3 (z.toField K) := by
  have hz1 : (1 : K) ≤ z.toField K := by
    have := RatC.toField_le_of_leB (K := K) hlo; rwa [RatC.toField_one] at this
  have hzp1_pos : (0 : K) < z.toField K + 1 := add_pos (lt_of_lt_of_le zero_lt_one hz1) zero_lt_one
  have hzp1_ne : (z + 1).num ≠ 0 := by
    intro h0
    have hval : (z + 1).toField K = 0 := by unfold RatC.toField; rw [h0, ofInt_zero, zero_div]
    rw [RatC.toField_add, RatC.toField_one] at hval
    exact ne_of_gt hzp1_pos hval
  let tQ := (z - 1) / (z + 1)
  have ht_eq : tQ.toField K = (z.toField K - 1) / (z.toField K + 1) := by
    unfold tQ; rw [RatC.toField_div hzp1_ne, RatC.toField_sub, RatC.toField_add, RatC.toField_one]
  have ht_lt1 : tQ.toField K < 1 := by
    rw [ht_eq, div_lt_iff hzp1_pos, one_mul', sub_eq_add_neg]
    have hlt : (-1 : K) < 1 := lt_trans (neg_lt_zero' zero_lt_one) zero_lt_one
    exact add_lt_add_left (z.toField K) hlt
  have ht_nn : (0 : K) ≤ tQ.toField K := by
    rw [ht_eq]; exact div_nonneg (sub_nonneg.mpr hz1) hzp1_pos
  have hden_pos : (0 : K) < ofNat K 7 * (1 - tQ.toField K * tQ.toField K) := by
    apply mul_pos (ofNat_pos (by omega))
    rw [sub_pos]
    calc tQ.toField K * tQ.toField K ≤ tQ.toField K * 1 := mul_le_mul_of_nonneg_left (le_of_lt ht_lt1) ht_nn
      _ = tQ.toField K := mul_one _
      _ < 1 := ht_lt1
  have hden_ne : (RatC.ofNatC 7 * (1 - tQ * tQ)).num ≠ 0 := by
    intro h0
    have hval : (RatC.ofNatC 7 * (1 - tQ * tQ)).toField K = 0 := by
      unfold RatC.toField; rw [h0, ofInt_zero, zero_div]
    rw [RatC.toField_mul, RatC.toField_ofNatC, RatC.toField_sub, RatC.toField_one, RatC.toField_mul] at hval
    exact ne_of_gt hden_pos hval
  unfold qLogHi3 logHi3
  change (qLogLo3 z + RatC.ofNatC 2 * RatC.powC tQ 7 / (RatC.ofNatC 7 * (1 - tQ * tQ))).toField K = _
  rw [RatC.toField_add, toField_qLogLo3 hlo, RatC.toField_div hden_ne, RatC.toField_mul, RatC.toField_ofNatC,
      RatC.toField_powC, RatC.toField_mul, RatC.toField_ofNatC, RatC.toField_sub, RatC.toField_one, RatC.toField_mul, ht_eq]

/-- Rational power of 2: `2^n`. -/
def qPow2Nat (n : Nat) : RatC := RatC.powC (RatC.ofNatC 2) n

/-- Range-reduced rational lower/upper bounds for `log q` given an explicit shift `p : Int`
    such that `q_red = q * 2^(-p) ∈ [1, 2]`. -/
def qLogBoundsShift (q : RatC) (p : Int) : RatC × RatC :=
  let lo2 := qLogLo3 (RatC.ofNatC 2)
  let hi2 := qLogHi3 (RatC.ofNatC 2)
  if p ≥ 0 then
    let n := p.toNat
    let z := q / qPow2Nat n
    (qLogLo3 z + RatC.ofNatC n * lo2, qLogHi3 z + RatC.ofNatC n * hi2)
  else
    let n := (-p).toNat
    let z := q * qPow2Nat n
    (qLogLo3 z - RatC.ofNatC n * hi2, qLogHi3 z - RatC.ofNatC n * lo2)

theorem log_bounds_shift {q : RatC} {p : Int}
    (hq_pos : RatC.ltB 0 q = true)
    (hred_lo : if p ≥ 0 then RatC.leB 1 (q / qPow2Nat p.toNat) = true
               else RatC.leB 1 (q * qPow2Nat (-p).toNat) = true)
    (hred_hi : if p ≥ 0 then RatC.leB (q / qPow2Nat p.toNat) (RatC.ofNatC 2) = true
               else RatC.leB (q * qPow2Nat (-p).toNat) (RatC.ofNatC 2) = true) :
    (qLogBoundsShift q p).1.toField K ≤ log (q.toField K) ∧
    log (q.toField K) ≤ (qLogBoundsShift q p).2.toField K := by
  have hq : (0 : K) < q.toField K := by
    have := RatC.toField_lt_of_ltB (K := K) hq_pos; rwa [RatC.toField_zero] at this
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h1le2 : (1 : K) ≤ ofNat K 2 := by
    have := ofNat_le_ofNat (K := K) (m := 1) (n := 2) (by omega)
    rwa [ofNat_one] at this
  have h2_bnds := log_atanh_bounds_3 (K := K) h1le2 (le_refl _)
  have hlo2 : (qLogLo3 (RatC.ofNatC 2)).toField K ≤ log (ofNat K 2) := by
    rw [toField_qLogLo3 (by decide), RatC.toField_ofNatC]; exact h2_bnds.1
  have hhi2 : log (ofNat K 2) ≤ (qLogHi3 (RatC.ofNatC 2)).toField K := by
    rw [toField_qLogHi3 (by decide) (by decide), RatC.toField_ofNatC]; exact h2_bnds.2
  unfold qLogBoundsShift
  by_cases hp : p ≥ 0
  · rw [if_pos hp] at hred_lo hred_hi ⊢
    let n := p.toNat
    have hpow2_pos : (0 : K) < (qPow2Nat n).toField K := by
      unfold qPow2Nat; rw [RatC.toField_powC, RatC.toField_ofNatC]; exact powF_pos h2_pos n
    have hpow2_ne : (qPow2Nat n).num ≠ 0 := by
      intro h0
      have hval : (qPow2Nat n).toField K = 0 := by unfold RatC.toField; rw [h0, ofInt_zero, zero_div]
      exact ne_of_gt hpow2_pos hval
    let z := q / qPow2Nat n
    have hz_lo : (1 : K) ≤ z.toField K := by
      have := RatC.toField_le_of_leB (K := K) hred_lo; rwa [RatC.toField_one] at this
    have hz_hi : z.toField K ≤ ofNat K 2 := by
      have := RatC.toField_le_of_leB (K := K) hred_hi; rwa [RatC.toField_ofNatC] at this
    have hz_bnds := log_atanh_bounds_3 hz_lo hz_hi
    have hq_eq : q.toField K = z.toField K * powF (ofNat K 2) n := by
      dsimp only [z]
      rw [RatC.toField_div hpow2_ne]
      unfold qPow2Nat
      rw [RatC.toField_powC, RatC.toField_ofNatC, div_mul_cancel (ne_of_gt (powF_pos h2_pos n))]
    have hlogq : log (q.toField K) = log (z.toField K) + ofNat K n * log (ofNat K 2) := by
      rw [hq_eq, log_mul (lt_of_lt_of_le zero_lt_one hz_lo) (powF_pos h2_pos n), log_pow h2_pos n]
    constructor
    · rw [RatC.toField_add, RatC.toField_mul, RatC.toField_ofNatC, toField_qLogLo3 hred_lo, hlogq]
      exact add_le_add hz_bnds.1 (mul_le_mul_of_nonneg_left hlo2 (ofNat_nonneg n))
    · rw [RatC.toField_add, RatC.toField_mul, RatC.toField_ofNatC, toField_qLogHi3 hred_lo hred_hi, hlogq]
      exact add_le_add hz_bnds.2 (mul_le_mul_of_nonneg_left hhi2 (ofNat_nonneg n))
  · rw [if_neg hp] at hred_lo hred_hi ⊢
    let n := (-p).toNat
    let z := q * qPow2Nat n
    have hz_lo : (1 : K) ≤ z.toField K := by
      have := RatC.toField_le_of_leB (K := K) hred_lo; rwa [RatC.toField_one] at this
    have hz_hi : z.toField K ≤ ofNat K 2 := by
      have := RatC.toField_le_of_leB (K := K) hred_hi; rwa [RatC.toField_ofNatC] at this
    have hz_bnds := log_atanh_bounds_3 hz_lo hz_hi
    have hz_eq : z.toField K = q.toField K * powF (ofNat K 2) n := by
      unfold z qPow2Nat; rw [RatC.toField_mul, RatC.toField_powC, RatC.toField_ofNatC]
    have hlogz : log (z.toField K) = log (q.toField K) + ofNat K n * log (ofNat K 2) := by
      rw [hz_eq, log_mul hq (powF_pos h2_pos n), log_pow h2_pos n]
    have hlogq : log (q.toField K) = log (z.toField K) - ofNat K n * log (ofNat K 2) := by
      rw [hlogz, add_sub_cancel]
    constructor
    · rw [RatC.toField_sub, RatC.toField_mul, RatC.toField_ofNatC, toField_qLogLo3 hred_lo, hlogq,
          sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add hz_bnds.1 (neg_le_neg (mul_le_mul_of_nonneg_left hhi2 (ofNat_nonneg n)))
    · rw [RatC.toField_sub, RatC.toField_mul, RatC.toField_ofNatC, toField_qLogHi3 hred_lo hred_hi, hlogq,
          sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add hz_bnds.2 (neg_le_neg (mul_le_mul_of_nonneg_left hlo2 (ofNat_nonneg n)))

/-! ## Commuting Dual Support Lower Bound (Gibbs / Log-Sum Inequality) -/

/-- **Commuting Support Witness Lower Bound (Section 4)**:
    For any finite distribution with multiplicities `m_i ≥ 0`, weights `ρ_i > 0` (`∑ m_i ρ_i = 1`),
    reference entries `x_i > 0`, and positive witness entries `g_i > 0` satisfying `∑ m_i g_i x_i ≤ 1`,
    we have `∑ m_i ρ_i log(g_i) ≤ ∑ m_i ρ_i log(ρ_i / x_i)`. -/
theorem commuting_dual_lower_bound {k : Nat}
    (mult rho x g : Fin k → K)
    (hmult : ∀ i, (0 : K) ≤ mult i)
    (hrho : ∀ i, (0 : K) < rho i)
    (hx : ∀ i, (0 : K) < x i)
    (hg : ∀ i, (0 : K) < g i)
    (hnorm : fsum k (fun i => mult i * rho i) = 1)
    (hsup : fsum k (fun i => mult i * (g i * x i)) ≤ 1) :
    fsum k (fun i => mult i * rho i * log (g i)) ≤
    fsum k (fun i => mult i * rho i * log (rho i / x i)) := by
  have hterm : ∀ i : Fin k,
      mult i * rho i * log (g i) - mult i * rho i * log (rho i / x i) ≤
      mult i * (g i * x i) - mult i * rho i := by
    intro i
    have hlog_eq : log (g i) - log (rho i / x i) = log ((g i * x i) / rho i) := by
      rw [log_div (hrho i) (hx i), log_div (mul_pos (hg i) (hx i)) (hrho i), log_mul (hg i) (hx i)]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    have hle := log_le_sub_one (div_pos (mul_pos (hg i) (hx i)) (hrho i))
    rw [← hlog_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hmult i) (le_of_lt (hrho i)))
    rw [mul_sub, mul_sub, mul_one] at hmul
    have hrhs : mult i * rho i * (g i * x i / rho i) = mult i * (g i * x i) := by
      calc mult i * rho i * (g i * x i / rho i)
          = mult i * ((g i * x i / rho i) * rho i) := by ac_rfl
        _ = mult i * (g i * x i) := by rw [div_mul_cancel (ne_of_gt (hrho i))]
    rw [hrhs] at hmul
    exact hmul
  have hsum := fsum_le_fsum hterm
  rw [fsum_sub, fsum_sub, hnorm] at hsum
  have hdiff_le : fsum k (fun i => mult i * rho i * log (g i)) -
      fsum k (fun i => mult i * rho i * log (rho i / x i)) ≤ 0 := by
    have h1 : fsum k (fun i => mult i * (g i * x i)) - 1 ≤ 0 := by
      have := add_le_add_right (-1 : K) hsup
      rw [← sub_eq_add_neg, add_neg_cancel'] at this
      exact this
    exact le_trans hsum h1
  have hfin := add_le_add_right (fsum k (fun i => mult i * rho i * log (rho i / x i))) hdiff_le
  rw [sub_add_cancel, zero_add'] at hfin
  exact hfin

end OrderedFieldWithLog

end PPTBell
