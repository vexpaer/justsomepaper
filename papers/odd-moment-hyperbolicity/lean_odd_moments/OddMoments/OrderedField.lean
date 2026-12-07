/-!
# Self-Contained Ordered Field, Polynomial IVT & Root-Interlacing Engine

Zero-Mathlib foundation for Round 29 (Odd-Order Kinetic Moment Closures):
1. `OrdField F`: abstract ordered field with AC instances for `ac_rfl`.
2. `IVTOrdField F`: ordered field satisfying the polynomial Intermediate Value Theorem
   (e.g. `ℝ` and every real-closed field).
3. Univariate polynomials (`List F`) with exact evaluation, algebra, asymptotic sign bounds,
   and the general `2n`-root interlacing theorem (`roots_from_alternating_signs`).
4. Purely algebraic real-rootedness obstructions:
   - Odd-degree even-polynomial Vieta obstruction (`odd_deg_pos_const_no_nonneg_factorization`).
   - Universal nonnegative-root elementary symmetric inequality:
     `3 * e₁(x) * e₃(x) ≤ 2 * e₂(x)²` for all `n : Nat` and `x : Fin n → F` with `x i ≥ 0`.
-/

namespace OddMoments

class OrdField (F : Type) extends Add F, Sub F, Mul F, Div F, Neg F, Zero F, One F, LT F, LE F where
  inv : F → F
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : F, a / b = a * inv b
  mul_inv_cancel : ∀ {a : F}, a ≠ 0 → a * inv a = 1
  zero_lt_one : (0 : F) < 1
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_total : ∀ a b : F, a < b ∨ a = b ∨ b < a
  le_iff_lt_or_eq : ∀ a b : F, a ≤ b ↔ a < b ∨ a = b
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos : ∀ {a b : F}, 0 < a → 0 < b → 0 < a * b

attribute [grind =] OrdField.add_assoc OrdField.add_comm OrdField.zero_add OrdField.add_neg_cancel
  OrdField.sub_eq_add_neg OrdField.mul_assoc OrdField.mul_comm OrdField.one_mul
  OrdField.left_distrib OrdField.div_eq_mul_inv OrdField.le_iff_lt_or_eq

section OrdFieldLemmas

variable {F : Type} [OrdField F]

instance : Std.Associative (α := F) (· + ·) := ⟨OrdField.add_assoc⟩
instance : Std.Commutative (α := F) (· + ·) := ⟨OrdField.add_comm⟩
instance : Std.Associative (α := F) (· * ·) := ⟨OrdField.mul_assoc⟩
instance : Std.Commutative (α := F) (· * ·) := ⟨OrdField.mul_comm⟩

def natCast : Nat → F
  | 0 => 0
  | n + 1 => natCast n + 1

instance : OfNat F (n + 2) where
  ofNat := natCast (n + 2)

theorem natCast_zero : (natCast 0 : F) = 0 := rfl
theorem natCast_one : (natCast 1 : F) = 1 := by change (0 : F) + 1 = 1; exact OrdField.zero_add 1

theorem add_zero' (a : F) : a + 0 = a := by rw [OrdField.add_comm, OrdField.zero_add]
theorem mul_one' (a : F) : a * 1 = a := by rw [OrdField.mul_comm, OrdField.one_mul]

theorem right_distrib' (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [OrdField.mul_comm, OrdField.left_distrib, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem mul_zero' (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← OrdField.left_distrib, OrdField.zero_add]
  have h2 := congrArg (· + -(a * 0)) h
  rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero'] at h2
  exact h2

theorem zero_mul' (a : F) : 0 * a = 0 := by rw [OrdField.mul_comm, mul_zero']

theorem neg_mul' (a b : F) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib', OrdField.add_neg_cancel, zero_mul']
  have h2 := congrArg (-(a * b) + ·) h
  rw [← OrdField.add_assoc, OrdField.add_comm (-(a * b)) (a * b),
      OrdField.add_neg_cancel, OrdField.zero_add, add_zero'] at h2
  exact h2

theorem mul_neg' (a b : F) : a * (-b) = -(a * b) := by
  rw [OrdField.mul_comm, neg_mul', OrdField.mul_comm]

theorem neg_neg' (a : F) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by
    rw [OrdField.add_neg_cancel, OrdField.add_comm, OrdField.add_neg_cancel]
  have h2 := congrArg (a + ·) h
  rw [← OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.zero_add,
      ← OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.zero_add] at h2
  exact h2

theorem neg_add' (a b : F) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
      _ = 0 + 0 := by rw [OrdField.add_neg_cancel, OrdField.add_neg_cancel]
      _ = 0 := OrdField.zero_add 0
  have h2 := congrArg (-(a + b) + ·) h
  rw [← OrdField.add_assoc, OrdField.add_comm (-(a + b)) (a + b),
      OrdField.add_neg_cancel, OrdField.zero_add, add_zero'] at h2
  exact h2.symm

theorem neg_zero' : -(0 : F) = 0 := by
  have h := OrdField.add_neg_cancel (0 : F)
  rw [OrdField.zero_add] at h
  exact h

theorem sub_self' (a : F) : a - a = 0 := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_neg_cancel]

theorem neg_mul_neg' (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem add_lt_add_right' {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_lt_add_left h c

theorem lt_asymm' {a b : F} (h : a < b) : ¬ (b < a) :=
  fun h2 => OrdField.lt_irrefl a (OrdField.lt_trans h h2)

theorem ne_of_lt' {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)

theorem ne_of_gt' {a b : F} (h : b < a) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)

theorem le_refl' (a : F) : a ≤ a := (OrdField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : F} (h : a < b) : a ≤ b := (OrdField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem le_trans' {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrdField.lt_trans h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_le_of_lt' {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le' {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h1

theorem not_lt_of_le' {a b : F} (h : a ≤ b) : ¬ (b < a) := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact lt_asymm' h
  · exact OrdField.lt_irrefl a

theorem neg_pos_of_neg' {a : F} (h : a < 0) : 0 < -a := by
  have h1 := add_lt_add_right' h (-a)
  rw [OrdField.add_neg_cancel, OrdField.zero_add] at h1
  exact h1

theorem neg_neg_of_pos' {a : F} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_right' h (-a)
  rw [OrdField.add_neg_cancel, OrdField.zero_add] at h1
  exact h1

theorem neg_lt_neg' {a b : F} (h : a < b) : -b < -a := by
  have h1 := OrdField.add_lt_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    calc (-a + -b) + a = (a + -a) + -b := by ac_rfl
      _ = 0 + -b := by rw [OrdField.add_neg_cancel]
      _ = -b := OrdField.zero_add _
  have hr : (-a + -b) + b = -a := by
    calc (-a + -b) + b = -a + (b + -b) := by ac_rfl
      _ = -a + 0 := by rw [OrdField.add_neg_cancel]
      _ = -a := add_zero' _
  rw [hl, hr] at h1
  exact h1

theorem sub_pos_of_lt' {a b : F} (h : a < b) : 0 < b - a := by
  rw [OrdField.sub_eq_add_neg]
  have h1 := add_lt_add_right' h (-a)
  rw [OrdField.add_neg_cancel] at h1
  exact h1

theorem lt_of_sub_pos' {a b : F} (h : 0 < b - a) : a < b := by
  rw [OrdField.sub_eq_add_neg] at h
  have h1 := add_lt_add_right' h a
  rw [OrdField.zero_add, OrdField.add_assoc, OrdField.add_comm (-a) a,
      OrdField.add_neg_cancel, add_zero'] at h1
  exact h1

theorem sub_nonneg_of_le' {a b : F} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt' (sub_pos_of_lt' h)
  · rw [sub_self']; exact le_refl' 0

theorem le_of_sub_nonneg' {a b : F} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrdField.le_iff_lt_or_eq 0 (b - a)).mp h with h | h
  · exact le_of_lt' (lt_of_sub_pos' h)
  · have h2 := congrArg (· + a) h
    rw [OrdField.zero_add, OrdField.sub_eq_add_neg, OrdField.add_assoc,
        OrdField.add_comm (-a) a, OrdField.add_neg_cancel, add_zero'] at h2
    rw [h2]; exact le_refl' b

theorem add_pos' {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := OrdField.add_lt_add_left hb a
  rw [add_zero'] at h
  exact OrdField.lt_trans ha h

theorem add_nonneg' {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rcases (OrdField.le_iff_lt_or_eq 0 a).mp ha with ha | ha
  · rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb | hb
    · exact le_of_lt' (add_pos' ha hb)
    · rw [← hb, add_zero']; exact le_of_lt' ha
  · rw [← ha, OrdField.zero_add]; exact hb

theorem add_pos_of_pos_of_nonneg' {a b : F} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb | hb
  · exact add_pos' ha hb
  · rw [← hb, add_zero']; exact ha

theorem add_pos_of_nonneg_of_pos' {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [OrdField.add_comm]; exact add_pos_of_pos_of_nonneg' hb ha

theorem add_le_add' {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have ha : a + c ≤ b + c := by
    rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h | rfl
    · exact le_of_lt' (add_lt_add_right' h c)
    · exact le_refl' _
  have hb : b + c ≤ b + d := by
    rcases (OrdField.le_iff_lt_or_eq c d).mp h2 with h | rfl
    · exact le_of_lt' (OrdField.add_lt_add_left h b)
    · exact le_refl' _
  exact le_trans' ha hb

theorem mul_nonneg' {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrdField.le_iff_lt_or_eq 0 a).mp ha with ha | ha
  · rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb | hb
    · exact le_of_lt' (OrdField.mul_pos ha hb)
    · rw [← hb, mul_zero']; exact le_refl' 0
  · rw [← ha, zero_mul']; exact le_refl' 0

theorem mul_neg_of_pos_of_neg' {a b : F} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have h := OrdField.mul_pos ha (neg_pos_of_neg' hb)
  rw [mul_neg'] at h
  have h2 := neg_neg_of_pos' h
  rw [neg_neg'] at h2
  exact h2

theorem mul_neg_of_neg_of_pos' {a b : F} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  rw [OrdField.mul_comm]; exact mul_neg_of_pos_of_neg' hb ha

theorem mul_pos_of_neg_of_neg' {a b : F} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have h := OrdField.mul_pos (neg_pos_of_neg' ha) (neg_pos_of_neg' hb)
  rw [neg_mul_neg'] at h
  exact h

theorem sq_nonneg' (a : F) : 0 ≤ a * a := by
  rcases OrdField.lt_total a 0 with h | rfl | h
  · exact le_of_lt' (mul_pos_of_neg_of_neg' h h)
  · rw [mul_zero']; exact le_refl' 0
  · exact le_of_lt' (OrdField.mul_pos h h)

theorem sq_pos_of_ne_zero' {a : F} (ha : a ≠ 0) : 0 < a * a := by
  rcases OrdField.lt_total a 0 with h | rfl | h
  · exact mul_pos_of_neg_of_neg' h h
  · exact absurd rfl ha
  · exact OrdField.mul_pos h h

theorem mul_lt_mul_of_pos_left' {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 := OrdField.mul_pos hc (sub_pos_of_lt' h)
  rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', ← OrdField.sub_eq_add_neg] at h1
  exact lt_of_sub_pos' h1

theorem mul_lt_mul_of_pos_right' {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_left' h hc

theorem inv_pos' {a : F} (ha : 0 < a) : 0 < OrdField.inv a := by
  rcases OrdField.lt_total (OrdField.inv a) 0 with h | h | h
  · exfalso
    have hmul := mul_neg_of_pos_of_neg' ha h
    rw [OrdField.mul_inv_cancel (ne_of_gt' ha)] at hmul
    exact lt_asymm' OrdField.zero_lt_one hmul
  · exfalso
    have hmul := OrdField.mul_inv_cancel (ne_of_gt' ha)
    rw [h, mul_zero'] at hmul
    exact ne_of_lt' OrdField.zero_lt_one hmul
  · exact h

theorem div_pos' {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [OrdField.div_eq_mul_inv]; exact OrdField.mul_pos ha (inv_pos' hb)

theorem mul_div_cancel' {a b : F} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_comm a (OrdField.inv b), ← OrdField.mul_assoc,
      OrdField.mul_inv_cancel hb, OrdField.one_mul]

theorem div_mul_cancel' {a b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [OrdField.mul_comm, mul_div_cancel' hb]

theorem mul_eq_zero' {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h2 := congrArg (OrdField.inv a * ·) h
    rw [mul_zero', ← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv a) a,
        OrdField.mul_inv_cancel ha, OrdField.one_mul] at h2
    exact h2

theorem natCast_add (m n : Nat) : (natCast (m + n) : F) = natCast m + natCast n := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero']
  | succ n ih =>
    change natCast (m + n) + 1 = natCast m + (natCast n + 1)
    rw [ih, OrdField.add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : F) = natCast m * natCast n := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero, mul_zero']
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    change natCast m * natCast n + natCast m = natCast m * (natCast n + 1)
    rw [OrdField.left_distrib, mul_one']

theorem pos_of_natCast_succ (n : Nat) : (0 : F) < natCast (n + 1) := by
  induction n with
  | zero => rw [natCast_one]; exact OrdField.zero_lt_one
  | succ n ih => exact add_pos' ih OrdField.zero_lt_one

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : F) < natCast n := by
  cases n with
  | zero => omega
  | succ k => exact pos_of_natCast_succ k

theorem natCast_ne_zero {n : Nat} (hn : n ≠ 0) : (natCast n : F) ≠ 0 :=
  ne_of_gt' (natCast_pos (Nat.pos_of_ne_zero hn))

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos (n : Nat) : 0 < factNat n := by
  induction n with
  | zero => decide
  | succ n ih => unfold factNat; exact Nat.mul_pos (Nat.succ_pos n) ih

def factF (n : Nat) : F := natCast (factNat n)

theorem factF_pos (n : Nat) : (0 : F) < factF n := natCast_pos (factNat_pos n)
theorem factF_ne_zero (n : Nat) : (factF n : F) ≠ 0 := ne_of_gt' (factF_pos n)

theorem factF_succ (n : Nat) : (factF (n + 1) : F) = natCast (n + 1) * factF n := by
  change natCast ((n + 1) * factNat n) = natCast (n + 1) * natCast (factNat n)
  exact natCast_mul (n + 1) (factNat n)

def powF (a : F) : Nat → F
  | 0 => 1
  | n + 1 => a * powF a n

theorem powF_zero (a : F) : powF a 0 = 1 := rfl
theorem powF_one (a : F) : powF a 1 = a := mul_one' a
theorem powF_two (a : F) : powF a 2 = a * a := by
  change a * (a * 1) = a * a; rw [mul_one']

theorem powF_add (a : F) (m n : Nat) : powF a (m + n) = powF a m * powF a n := by
  induction m with
  | zero => rw [Nat.zero_add, powF_zero, OrdField.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]; change a * powF a (m + n) = (a * powF a m) * powF a n
    rw [ih, OrdField.mul_assoc]

theorem powF_mul_base (a b : F) (n : Nat) : powF (a * b) n = powF a n * powF b n := by
  induction n with
  | zero => rw [powF_zero, powF_zero, powF_zero, OrdField.one_mul]
  | succ n ih =>
    change (a * b) * powF (a * b) n = (a * powF a n) * (b * powF b n)
    rw [ih]; ac_rfl

theorem powF_pos {a : F} (ha : 0 < a) (n : Nat) : 0 < powF a n := by
  induction n with
  | zero => exact OrdField.zero_lt_one
  | succ n ih => exact OrdField.mul_pos ha ih

theorem powF_nonneg {a : F} (ha : 0 ≤ a) (n : Nat) : 0 ≤ powF a n := by
  induction n with
  | zero => exact le_of_lt' OrdField.zero_lt_one
  | succ n ih => exact mul_nonneg' ha ih

theorem powF_neg_even (a : F) (n : Nat) : powF (-a) (2 * n) = powF a (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n) + 2 := by omega
    rw [h2, powF_add, powF_add, ih, powF_two, powF_two, neg_mul_neg']

theorem powF_neg_odd (a : F) (n : Nat) : powF (-a) (2 * n + 1) = -(powF a (2 * n + 1)) := by
  change (-a) * powF (-a) (2 * n) = -(a * powF a (2 * n))
  rw [powF_neg_even, neg_mul']

-- Finite sums and products over Fin n
def sumFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

def prodFin : (n : Nat) → (Fin n → F) → F
  | 0, _ => 1
  | n + 1, f => prodFin n (fun i => f i.castSucc) * f (Fin.last n)

theorem sumFin_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sumFin; rw [ih, OrdField.zero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → F) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => unfold sumFin; rw [OrdField.zero_add]
  | succ n ih => unfold sumFin; dsimp only; rw [ih]; ac_rfl

theorem sumFin_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => unfold sumFin; rw [mul_zero']
  | succ n ih => unfold sumFin; rw [ih, OrdField.left_distrib]

theorem sumFin_nonneg {n : Nat} {f : Fin n → F} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact le_refl' 0
  | succ n ih =>
    unfold sumFin
    exact add_nonneg' (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem sumFin_pos_of_nonneg_of_exists_pos {n : Nat} {f : Fin n → F}
    (hnn : ∀ i, 0 ≤ f i) (hex : ∃ i, 0 < f i) : 0 < sumFin n f := by
  induction n with
  | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    unfold sumFin
    rcases hex with ⟨⟨k, hk⟩, hpos⟩
    by_cases hlast : k = n
    · subst hlast
      exact add_pos_of_nonneg_of_pos' (sumFin_nonneg (fun i => hnn i.castSucc)) hpos
    · have hlt : k < n := by omega
      have h1 := ih (fun i => hnn i.castSucc) ⟨⟨k, hlt⟩, hpos⟩
      exact add_pos_of_pos_of_nonneg' h1 (hnn (Fin.last n))

theorem prodFin_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prodFin
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem prodFin_nonneg {n : Nat} {f : Fin n → F} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ prodFin n f := by
  induction n with
  | zero => exact le_of_lt' OrdField.zero_lt_one
  | succ n ih =>
    unfold prodFin
    exact mul_nonneg' (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem prodFin_pos {n : Nat} {f : Fin n → F} (hf : ∀ i, 0 < f i) :
    0 < prodFin n f := by
  induction n with
  | zero => exact OrdField.zero_lt_one
  | succ n ih =>
    unfold prodFin
    exact OrdField.mul_pos (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem prodFin_neg {n : Nat} (f : Fin n → F) :
    prodFin n (fun i => -f i) = (if n % 2 = 0 then (1 : F) else -1) * prodFin n f := by
  induction n with
  | zero => unfold prodFin; simp [OrdField.one_mul]
  | succ n ih =>
    unfold prodFin
    rw [ih]
    by_cases hev : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp only [hev, hodd, ite_true, ite_false]
      rw [OrdField.one_mul, mul_neg', neg_mul', OrdField.one_mul]
    · have hev2 : (n + 1) % 2 = 0 := by omega
      simp only [hev, hev2, ite_false, ite_true]
      rw [OrdField.one_mul, neg_mul', OrdField.one_mul, neg_mul_neg']

-- ============================================================================
-- Univariate Polynomials over F (represented as coefficient list [c_0, c_1, ...])
-- ============================================================================

abbrev Poly (F : Type) := List F

def evalPoly : Poly F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyAdd : Poly F → Poly F → Poly F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (s : F) : Poly F → Poly F
  | [] => []
  | a :: p => (s * a) :: polyScale s p

def polyNeg (p : Poly F) : Poly F := polyScale (-1) p

def polySub (p q : Poly F) : Poly F := polyAdd p (polyNeg q)

def polyMul : Poly F → Poly F → Poly F
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyConst (c : F) : Poly F := [c]
def polyX : Poly F := [0, 1]

theorem evalPoly_nil (x : F) : evalPoly ([] : Poly F) x = 0 := rfl
theorem evalPoly_cons (c : F) (cs : Poly F) (x : F) :
    evalPoly (c :: cs) x = c + x * evalPoly cs x := rfl

theorem evalPoly_const (c x : F) : evalPoly (polyConst c) x = c := by
  unfold polyConst; simp only [evalPoly, mul_zero', add_zero']

theorem evalPoly_X (x : F) : evalPoly (polyX : Poly F) x = x := by
  unfold polyX; simp only [evalPoly, mul_zero', add_zero', mul_one', OrdField.zero_add]

theorem evalPoly_add (p q : Poly F) (x : F) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => unfold polyAdd evalPoly; rw [OrdField.zero_add]
  | cons a p ih =>
    cases q with
    | nil => unfold polyAdd evalPoly; rw [add_zero']
    | cons b q =>
      unfold polyAdd evalPoly
      rw [ih q, OrdField.left_distrib]; ac_rfl

theorem evalPoly_scale (s : F) (p : Poly F) (x : F) :
    evalPoly (polyScale s p) x = s * evalPoly p x := by
  induction p with
  | nil => unfold polyScale evalPoly; rw [mul_zero']
  | cons a p ih =>
    unfold polyScale evalPoly
    rw [ih, OrdField.left_distrib]
    congr 1; ac_rfl

theorem evalPoly_neg (p : Poly F) (x : F) :
    evalPoly (polyNeg p) x = -(evalPoly p x) := by
  unfold polyNeg
  rw [evalPoly_scale, neg_mul', OrdField.one_mul]

theorem evalPoly_sub (p q : Poly F) (x : F) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  unfold polySub
  rw [evalPoly_add, evalPoly_neg, OrdField.sub_eq_add_neg]

theorem evalPoly_mul (p q : Poly F) (x : F) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => unfold polyMul evalPoly; rw [zero_mul']
  | cons a p ih =>
    unfold polyMul
    rw [evalPoly_add, evalPoly_scale, evalPoly_cons, OrdField.zero_add, ih,
        evalPoly_cons, right_distrib']
    congr 1; ac_rfl

-- ============================================================================
-- Monic Asymptotic Sign Bounds (Classical decidability for <)
-- ============================================================================

open Classical in
noncomputable def absMax (a b : F) : F := if a < b then b else a

theorem le_absMax_left (a b : F) : a ≤ absMax a b := by
  unfold absMax; split
  · exact le_of_lt' ‹a < b›
  · exact le_refl' a

theorem le_absMax_right (a b : F) : b ≤ absMax a b := by
  unfold absMax; split
  · exact le_refl' b
  · rcases OrdField.lt_total a b with h | rfl | h
    · exact absurd h ‹¬ (a < b)›
    · exact le_refl' a
    · exact le_of_lt' h

open Classical in
noncomputable def absF (a : F) : F := if a < 0 then -a else a

theorem absF_nonneg (a : F) : 0 ≤ absF a := by
  unfold absF; split
  · exact le_of_lt' (neg_pos_of_neg' ‹a < 0›)
  · rcases OrdField.lt_total a 0 with h | rfl | h
    · exact absurd h ‹¬ (a < 0)›
    · exact le_refl' 0
    · exact le_of_lt' h

theorem neg_absF_le (a : F) : -(absF a) ≤ a := by
  unfold absF; split
  · rw [neg_neg']; exact le_refl' a
  · rcases OrdField.lt_total a 0 with h | rfl | h
    · exact absurd h ‹¬ (a < 0)›
    · rw [neg_zero']; exact le_refl' 0
    · exact le_of_lt' (OrdField.lt_trans (neg_neg_of_pos' h) h)

theorem le_absF (a : F) : a ≤ absF a := by
  unfold absF; split
  · exact le_of_lt' (OrdField.lt_trans ‹a < 0› (neg_pos_of_neg' ‹a < 0›))
  · exact le_refl' a

theorem absF_of_pos {a : F} (ha : 0 < a) : absF a = a := by
  unfold absF; simp only [lt_asymm' ha, ite_false]

theorem absF_of_neg {a : F} (ha : a < 0) : absF a = -a := by
  unfold absF; simp only [ha, ite_true]

noncomputable def polyNorm1 : Poly F → F
  | [] => 0
  | c :: cs => absF c + polyNorm1 cs

theorem polyNorm1_nonneg (p : Poly F) : 0 ≤ polyNorm1 p := by
  induction p with
  | nil => exact le_refl' 0
  | cons c cs ih => exact add_nonneg' (absF_nonneg c) ih

private theorem powF_ge_one {a : F} (ha : 1 ≤ a) (k : Nat) : 1 ≤ powF a k := by
  induction k with
  | zero => exact le_refl' 1
  | succ k ih =>
    change 1 ≤ a * powF a k
    have h1 : 1 * powF a k ≤ a * powF a k := by
      rcases (OrdField.le_iff_lt_or_eq 1 a).mp ha with h | h
      · exact le_of_lt' (mul_lt_mul_of_pos_right' h (lt_of_lt_of_le' OrdField.zero_lt_one ih))
      · rw [h]; exact le_refl' _
    rw [OrdField.one_mul] at h1
    exact le_trans' ih h1

private theorem mul_bound_abs {x y B : F} (h1 : -B ≤ y) (h2 : y ≤ B) :
    -(absF x * B) ≤ x * y ∧ x * y ≤ absF x * B := by
  rcases OrdField.lt_total x 0 with hneg | rfl | hpos
  · rw [absF_of_neg hneg]
    have hnx : 0 < -x := neg_pos_of_neg' hneg
    have ha : (-x) * y ≤ (-x) * B := by
      rcases (OrdField.le_iff_lt_or_eq y B).mp h2 with h | rfl
      · exact le_of_lt' (mul_lt_mul_of_pos_left' h hnx)
      · exact le_refl' _
    have hb : (-x) * (-B) ≤ (-x) * y := by
      rcases (OrdField.le_iff_lt_or_eq (-B) y).mp h1 with h | rfl
      · exact le_of_lt' (mul_lt_mul_of_pos_left' h hnx)
      · exact le_refl' _
    rw [neg_mul'] at ha; rw [neg_mul_neg', neg_mul'] at hb
    constructor
    · rcases (OrdField.le_iff_lt_or_eq _ _).mp ha with h | h
      · have h' := neg_lt_neg' h; rw [neg_neg'] at h'; exact le_of_lt' h'
      · have h' := congrArg (- ·) h; rw [neg_neg'] at h'; rw [h']; exact le_refl' _
    · rcases (OrdField.le_iff_lt_or_eq _ _).mp hb with h | h
      · have h' := neg_lt_neg' h; rw [neg_neg', ← neg_mul'] at h'; exact le_of_lt' h'
      · have h' := congrArg (- ·) h; rw [neg_neg', ← neg_mul'] at h'; rw [← h']; exact le_refl' _
  · have h0 : absF (0 : F) = 0 := by unfold absF; simp only [OrdField.lt_irrefl, ite_false]
    rw [zero_mul', h0, zero_mul', neg_zero']
    exact ⟨le_refl' 0, le_refl' 0⟩
  · rw [absF_of_pos hpos]
    constructor
    · rcases (OrdField.le_iff_lt_or_eq (-B) y).mp h1 with h | h
      · have h' := mul_lt_mul_of_pos_left' h hpos; rw [mul_neg'] at h'; exact le_of_lt' h'
      · rw [← h, mul_neg']; exact le_refl' _
    · rcases (OrdField.le_iff_lt_or_eq y B).mp h2 with h | rfl
      · exact le_of_lt' (mul_lt_mul_of_pos_left' h hpos)
      · exact le_refl' _

theorem evalPoly_tight_bound (p : Poly F) {x : F} (hx : 1 ≤ absF x) :
    -(polyNorm1 p * powF (absF x) (p.length - 1)) ≤ evalPoly p x ∧
    evalPoly p x ≤ polyNorm1 p * powF (absF x) (p.length - 1) := by
  cases p with
  | nil =>
    unfold polyNorm1 evalPoly; rw [zero_mul', neg_zero']; exact ⟨le_refl' 0, le_refl' 0⟩
  | cons c cs =>
    induction cs generalizing c with
    | nil =>
      change -((absF c + 0) * powF (absF x) 0) ≤ c + x * 0 ∧ c + x * 0 ≤ (absF c + 0) * powF (absF x) 0
      rw [add_zero', powF_zero, mul_one', mul_zero', add_zero']
      exact ⟨neg_absF_le c, le_absF c⟩
    | cons c2 cs2 ih =>
      have hih := ih c2
      have hpow : 1 ≤ powF (absF x) (cs2.length + 1) := powF_ge_one hx (cs2.length + 1)
      have hx_ev := mul_bound_abs (x := x) hih.1 hih.2
      have hprod : absF x * (polyNorm1 (c2 :: cs2) * powF (absF x) cs2.length) =
          polyNorm1 (c2 :: cs2) * powF (absF x) (cs2.length + 1) := by
        change absF x * (polyNorm1 (c2 :: cs2) * powF (absF x) cs2.length) =
          polyNorm1 (c2 :: cs2) * (absF x * powF (absF x) cs2.length); ac_rfl
      simp only [List.length_cons, Nat.add_sub_cancel] at hx_ev
      rw [hprod] at hx_ev
      have hc_le : absF c ≤ absF c * powF (absF x) (cs2.length + 1) := by
        have h1 : absF c * 1 ≤ absF c * powF (absF x) (cs2.length + 1) := by
          rcases (OrdField.le_iff_lt_or_eq 0 (absF c)).mp (absF_nonneg c) with hpos | h0
          · rcases (OrdField.le_iff_lt_or_eq 1 _).mp hpow with hlt | heq
            · exact le_of_lt' (mul_lt_mul_of_pos_left' hlt hpos)
            · rw [heq]; exact le_refl' _
          · rw [← h0, zero_mul', zero_mul']; exact le_refl' 0
        rw [mul_one'] at h1; exact h1
      change -((absF c + polyNorm1 (c2 :: cs2)) * powF (absF x) (cs2.length + 1)) ≤
             c + x * evalPoly (c2 :: cs2) x ∧
             c + x * evalPoly (c2 :: cs2) x ≤
             (absF c + polyNorm1 (c2 :: cs2)) * powF (absF x) (cs2.length + 1)
      rw [right_distrib', neg_add']
      constructor
      · have hcl : -(absF c * powF (absF x) (cs2.length + 1)) ≤ c := by
          have hneg : -(absF c * powF (absF x) (cs2.length + 1)) ≤ -(absF c) := by
            rcases (OrdField.le_iff_lt_or_eq _ _).mp hc_le with h | h
            · exact le_of_lt' (neg_lt_neg' h)
            · rw [← h]; exact le_refl' (-(absF c))
          exact le_trans' hneg (neg_absF_le c)
        exact add_le_add' hcl hx_ev.1
      · exact add_le_add' (le_trans' (le_absF c) hc_le) hx_ev.2

/-- Asymptotic sign of any monic polynomial `x^d + q(x)` (`q.length = d`). -/
theorem monic_asymptotic_pos (q : Poly F) (d : Nat) (hq : q.length = d) (bound : F) :
    ∃ M : F, bound < M ∧ 0 < M ∧
      0 < powF M d + evalPoly q M ∧
      (d % 2 = 0 → 0 < powF (-M) d + evalPoly q (-M)) ∧
      (d % 2 = 1 → powF (-M) d + evalPoly q (-M) < 0) := by
  let M : F := absMax bound 0 + polyNorm1 q + 2
  have h2 : (0 : F) < 2 := pos_of_natCast_succ 1
  have h1lt2 : (1 : F) < 2 := by
    have h := OrdField.add_lt_add_left OrdField.zero_lt_one (1 : F)
    rw [add_zero'] at h
    change (1 : F) < ((0 : F) + 1) + 1; rw [OrdField.zero_add]; exact h
  have hM_gt_bound : bound < M := by
    unfold M
    have hpos := add_pos_of_nonneg_of_pos' (polyNorm1_nonneg q) h2
    have hlt := OrdField.add_lt_add_left hpos (absMax bound 0)
    rw [add_zero', ← OrdField.add_assoc] at hlt
    exact lt_of_le_of_lt' (le_absMax_left bound 0) hlt
  have hM_gt_norm : polyNorm1 q + 1 < M := by
    unfold M
    have hlt1 : polyNorm1 q + 1 < polyNorm1 q + 2 := OrdField.add_lt_add_left h1lt2 (polyNorm1 q)
    have hlt2 : 0 + (polyNorm1 q + 2) ≤ absMax bound 0 + (polyNorm1 q + 2) :=
      add_le_add' (le_absMax_right bound 0) (le_refl' _)
    rw [OrdField.zero_add, ← OrdField.add_assoc] at hlt2
    exact lt_of_lt_of_le' hlt1 hlt2
  have hM_gt1 : 1 < M := by
    have hge : 1 ≤ polyNorm1 q + 1 := by
      have h := add_le_add' (polyNorm1_nonneg q) (le_refl' (1 : F))
      rw [OrdField.zero_add] at h; exact h
    exact lt_of_le_of_lt' hge hM_gt_norm
  have hM_pos : 0 < M := OrdField.lt_trans OrdField.zero_lt_one hM_gt1
  have habsM : absF M = M := absF_of_pos hM_pos
  have habsNM : absF (-M) = M := by rw [absF_of_neg (neg_neg_of_pos' hM_pos), neg_neg']
  have hnorm_lt_M : polyNorm1 q < M := by
    have hlt := OrdField.add_lt_add_left OrdField.zero_lt_one (polyNorm1 q)
    rw [add_zero'] at hlt
    exact OrdField.lt_trans hlt hM_gt_norm
  refine ⟨M, hM_gt_bound, hM_pos, ?_, ?_, ?_⟩
  · cases d with
    | zero =>
      cases q with
      | nil => unfold evalPoly; rw [powF_zero, add_zero']; exact OrdField.zero_lt_one
      | cons _ _ => simp at hq
    | succ k =>
      have hbd := (evalPoly_tight_bound q (x := M) (by rw [habsM]; exact le_of_lt' hM_gt1)).1
      rw [habsM, hq] at hbd; simp only [Nat.add_sub_cancel] at hbd
      have hlt : polyNorm1 q * powF M k < powF M (k + 1) :=
        mul_lt_mul_of_pos_right' hnorm_lt_M (powF_pos hM_pos k)
      have hpos : 0 < powF M (k + 1) + -(polyNorm1 q * powF M k) := by
        rw [← OrdField.sub_eq_add_neg]; exact sub_pos_of_lt' hlt
      exact lt_of_lt_of_le' hpos (add_le_add' (le_refl' _) hbd)
  · intro hev
    cases d with
    | zero =>
      cases q with
      | nil => unfold evalPoly; rw [powF_zero, add_zero']; exact OrdField.zero_lt_one
      | cons _ _ => simp at hq
    | succ k =>
      have hpow_eq : powF (-M) (k + 1) = powF M (k + 1) := by
        have hk2 : k + 1 = 2 * ((k + 1) / 2) := by omega
        rw [hk2, powF_neg_even]
      rw [hpow_eq]
      have hbd := (evalPoly_tight_bound q (x := -M) (by rw [habsNM]; exact le_of_lt' hM_gt1)).1
      rw [habsNM, hq] at hbd; simp only [Nat.add_sub_cancel] at hbd
      have hlt : polyNorm1 q * powF M k < powF M (k + 1) :=
        mul_lt_mul_of_pos_right' hnorm_lt_M (powF_pos hM_pos k)
      have hpos : 0 < powF M (k + 1) + -(polyNorm1 q * powF M k) := by
        rw [← OrdField.sub_eq_add_neg]; exact sub_pos_of_lt' hlt
      exact lt_of_lt_of_le' hpos (add_le_add' (le_refl' _) hbd)
  · intro hodd
    cases d with
    | zero => omega
    | succ k =>
      have hpow_eq : powF (-M) (k + 1) = -(powF M (k + 1)) := by
        have hk2 : k + 1 = 2 * (k / 2) + 1 := by omega
        rw [hk2, powF_neg_odd]
      rw [hpow_eq]
      have hbd := (evalPoly_tight_bound q (x := -M) (by rw [habsNM]; exact le_of_lt' hM_gt1)).2
      rw [habsNM, hq] at hbd; simp only [Nat.add_sub_cancel] at hbd
      have hlt : polyNorm1 q * powF M k < powF M (k + 1) :=
        mul_lt_mul_of_pos_right' hnorm_lt_M (powF_pos hM_pos k)
      have hneg : -(powF M (k + 1)) + polyNorm1 q * powF M k < 0 := by
        have h1 := neg_neg_of_pos' (sub_pos_of_lt' hlt)
        rw [OrdField.sub_eq_add_neg, neg_add', neg_neg'] at h1
        exact h1
      exact lt_of_le_of_lt' (add_le_add' (le_refl' _) hbd) hneg

-- ============================================================================
-- Ordered Field with Polynomial IVT & General Interlacing Root Theorem
-- ============================================================================

/-- A strictly increasing family of `m` roots of `p`. -/
def HasStrictRealRoots (p : Poly F) (m : Nat) : Prop :=
  ∃ r : Fin m → F,
    (∀ i j : Fin m, i.val < j.val → r i < r j) ∧
    (∀ i : Fin m, evalPoly p (r i) = 0)

end OrdFieldLemmas

class IVTOrdField (F : Type) extends OrdField F where
  poly_ivt : ∀ (p : Poly F) (a b : F),
    a < b → evalPoly p a * evalPoly p b < 0 → ∃ r : F, a < r ∧ r < b ∧ evalPoly p r = 0

section IVTLemmas

variable {F : Type} [IVTOrdField F]

/-- General interlacing root-existence theorem:
    If `evalPoly p a > 0`, `evalPoly p b > 0`, and `x : Fin (2*n - 1) → F` are strictly ordered
    points inside `(a, b)` where `p` strictly alternates sign (`< 0` at even indices, `> 0` at
    odd indices), then `p` has `2*n` strictly ordered, pairwise distinct roots. -/
theorem roots_from_alternating_signs (p : Poly F) (n : Nat) (hn : 1 ≤ n)
    (a b : F) (x : Fin (2 * n - 1) → F)
    (ha_lt : a < x ⟨0, by omega⟩)
    (hb_gt : x ⟨2 * n - 2, by omega⟩ < b)
    (hx_inc : ∀ i j : Fin (2 * n - 1), i.val < j.val → x i < x j)
    (hpa : 0 < evalPoly p a) (hpb : 0 < evalPoly p b)
    (hsign : ∀ i : Fin (2 * n - 1),
      (i.val % 2 = 0 → evalPoly p (x i) < 0) ∧ (i.val % 2 = 1 → 0 < evalPoly p (x i))) :
    HasStrictRealRoots p (2 * n) := by
  let e : Fin (2 * n + 1) → F := fun i =>
    if h0 : i.val = 0 then a
    else if hlast : i.val = 2 * n then b
    else x ⟨i.val - 1, by omega⟩
  have he_lt : ∀ k : Fin (2 * n), e ⟨k.val, by omega⟩ < e ⟨k.val + 1, by omega⟩ := by
    intro ⟨k, hk⟩
    unfold e; dsimp only
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (1 : Nat) ≠ 2 * n := by omega
      simp [hne, ha_lt]
    · by_cases hklast : k + 1 = 2 * n
      · have hne1 : k ≠ 2 * n := by omega
        have hk_eq : k - 1 = 2 * n - 2 := by omega
        simp only [hk0, hne1, hklast, dite_false, dite_true, show 2 * n ≠ 0 by omega]
        exact (show x ⟨k - 1, by omega⟩ = x ⟨2 * n - 2, by omega⟩ by congr 1; exact Fin.ext hk_eq) ▸ hb_gt
      · have hne1 : k ≠ 2 * n := by omega
        have hne2 : k + 1 ≠ 0 := by omega
        simp only [hk0, hne1, hne2, hklast, dite_false]
        exact hx_inc ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)
  have he_opp : ∀ k : Fin (2 * n), evalPoly p (e ⟨k.val, by omega⟩) * evalPoly p (e ⟨k.val + 1, by omega⟩) < 0 := by
    intro ⟨k, hk⟩
    unfold e; dsimp only
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (1 : Nat) ≠ 2 * n := by omega
      simp only [dite_true, show (1 : Nat) ≠ 0 by omega, hne, dite_false]
      exact mul_neg_of_pos_of_neg' hpa ((hsign ⟨0, by omega⟩).1 rfl)
    · by_cases hklast : k + 1 = 2 * n
      · have hne1 : k ≠ 2 * n := by omega
        have hev : (k - 1) % 2 = 0 := by omega
        simp only [hk0, hne1, hklast, dite_false, dite_true, show 2 * n ≠ 0 by omega]
        exact mul_neg_of_neg_of_pos' ((hsign ⟨k - 1, by omega⟩).1 hev) hpb
      · have hne1 : k ≠ 2 * n := by omega
        have hne2 : k + 1 ≠ 0 := by omega
        simp only [hk0, hne1, hne2, hklast, dite_false]
        by_cases hev : (k - 1) % 2 = 0
        · have hodd : k % 2 = 1 := by omega
          exact mul_neg_of_neg_of_pos' ((hsign ⟨k - 1, by omega⟩).1 hev) ((hsign ⟨k, by omega⟩).2 hodd)
        · have hodd : (k - 1) % 2 = 1 := by omega
          have hev2 : k % 2 = 0 := by omega
          exact mul_neg_of_pos_of_neg' ((hsign ⟨k - 1, by omega⟩).2 hodd) ((hsign ⟨k, by omega⟩).1 hev2)
  have hex : ∀ k : Fin (2 * n),
      ∃ r : F, e ⟨k.val, by omega⟩ < r ∧ r < e ⟨k.val + 1, by omega⟩ ∧ evalPoly p r = 0 :=
    fun k => IVTOrdField.poly_ivt p _ _ (he_lt k) (he_opp k)
  let r : Fin (2 * n) → F := fun k => Classical.choose (hex k)
  have hr_spec : ∀ k : Fin (2 * n),
      e ⟨k.val, by omega⟩ < r k ∧ r k < e ⟨k.val + 1, by omega⟩ ∧ evalPoly p (r k) = 0 :=
    fun k => Classical.choose_spec (hex k)
  have he_mono : ∀ (i j : Nat) (hi : i < 2 * n + 1) (hj : j < 2 * n + 1), i ≤ j →
      e ⟨i, hi⟩ ≤ e ⟨j, hj⟩ := by
    intro i j hi hj hij
    have hd : ∃ d, j = i + d := ⟨j - i, by omega⟩
    rcases hd with ⟨d, rfl⟩
    induction d with
    | zero => exact le_refl' _
    | succ d ih =>
      have hstep := le_of_lt' (he_lt ⟨i + d, by omega⟩)
      exact le_trans' (ih (by omega) (by omega)) hstep
  refine ⟨r, ?_, fun k => (hr_spec k).2.2⟩
  intro i j hij
  have h1 := (hr_spec i).2.1
  have h2 := he_mono (i.val + 1) j.val (by omega) (by omega) (by omega)
  have h3 := (hr_spec j).1
  exact OrdField.lt_trans (lt_of_lt_of_le' h1 h2) h3

end IVTLemmas

section AlgebraicObstructions

variable {F : Type} [OrdField F]

-- ============================================================================
-- Purely Algebraic Non-Real-Rootedness Obstructions (No IVT needed!)
-- ============================================================================

/-- **Vieta Obstruction**: If `n` is odd and `Q(0) > 0`, then `Q` cannot factor into
    `n` nonnegative roots `∏_{i : Fin n} (x - μ_i)` with `∀ i, 0 ≤ μ_i`. -/
theorem odd_deg_pos_const_no_nonneg_factorization {n : Nat} (hodd : n % 2 = 1)
    (Q : F → F) (hQ0 : 0 < Q 0) (mu : Fin n → F) (hmu : ∀ i, 0 ≤ mu i) :
    ¬ (∀ x : F, Q x = prodFin n (fun i => x - mu i)) := by
  intro hfac
  have h0 := hfac 0
  have hsub : prodFin n (fun i => (0 : F) - mu i) = prodFin n (fun i => -mu i) := by
    apply prodFin_congr; intro i
    rw [OrdField.sub_eq_add_neg, OrdField.zero_add]
  rw [hsub, prodFin_neg] at h0
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ite_false] at h0
  rw [neg_mul', OrdField.one_mul] at h0
  have hnn : 0 ≤ prodFin n mu := prodFin_nonneg hmu
  have hneg : -(prodFin n mu) ≤ 0 := by
    rcases (OrdField.le_iff_lt_or_eq 0 (prodFin n mu)).mp hnn with h | h
    · exact le_of_lt' (neg_neg_of_pos' h)
    · rw [← h, neg_zero']; exact le_refl' 0
  rw [← h0] at hneg
  exact not_lt_of_le' hneg hQ0

-- ============================================================================
-- Universal Nonnegative-Root Inequality: 3 * e1(x) * e3(x) <= 2 * e2(x)^2
-- ============================================================================

def elemSym : (k : Nat) → (n : Nat) → (Fin n → F) → F
  | 0, _, _ => 1
  | _ + 1, 0, _ => 0
  | k + 1, n + 1, x =>
    elemSym (k + 1) n (fun i => x i.castSucc) +
    x (Fin.last n) * elemSym k n (fun i => x i.castSucc)

theorem elemSym_nonneg {k n : Nat} {x : Fin n → F} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ elemSym k n x := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact le_of_lt' OrdField.zero_lt_one
    | succ _ => exact le_refl' 0
  | succ n ih =>
    cases k with
    | zero => exact le_of_lt' OrdField.zero_lt_one
    | succ k =>
      unfold elemSym
      exact add_nonneg' (ih (fun i => hx i.castSucc))
        (mul_nonneg' (hx (Fin.last n)) (ih (fun i => hx i.castSucc)))

theorem elemSym1_sq_ge_two_elemSym2 {n : Nat} (x : Fin n → F) :
    (2 : F) * elemSym 2 n x ≤ elemSym 1 n x * elemSym 1 n x := by
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  induction n with
  | zero =>
    change 2 * (0 : F) ≤ 0 * 0
    rw [mul_zero', zero_mul']; exact le_refl' 0
  | succ n ih =>
    let y : Fin n → F := fun i => x i.castSucc
    let z : F := x (Fin.last n)
    have he1 : elemSym 1 (n + 1) x = elemSym 1 n y + z := by
      simp only [elemSym, mul_one']; rfl
    have he2 : elemSym 2 (n + 1) x = elemSym 2 n y + z * elemSym 1 n y := rfl
    rw [he1, he2]
    apply le_of_sub_nonneg'
    have hdiff : ∀ E1 E2 : F, (E1 + z) * (E1 + z) - 2 * (E2 + z * E1) = (E1 * E1 - 2 * E2) + z * z := by
      intro E1 E2
      rw [h2]; simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib', OrdField.one_mul, neg_add']
      have hc : z * E1 + -(z * E1) = 0 := OrdField.add_neg_cancel _
      have hm : E1 * z = z * E1 := OrdField.mul_comm _ _
      rw [hm]
      calc E1 * E1 + z * E1 + (z * E1 + z * z) + ((-E2 + -E2) + (-(z * E1) + -(z * E1)))
          = (E1 * E1 + (-E2 + -E2)) + z * z + ((z * E1 + -(z * E1)) + (z * E1 + -(z * E1))) := by ac_rfl
        _ = (E1 * E1 + (-E2 + -E2)) + z * z := by rw [hc, OrdField.zero_add, add_zero']
    rw [hdiff]
    exact add_nonneg' (sub_nonneg_of_le' (ih y)) (sq_nonneg' z)

theorem elemSym1_mul_elemSym2_ge_three_elemSym3 {n : Nat} {x : Fin n → F} (hx : ∀ i, 0 ≤ x i) :
    (3 : F) * elemSym 3 n x ≤ elemSym 1 n x * elemSym 2 n x := by
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have h3 : (3 : F) = 1 + 1 + 1 := by change (((0 : F) + 1) + 1) + 1 = 1 + 1 + 1; rw [OrdField.zero_add]
  induction n with
  | zero =>
    change 3 * (0 : F) ≤ 0 * 0; rw [mul_zero', zero_mul']; exact le_refl' 0
  | succ n ih =>
    let y : Fin n → F := fun i => x i.castSucc
    let z : F := x (Fin.last n)
    have hy : ∀ i, 0 ≤ y i := fun i => hx i.castSucc
    have hz : 0 ≤ z := hx (Fin.last n)
    have he1 : elemSym 1 (n + 1) x = elemSym 1 n y + z := by
      simp only [elemSym, mul_one']; rfl
    have he2 : elemSym 2 (n + 1) x = elemSym 2 n y + z * elemSym 1 n y := rfl
    have he3 : elemSym 3 (n + 1) x = elemSym 3 n y + z * elemSym 2 n y := rfl
    rw [he1, he2, he3]
    apply le_of_sub_nonneg'
    have hdiff : ∀ E1 E2 E3 : F,
        (E1 + z) * (E2 + z * E1) - 3 * (E3 + z * E2) =
        (E1 * E2 - 3 * E3) + z * (E1 * E1 - 2 * E2) + (z * z) * E1 := by
      intro E1 E2 E3
      rw [h3, h2]
      simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib', OrdField.one_mul, neg_add', mul_neg']
      have hc : z * E2 + -(z * E2) = 0 := OrdField.add_neg_cancel _
      have hm1 : E1 * (z * E1) = z * (E1 * E1) := by ac_rfl
      have hm2 : z * (z * E1) = z * z * E1 := by ac_rfl
      rw [hm1, hm2]
      calc _ = (E1 * E2 + (-E3 + -E3 + -E3)) + (z * (E1 * E1) + (-(z * E2) + -(z * E2))) +
            z * z * E1 + (z * E2 + -(z * E2)) := by ac_rfl
        _ = _ := by rw [hc, add_zero']
    rw [hdiff]
    exact add_nonneg'
      (add_nonneg' (sub_nonneg_of_le' (ih hy)) (mul_nonneg' hz (sub_nonneg_of_le' (elemSym1_sq_ge_two_elemSym2 y))))
      (mul_nonneg' (sq_nonneg' z) (elemSym_nonneg hy))

theorem elemSym2_sq_ge_three_halves {n : Nat} {x : Fin n → F} (hx : ∀ i, 0 ≤ x i) :
    (3 : F) * elemSym 1 n x * elemSym 3 n x ≤ 2 * (elemSym 2 n x * elemSym 2 n x) := by
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have h3 : (3 : F) = 1 + 1 + 1 := by change (((0 : F) + 1) + 1) + 1 = 1 + 1 + 1; rw [OrdField.zero_add]
  induction n with
  | zero =>
    change 3 * (0 : F) * 0 ≤ 2 * (0 * 0)
    rw [mul_zero', mul_zero', mul_zero']; exact le_refl' 0
  | succ n ih =>
    let y : Fin n → F := fun i => x i.castSucc
    let z : F := x (Fin.last n)
    have hy : ∀ i, 0 ≤ y i := fun i => hx i.castSucc
    have hz : 0 ≤ z := hx (Fin.last n)
    have he1 : elemSym 1 (n + 1) x = elemSym 1 n y + z := by
      simp only [elemSym, mul_one']; rfl
    have he2 : elemSym 2 (n + 1) x = elemSym 2 n y + z * elemSym 1 n y := rfl
    have he3 : elemSym 3 (n + 1) x = elemSym 3 n y + z * elemSym 2 n y := rfl
    rw [he1, he2, he3]
    apply le_of_sub_nonneg'
    have hdiff : ∀ E1 E2 E3 : F,
        2 * ((E2 + z * E1) * (E2 + z * E1)) - 3 * (E1 + z) * (E3 + z * E2) =
        (2 * (E2 * E2) - 3 * E1 * E3) + z * (E1 * E2 - 3 * E3) +
        (z * z) * (2 * (E1 * E1 - 2 * E2) + E2) := by
      intro E1 E2 E3
      rw [h3, h2]
      simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib', OrdField.one_mul, neg_add', mul_neg']
      have ha1 : E2 * (z * E1) = z * E1 * E2 := by ac_rfl
      have ha2 : (z * E1) * E2 = z * E1 * E2 := by ac_rfl
      have ha3 : (z * E1) * (z * E1) = z * z * (E1 * E1) := by ac_rfl
      have ha4 : E1 * (z * E2) = z * E1 * E2 := by ac_rfl
      have ha5 : z * (z * E2) = z * z * E2 := by ac_rfl
      have ha6 : z * (E1 * E2) = z * E1 * E2 := by ac_rfl
      rw [ha1, ha2, ha3, ha4, ha5, ha6]
      have hgen : ∀ A B C D E F0 : F,
          (A + B + (B + C) + (A + B + (B + C))) +
          ((-(D + D + D) + -(E + E + E)) + (-(B + B + B) + -(F0 + F0 + F0))) =
          (A + A + -(D + D + D)) + (B + -(E + E + E)) +
          ((C + -(F0 + F0) + (C + -(F0 + F0))) + F0) := by
        intro A B C D E F0
        have kB : B + -B = 0 := OrdField.add_neg_cancel B
        have kF : F0 + -F0 = 0 := OrdField.add_neg_cancel F0
        calc (A + B + (B + C) + (A + B + (B + C))) +
              ((-(D + D + D) + -(E + E + E)) + (-(B + B + B) + -(F0 + F0 + F0)))
            = (A + A + -(D + D + D)) + (B + -(E + E + E)) + (C + C) +
              (-(F0 + F0 + F0)) + ((B + -B) + (B + -B) + (B + -B)) := by
              rw [neg_add' (B + B), neg_add' B]; ac_rfl
          _ = (A + A + -(D + D + D)) + (B + -(E + E + E)) + (C + C) +
              (-(F0 + F0 + F0)) := by rw [kB, OrdField.zero_add, OrdField.zero_add, add_zero']
          _ = (A + A + -(D + D + D)) + (B + -(E + E + E)) + (C + C) +
              (-(F0 + F0 + F0)) + (F0 + -F0) := by rw [kF, add_zero']
          _ = (A + A + -(D + D + D)) + (B + -(E + E + E)) +
              ((C + -(F0 + F0) + (C + -(F0 + F0))) + F0) := by
              rw [neg_add' (F0 + F0), neg_add' F0]; ac_rfl
      have hmain := hgen (E2 * E2) (z * E1 * E2) (z * z * (E1 * E1)) (E1 * E3) (z * E3) (z * z * E2)
      simp only [neg_add'] at hmain

      calc _ = (E2 * E2 + z * E1 * E2 + (z * E1 * E2 + z * z * (E1 * E1)) +
              (E2 * E2 + z * E1 * E2 + (z * E1 * E2 + z * z * (E1 * E1)))) +
            ((-(E1 * E3) + -(E1 * E3) + -(E1 * E3) + (-(z * E3) + -(z * E3) + -(z * E3))) +
             (-(z * E1 * E2) + -(z * E1 * E2) + -(z * E1 * E2) + (-(z * z * E2) + -(z * z * E2) + -(z * z * E2)))) := by ac_rfl
        _ = _ := by rw [hmain]; ac_rfl
    rw [hdiff]
    exact add_nonneg'
      (add_nonneg' (sub_nonneg_of_le' (ih hy))
        (mul_nonneg' hz (sub_nonneg_of_le' (elemSym1_mul_elemSym2_ge_three_elemSym3 hy))))
      (mul_nonneg' (sq_nonneg' z)
        (add_nonneg' (mul_nonneg' (le_of_lt' (pos_of_natCast_succ 1))
          (sub_nonneg_of_le' (elemSym1_sq_ge_two_elemSym2 y))) (elemSym_nonneg hy)))

end AlgebraicObstructions

end OddMoments
