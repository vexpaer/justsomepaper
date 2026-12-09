/-
ERHCriticalLine/OrderedField.lean

Minimal self-contained algebraic foundations (OrderedField + exact rational Q)
for the standalone Lean 4.33.1 formalization of:
  "Breaking the CM-Core Critical-Line Ceiling and Sharp Distinct-Zero Proportions
   for Non-CM Dedekind Zeta Functions and GL_2 L-Functions"

Zero external dependencies (no Mathlib), zero sorry, zero custom axioms.
-/

namespace ERHCriticalLine

/-- Minimal totally ordered field axiomatization sufficient for exact
    linear-algebraic, spectral, and variational inequalities. -/
class HasZero (α : Type u) where
  zero : α

class HasOne (α : Type u) where
  one : α

instance {α : Type u} [HasZero α] : OfNat α 0 := ⟨HasZero.zero⟩
instance {α : Type u} [HasOne α] : OfNat α 1 := ⟨HasOne.one⟩

class OrderedField (F : Type u) extends
    Add F, Sub F, Mul F, Div F, Neg F, HasZero F, HasOne F, LE F, LT F where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * (1 / a) = 1
  div_eq_mul_inv : ∀ a b : F, a / b = a * (1 / b)
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : F}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : F, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_nonneg : ∀ {a b : F}, (0 : F) ≤ a → (0 : F) ≤ b → (0 : F) ≤ a * b

namespace OrderedField

variable {F : Type u} [OrderedField F]

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_add_cancel (a : F) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : b + a = c + a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_neg (a : F) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by
    rw [add_neg_cancel, neg_add_cancel]
  exact add_left_cancel h

theorem neg_zero : -(0 : F) = 0 := by
  have h : (0 : F) + (-(0 : F)) = (0 : F) + 0 := by
    rw [add_neg_cancel, add_zero]
  exact add_left_cancel h

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + (-(a + b)) = (a + b) + ((-a) + (-b)) := by
    rw [add_neg_cancel]
    calc (0 : F) = (a + (-a)) + (b + (-b)) := by rw [add_neg_cancel, add_neg_cancel, add_zero]
      _ = (a + b) + ((-a) + (-b)) := by
        rw [add_assoc a (-a), ← add_assoc (-a) b (-b), add_comm (-a) b,
            add_assoc b (-a) (-b), ← add_assoc a b]
  exact add_left_cancel h

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel]
  exact add_left_cancel h

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : F) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem left_distrib_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem right_distrib_sub (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : F} (h : a < b) : ¬ b ≤ a :=
  ((lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (le_trans h2 hca)

theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact not_le_of_lt h (le_refl a)

theorem ne_of_gt {a b : F} (h : a < b) : b ≠ a :=
  Ne.symm (ne_of_lt h)

theorem sub_nonneg_of_le {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rw [neg_add_cancel, zero_add, add_comm (-a) b, add_assoc, add_comm (-a) (-b),
      ← add_assoc b (-b) (-a), add_neg_cancel, zero_add] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : (0 : F) ≤ -a := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  rcases le_total (0 : F) a with h | h
  · exact mul_nonneg h h
  · have hn : (0 : F) ≤ -a := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_lt_one : (0 : F) < 1 := by
  rw [lt_iff_le_not_le]
  have h01 : (0 : F) ≤ 1 := by
    have h := sq_nonneg (1 : F)
    rw [mul_one] at h
    exact h
  refine ⟨h01, ?_⟩
  intro h10
  exact zero_ne_one (le_antisymm h01 h10)

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  have hsub : (0 : F) ≤ b - a := sub_nonneg_of_le h
  have hmul : (0 : F) ≤ c * (b - a) := mul_nonneg hc hsub
  rw [left_distrib_sub] at hmul
  exact le_of_sub_nonneg hmul

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro hle
  have h0 : a * b = 0 := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have h1 : (1 / a) * (a * b) = (1 / a) * 0 := congrArg ((1 / a) * ·) h0
  rw [← mul_assoc, mul_comm (1 / a) a, mul_inv_cancel a ha0, one_mul, mul_zero] at h1
  exact hb0 h1

theorem add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add_left (le_of_lt h) c, ?_⟩
  intro hle
  have h1 := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h1 := add_lt_add_left hb a
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < 1 / a := by
  rcases le_total (1 / a) 0 with hle | hge
  · have hneg : (0 : F) ≤ -(1 / a) := neg_nonneg_of_nonpos hle
    have hmul : (0 : F) ≤ a * (-(1 / a)) := mul_nonneg (le_of_lt ha) hneg
    rw [mul_neg, mul_inv_cancel a (ne_of_gt ha)] at hmul
    have h10 : (1 : F) ≤ 0 := by
      have h2 := add_le_add_left hmul 1
      rw [add_zero, add_neg_cancel] at h2
      exact h2
    exact absurd h10 (not_le_of_lt zero_lt_one)
  · rw [lt_iff_le_not_le]
    refine ⟨hge, ?_⟩
    intro hle
    have h0 : 1 / a = 0 := le_antisymm hle hge
    have h1 := mul_inv_cancel a (ne_of_gt ha)
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1

theorem div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem mul_div_cancel (a : F) {b : F} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem div_mul_cancel (a : F) {b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm (1 / b) b, mul_inv_cancel b hb, mul_one]

theorem le_div_iff {a b c : F} (hc : (0 : F) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at h1
    exact h1

theorem div_le_iff {a b c : F} (hc : (0 : F) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel a (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at h1
    exact h1

theorem lt_div_iff {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, le_div_iff hc, div_le_iff hc]

theorem div_lt_iff {a b c : F} (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, div_le_iff hc, le_div_iff hc]

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : (0 : F) < c) :
    c * a < c * b := by
  have hsub : (0 : F) < b - a := by
    have h1 := add_lt_add_right h (-a)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1
  have hmul := mul_pos hc hsub
  rw [left_distrib_sub] at hmul
  have h2 := add_lt_add_right hmul (c * a)
  rw [zero_add, sub_add_cancel] at h2
  exact h2

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : (0 : F) < c) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

/-- Elementary square-completion inequality: `x^2 >= 2 c x - c^2`. -/
theorem sq_ge_linear (x c : F) : (c + c) * x - c * c ≤ x * x := by
  have h : (0 : F) ≤ (x - c) * (x - c) := sq_nonneg (x - c)
  have hexp : (x - c) * (x - c) = x * x - ((c + c) * x - c * c) := by
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [neg_add, neg_neg, right_distrib, neg_add, mul_comm c x]
    rw [add_assoc (x * x), ← add_assoc (-(x * c)) (-(x * c)) (c * c), neg_add, neg_neg]
  rw [hexp] at h
  exact le_of_sub_nonneg h

/-- Natural-number embedding into an ordered field. -/
def ofNatF : Nat → F
  | 0 => 0
  | n + 1 => ofNatF n + 1

theorem ofNatF_zero : ofNatF (F := F) 0 = 0 := rfl
theorem ofNatF_succ (n : Nat) : ofNatF (F := F) (n + 1) = ofNatF n + 1 := rfl

theorem ofNatF_nonneg (n : Nat) : (0 : F) ≤ ofNatF n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [ofNatF_succ]
    have h1 := add_le_add ih (le_of_lt (zero_lt_one (F := F)))
    rw [add_zero] at h1
    exact h1

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : (0 : F) < ofNatF (F := F) n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    rw [ofNatF_succ]
    exact lt_of_le_of_lt (ofNatF_nonneg k) (by
      have h := add_lt_add_left (zero_lt_one (F := F)) (ofNatF (F := F) k)
      rw [add_zero] at h
      exact h)

theorem ofNatF_add (m n : Nat) : ofNatF (F := F) (m + n) = ofNatF m + ofNatF n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatF_zero, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNatF_succ, ofNatF_succ, ih, add_assoc]

theorem ofNatF_mul (m n : Nat) : ofNatF (F := F) (m * n) = ofNatF m * ofNatF n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatF_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ofNatF_succ, ih, left_distrib, mul_one]

/-- List sum in an ordered field. -/
def sumList : List F → F
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_nil : sumList (F := F) [] = 0 := rfl
theorem sumList_cons (x : F) (xs : List F) : sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_nonneg {xs : List F} (h : ∀ x ∈ xs, (0 : F) ≤ x) : (0 : F) ≤ sumList xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons y ys ih =>
    rw [sumList_cons]
    have hy : (0 : F) ≤ y := h y (by simp)
    have hys : (0 : F) ≤ sumList ys := ih (fun z hz => h z (by simp [hz]))
    have hadd := add_le_add hy hys
    rw [add_zero] at hadd
    exact hadd

theorem sumList_map_mul_left (c : F) (xs : List F) :
    sumList (xs.map (c * ·)) = c * sumList xs := by
  induction xs with
  | nil => simp [sumList, mul_zero]
  | cons y ys ih => simp [sumList, ih, left_distrib]

end OrderedField

/-- Exact rational numbers represented as reduced-free integer pairs `(num, den)` with `den > 0`.
    Used for certified exact arithmetic inequalities in Lean 4 without Mathlib. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace Q

def mk' (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q :=
  ⟨n, d, hd⟩

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩

/-- Normalization by gcd for fast exact arithmetic on multi-term rational sums. -/
def norm (q : Q) : Q :=
  let g := Nat.gcd q.num.natAbs q.den
  if hg : 0 < g then
    ⟨q.num / Int.ofNat g, q.den / g, Nat.div_pos (Nat.le_of_dvd q.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else q

def add (a b : Q) : Q :=
  norm ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
        Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  norm ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : Q) : Q :=
  if h : a.num > 0 then
    ⟨Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else if h2 : a.num < 0 then
    ⟨-Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

def div (a b : Q) : Q := mul a (inv b)

def eqv (a b : Q) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def le (a b : Q) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def lt (a b : Q) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩
instance : OfNat Q n := ⟨ofNat n⟩

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den))

instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))

instance (a b : Q) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den))

/-- Raw (unnormalized) equality is preserved by `norm`. -/
theorem norm_eqv (q : Q) : eqv (norm q) q := by
  unfold norm eqv
  dsimp only
  split
  case isTrue hg =>
    dsimp only
    let g := Nat.gcd q.num.natAbs q.den
    have hd1 : (Int.ofNat g) ∣ q.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : g ∣ q.den := Nat.gcd_dvd_right _ _
    have hq1 : q.num / Int.ofNat g * Int.ofNat g = q.num := Int.ediv_mul_cancel hd1
    have hq2 : q.den / g * g = q.den := Nat.div_mul_cancel hd2
    have hmul : q.num / Int.ofNat g * Int.ofNat q.den * Int.ofNat g
              = q.num * Int.ofNat (q.den / g) * Int.ofNat g := by
      calc q.num / Int.ofNat g * Int.ofNat q.den * Int.ofNat g
          = (q.num / Int.ofNat g * Int.ofNat g) * Int.ofNat q.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den), ← Int.mul_assoc]
        _ = q.num * Int.ofNat q.den := by rw [hq1]
        _ = q.num * Int.ofNat (q.den / g * g) := by rw [hq2]
        _ = q.num * (Int.ofNat (q.den / g) * Int.ofNat g) := by rfl
        _ = q.num * Int.ofNat (q.den / g) * Int.ofNat g := by rw [← Int.mul_assoc]
    have hg0 : (Int.ofNat g : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg)
    exact Int.eq_of_mul_eq_mul_right hg0 hmul
  case isFalse _ => rfl

end Q

end ERHCriticalLine
