/-!
# Exact Ordered Field Infrastructure & Rationals (`Q`)

Self-contained ordered field typeclass `OrderedField K`, exact rational field `Q`
(constructed as a quotient of `Int × { d : Nat // 0 < d }`), canonical embedding
`ofNat` / `ofInt` into any ordered field `K`, and finite-sum algebra (`fsum`).

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace AntisymLoccFidelityGap

/-- Lightweight ordered field typeclass (covers `Q`, `ℝ`, etc. with zero external dependencies). -/
class OrderedField (K : Type) extends Add K, Sub K, Neg K, Mul K, Div K, LE K, LT K where
  zero : K
  one : K
  inv : K → K
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, zero + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, one * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : K, a ≠ zero → a * inv a = one
  div_eq_mul_inv : ∀ a b : K, a / b = a * inv b
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : K} (c : K), a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : K}, zero ≤ a → zero ≤ b → zero ≤ a * b

instance {K : Type} [OrderedField K] : OfNat K 0 := ⟨OrderedField.zero⟩
instance {K : Type} [OrderedField K] : OfNat K 1 := ⟨OrderedField.one⟩
instance {K : Type} [OrderedField K] : Std.Associative (α := K) (· + ·) := ⟨OrderedField.add_assoc⟩
instance {K : Type} [OrderedField K] : Std.Commutative (α := K) (· + ·) := ⟨OrderedField.add_comm⟩
instance {K : Type} [OrderedField K] : Std.Associative (α := K) (· * ·) := ⟨OrderedField.mul_assoc⟩
instance {K : Type} [OrderedField K] : Std.Commutative (α := K) (· * ·) := ⟨OrderedField.mul_comm⟩

namespace OrderedField

variable {K : Type} [OrderedField K]

theorem zero_eq : (zero : K) = 0 := rfl
theorem one_eq : (one : K) = 1 := rfl

theorem add_zero (a : K) : a + 0 = a := by
  change a + zero = a; rw [add_comm, zero_add]

theorem zero_add' (a : K) : (0 : K) + a = a := zero_add a

theorem neg_add_cancel (a : K) : -a + a = 0 := by
  change -a + a = zero; rw [add_comm, add_neg_cancel]

theorem add_neg_cancel' (a : K) : a + (-a) = 0 := add_neg_cancel a

theorem mul_one (a : K) : a * 1 = a := by
  change a * one = a; rw [mul_comm, one_mul]

theorem one_mul' (a : K) : (1 : K) * a = a := one_mul a

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (-c + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (c := a)
  rw [add_neg_cancel', h]

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg_cancel', add_zero, add_neg_cancel']

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_neg_cancel', zero_mul]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel']

theorem sub_zero (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add']

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel', add_zero]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * inv a = 1 :=
  mul_inv_cancel a ha

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel' ha

theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv]; exact mul_inv_cancel' ha

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel' hb, mul_one]

theorem mul_div_assoc (a b c : K) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem div_mul_eq_mul_div (a b c : K) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]

theorem add_div (a b c : K) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem sub_div (a b c : K) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem zero_div (a : K) : (0 : K) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem div_one (a : K) : a / 1 = a := by
  have h1 : inv (1 : K) = 1 := by
    have := mul_inv_cancel' (K := K) (a := 1) zero_ne_one.symm
    rwa [one_mul'] at this
  rw [div_eq_mul_inv, h1, mul_one]

theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : inv a * (a * b) = inv a * 0 := congrArg (inv a * ·) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul', mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  fun h => by rcases mul_eq_zero_iff.mp h with rfl | rfl <;> contradiction

theorem div_mul_div (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h1 : ((a / b) * (c / d)) * (b * d) = a * c := by
    rw [mul_assoc (a / b), ← mul_assoc (c / d) b d, mul_comm (c / d) b,
        mul_assoc b (c / d) d, div_mul_cancel hd, ← mul_assoc, div_mul_cancel hb]
  calc (a / b) * (c / d) = (((a / b) * (c / d)) * (b * d)) / (b * d) := (mul_div_cancel hbd).symm
    _ = (a * c) / (b * d) := by rw [h1]

theorem div_div (a b c : K) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  have h1 : ((a / b) / c) * (b * c) = a := by
    rw [mul_comm b c, ← mul_assoc, div_mul_cancel hc, div_mul_cancel hb]
  calc (a / b) / c = (((a / b) / c) * (b * c)) / (b * c) := (mul_div_cancel hbc).symm
    _ = a / (b * c) := by rw [h1]

theorem div_add_div (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h1 : (a / b + c / d) * (b * d) = a * d + c * b := by
    rw [right_distrib, ← mul_assoc (a / b) b d, div_mul_cancel hb,
        mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel hd]
  calc a / b + c / d = ((a / b + c / d) * (b * d)) / (b * d) := (mul_div_cancel hbd).symm
    _ = (a * d + c * b) / (b * d) := by rw [h1]

theorem div_sub_div (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h1 : (a / b - c / d) * (b * d) = a * d - c * b := by
    rw [sub_mul, ← mul_assoc (a / b) b d, div_mul_cancel hb,
        mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel hd]
  calc a / b - c / d = ((a / b - c / d) * (b * d)) / (b * d) := (mul_div_cancel hbd).symm
    _ = (a * d - c * b) / (b * d) := by rw [h1]

theorem div_eq_div_iff {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (· * (b * d)) h
    rw [← mul_assoc, div_mul_cancel hb, mul_comm b d, ← mul_assoc, div_mul_cancel hd] at h1
    exact h1
  · intro h
    have h1 : a / b - c / d = 0 := by rw [div_sub_div a b c d hb hd, h, sub_self, zero_div]
    have h2 := congrArg (· + c / d) h1
    rwa [sub_add_cancel, zero_add'] at h2

/-! ### Order lemmas -/

theorem lt_irrefl (a : K) : ¬ a < a := by
  intro h; exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := ((lt_iff_le_not_le a b).mp h).1

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl a h

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  exact ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem lt_of_lt_of_le {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at hab ⊢
  exact ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem lt_trans {a b c : K} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt (le_of_lt hab) hbc

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a := ((lt_iff_le_not_le a b).mp h).2

theorem lt_of_not_le {a b : K} (h : ¬ b ≤ a) : a < b := by
  rw [lt_iff_le_not_le]
  rcases le_total a b with hab | hba
  · exact ⟨hab, h⟩
  · exact False.elim (h hba)

theorem add_le_add_right {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left c h

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add_left {a b : K} (c : K) (h : a < b) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left c h.1, fun hle => h.2 ?_⟩
  have h1 := add_le_add_left (-c) hle
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add', zero_add'] at h1

theorem add_lt_add_right {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left c h

theorem sub_nonneg {a b : K} : (0 : K) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right b h
    rwa [zero_add', sub_add_cancel] at h1
  · intro h
    have h1 := add_le_add_right (-b) h
    rwa [add_neg_cancel', ← sub_eq_add_neg] at h1

theorem sub_pos {a b : K} : (0 : K) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right b h
    rwa [zero_add', sub_add_cancel] at h1
  · intro h
    have h1 := add_lt_add_right (-b) h
    rwa [add_neg_cancel', ← sub_eq_add_neg] at h1

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ 0) : (0 : K) ≤ -a := by
  have := sub_nonneg.mpr h; rwa [zero_sub] at this

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := sub_nonneg.mpr h
  have h2 : (-a) - (-b) = b - a := by rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  exact sub_nonneg.mp (h2.symm ▸ h1)

theorem sq_nonneg (a : K) : (0 : K) ≤ a * a := by
  rcases le_total (0 : K) a with h | h
  · exact mul_nonneg h h
  · have hn : (0 : K) ≤ -a := neg_nonneg_of_nonpos h
    have := mul_nonneg hn hn
    rwa [neg_mul_neg] at this

theorem zero_lt_one : (0 : K) < 1 := by
  have hle : (0 : K) ≤ 1 := by
    have := sq_nonneg (1 : K); rwa [one_mul'] at this
  rw [lt_iff_le_not_le]
  exact ⟨hle, fun hge => zero_ne_one (le_antisymm hle hge)⟩

theorem zero_le_one : (0 : K) ≤ 1 := le_of_lt zero_lt_one

theorem mul_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), fun hle => ?_⟩
  have h0 : a * b = 0 := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  exact mul_ne_zero (ne_of_gt ha) (ne_of_gt hb) h0

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : c * a ≤ c * b := by
  have h1 : (0 : K) ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [mul_sub] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : (0 : K) < c) : c * a < c * b := by
  have h1 : (0 : K) < c * (b - a) := mul_pos hc (sub_pos.mpr h)
  rw [mul_sub] at h1
  exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : (0 : K) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : K} (ha : (0 : K) < a) : (0 : K) < inv a := by
  apply lt_of_not_le
  intro hle
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [mul_inv_cancel' (ne_of_gt ha), mul_zero] at h1
  exact not_le_of_lt zero_lt_one h1

theorem div_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) : (0 : K) ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a / b := by
  rw [div_eq_mul_inv]; exact mul_pos ha (inv_pos hb)

theorem div_le_iff {a b c : K} (hb : (0 : K) < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_cancel (ne_of_gt hb)] at h1

theorem le_div_iff {a b c : K} (hc : (0 : K) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel (ne_of_gt hc)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_cancel (ne_of_gt hc)] at h1

theorem div_lt_iff {a b c : K} (hb : (0 : K) < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_cancel (ne_of_gt hb)] at h1

theorem lt_div_iff {a b c : K} (hc : (0 : K) < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rwa [div_mul_cancel (ne_of_gt hc)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rwa [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_cancel (ne_of_gt hc)] at h1

theorem div_le_div_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : (0 : K) < c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem div_le_div_of_nonneg_left {a b c : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : (0 : K) < c := lt_of_lt_of_le hb hbc
  rw [div_le_iff hc, div_mul_eq_mul_div, le_div_iff hb]
  exact mul_le_mul_of_nonneg_left hbc ha

/-! ### Canonical embedding of `Nat` and `Int` into any `OrderedField K` -/

def ofNat (K : Type) [OrderedField K] : Nat → K
  | 0 => 0
  | n + 1 => ofNat K n + 1

def ofInt (K : Type) [OrderedField K] : Int → K
  | Int.ofNat n => ofNat K n
  | Int.negSucc n => -(ofNat K (n + 1))

theorem ofNat_zero : ofNat K 0 = 0 := rfl
theorem ofNat_one : ofNat K 1 = 1 := by simp [ofNat, zero_add']

theorem ofNat_add (m n : Nat) : ofNat K (m + n) = ofNat K m + ofNat K n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, ofNat, ih, ofNat, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat K (m * n) = ofNat K m * ofNat K n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, left_distrib, mul_one]

theorem ofNat_nonneg (n : Nat) : (0 : K) ≤ ofNat K n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [ofNat]
    have := add_le_add ih zero_le_one
    rwa [add_zero] at this

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNat K n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ofNat]
    have h1 := add_lt_add_left (ofNat K n) zero_lt_one
    rw [add_zero] at h1
    exact lt_of_le_of_lt (ofNat_nonneg n) h1

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat K n ≠ 0 :=
  ne_of_gt (ofNat_pos hn)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat K m ≤ ofNat K n := by
  have hk : n = m + (n - m) := by omega
  rw [hk, ofNat_add]
  have := add_le_add_left (ofNat K m) (ofNat_nonneg (K := K) (n - m))
  rwa [add_zero] at this

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat K m < ofNat K n := by
  have hk : n = m + (n - m) := by omega
  rw [hk, ofNat_add]
  have := add_lt_add_left (ofNat K m) (ofNat_pos (K := K) (by omega : 0 < n - m))
  rwa [add_zero] at this

theorem ofNat_sub {m n : Nat} (h : n ≤ m) : ofNat K (m - n) = ofNat K m - ofNat K n := by
  have hk : m = (m - n) + n := by omega
  conv => rhs; rw [hk, ofNat_add, add_sub_cancel]

/-! ### Finite sums over `Fin n` -/

def fsum {K : Type} [OrderedField K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsum_zero (n : Nat) : fsum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fsum, ih, add_zero]

theorem fsum_add (n : Nat) (f g : Fin n → K) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp [fsum, add_zero]
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    rw [add_assoc, ← add_assoc (fsum n (fun i => g i.castSucc)),
        add_comm (fsum n (fun i => g i.castSucc)) (f (Fin.last n)),
        add_assoc (f (Fin.last n)), ← add_assoc]

theorem fsum_sub (n : Nat) (f g : Fin n → K) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp [fsum, sub_self]
  | succ n ih =>
    simp only [fsum]
    rw [ih, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (-fsum n (fun i => g i.castSucc)),
        add_comm (-fsum n (fun i => g i.castSucc)) (f (Fin.last n)),
        add_assoc (f (Fin.last n)), ← add_assoc]

theorem fsum_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp [fsum, mul_zero]
  | succ n ih => simp only [fsum]; rw [ih, left_distrib]

theorem fsum_mul_right (n : Nat) (f : Fin n → K) (c : K) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => simp [fsum, zero_mul]
  | succ n ih => simp only [fsum]; rw [ih, right_distrib]

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem fsum_le_fsum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    fsum n f ≤ fsum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [fsum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem fsum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ fsum n f := by
  rw [← fsum_zero (K := K) n]
  exact fsum_le_fsum h

theorem fsum_const (n : Nat) (c : K) : fsum n (fun _ => c) = ofNat K n * c := by
  induction n with
  | zero => simp [fsum, ofNat, zero_mul]
  | succ n ih => simp only [fsum, ofNat]; rw [ih, right_distrib, one_mul']

theorem exists_le_of_fsum_le {n : Nat} {w f : Fin n → K} {c : K}
    (hw : ∀ i, (0 : K) ≤ w i) (hw_sum : fsum n w = 1) (hsum : c ≤ fsum n (fun i => w i * f i)) :
    ∃ i : Fin n, c ≤ f i := by
  apply Classical.byContradiction
  intro hnot
  have hlt : ∀ i : Fin n, f i < c := fun i => lt_of_not_le (fun hle => hnot ⟨i, hle⟩)
  have hex_pos : ∃ i : Fin n, (0 : K) < w i := by
    apply Classical.byContradiction
    intro hno
    have hzero : ∀ i : Fin n, w i = 0 := fun i => by
      have hnot_lt : ¬ (0 : K) < w i := fun hp => hno ⟨i, hp⟩
      have hle0 : w i ≤ 0 := by
        apply Classical.byContradiction
        intro hnotle
        exact hnot_lt (lt_of_not_le hnotle)
      exact le_antisymm hle0 (hw i)
    have h0 : fsum n w = 0 := by rw [fsum_congr hzero, fsum_zero]
    rw [hw_sum] at h0
    exact zero_ne_one h0.symm
  have hstrict : ∀ (m : Nat) (u g : Fin m → K),
      (∀ i, (0 : K) ≤ u i) → (∀ i, g i < c) → (∃ i, (0 : K) < u i) →
      fsum m (fun i => u i * g i) < fsum m (fun i => u i * c) := by
    intro m; induction m with
    | zero => intro u g _ _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m ih =>
      intro u g hu hg ⟨i0, hi0⟩
      simp only [fsum]
      by_cases hlast : i0 = Fin.last m
      · subst hlast
        have hle1 : fsum m (fun i => u i.castSucc * g i.castSucc) ≤ fsum m (fun i => u i.castSucc * c) :=
          fsum_le_fsum (fun i => mul_le_mul_of_nonneg_left (le_of_lt (hg i.castSucc)) (hu i.castSucc))
        have hlt2 : u (Fin.last m) * g (Fin.last m) < u (Fin.last m) * c :=
          mul_lt_mul_of_pos_left (hg (Fin.last m)) hi0
        exact lt_of_le_of_lt (add_le_add_right _ hle1) (add_lt_add_left _ hlt2)
      · have hex' : ∃ j : Fin m, (0 : K) < u j.castSucc := by
          refine ⟨⟨i0.val, ?_⟩, ?_⟩
          · have : i0.val ≠ m := fun heq => hlast (Fin.ext heq)
            omega
          · simpa using hi0
        have hlt1 := ih (fun i => u i.castSucc) (fun i => g i.castSucc)
          (fun i => hu i.castSucc) (fun i => hg i.castSucc) hex'
        have hle2 : u (Fin.last m) * g (Fin.last m) ≤ u (Fin.last m) * c :=
          mul_le_mul_of_nonneg_left (le_of_lt (hg (Fin.last m))) (hu (Fin.last m))
        exact lt_of_lt_of_le (add_lt_add_right _ hlt1) (add_le_add_left _ hle2)
  have hlt_sum := hstrict n w f hw hlt hex_pos
  rw [fsum_mul_right, hw_sum, one_mul'] at hlt_sum
  exact not_le_of_lt hlt_sum hsum

end OrderedField

/-! ### Concrete exact rational field `Q` as a witness of `OrderedField` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QRaw) : QEquiv a a := rfl
theorem qEquiv_symm {a b : QRaw} (h : QEquiv a b) : QEquiv b a := Eq.symm h
theorem qEquiv_trans {a b c : QRaw} (h1 : QEquiv a b) (h2 : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have hbd : 0 < b.den := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance qSetoid : Setoid QRaw where
  r := QEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩

def zero : Q := mk 0 1 (by omega)
def one : Q := mk 1 1 (by omega)

def rawAdd (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawNeg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def rawMul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawInv (a : QRaw) : QRaw :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h' : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by omega⟩

theorem rawAdd_congr {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (rawAdd a1 b1) (rawAdd a2 b2) := by
  unfold QEquiv rawAdd at *
  simp only [Int.natCast_mul]
  calc (a1.num * ↑b1.den + b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) + (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) + (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
          rw [ha, hb]
    _ = (a2.num * ↑b2.den + b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem rawNeg_congr {a1 a2 : QRaw} (ha : QEquiv a1 a2) : QEquiv (rawNeg a1) (rawNeg a2) := by
  unfold QEquiv rawNeg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem rawMul_congr {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (rawMul a1 b1) (rawMul a2 b2) := by
  unfold QEquiv rawMul at *
  simp only [Int.natCast_mul]
  calc (a1.num * b1.num) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by ac_rfl
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (↑a1.den * ↑b1.den) := by ac_rfl

theorem int_pos_of_nat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

theorem rawInv_congr {a1 a2 : QRaw} (ha : QEquiv a1 a2) : QEquiv (rawInv a1) (rawInv a2) := by
  unfold QEquiv rawInv at *
  have hd1 : (0 : Int) < a1.den := int_pos_of_nat_pos a1.den_pos
  have hd2 : (0 : Int) < a2.den := int_pos_of_nat_pos a2.den_pos
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have hpos : a1.num * ↑a2.den > 0 := Int.mul_pos h1 hd2
      rw [ha] at hpos
      exact Int.pos_of_mul_pos_left hpos hd1
    simp only [h1, h2, ↓reduceDIte]
    have ha1 : (a1.num.natAbs : Int) = a1.num := Int.natAbs_of_nonneg (by omega)
    have ha2 : (a2.num.natAbs : Int) = a2.num := Int.natAbs_of_nonneg (by omega)
    rw [ha1, ha2, Int.mul_comm, ← ha, Int.mul_comm]
  · by_cases h1' : a1.num < 0
    · have h2 : ¬ a2.num > 0 := by
        intro hp
        have : a2.num * ↑a1.den > 0 := Int.mul_pos hp hd1
        have : a1.num * ↑a2.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        omega
      have h2' : a2.num < 0 := by
        have hneg0 : a1.num * ↑a2.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        rw [ha] at hneg0
        have hneg : (-a2.num) * ↑a1.den > 0 := by rw [Int.neg_mul]; omega
        have := Int.pos_of_mul_pos_left hneg hd1
        omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      have ha1 : (a1.num.natAbs : Int) = -a1.num := Int.ofNat_natAbs_of_nonpos (by omega)
      have ha2 : (a2.num.natAbs : Int) = -a2.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [ha1, ha2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm, ← ha, Int.mul_comm]
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
      have h2 : ¬ a2.num > 0 := by omega
      have h2' : ¬ a2.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (rawAdd a b))
  (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_congr ha hb))

def neg : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (rawNeg a))
  (fun _ _ ha => Quotient.sound (rawNeg_congr ha))

def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (rawMul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (rawMul_congr ha hb))

def inv : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (rawInv a))
  (fun _ _ ha => Quotient.sound (rawInv_congr ha))

def rawLe (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem rawLe_congr {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    rawLe a1 b1 ↔ rawLe a2 b2 := by
  unfold rawLe QEquiv at *
  have hd1 : (0 : Int) < a1.den := int_pos_of_nat_pos a1.den_pos
  have hd2 : (0 : Int) < a2.den := int_pos_of_nat_pos a2.den_pos
  have hb1 : (0 : Int) < b1.den := int_pos_of_nat_pos b1.den_pos
  have hb2 : (0 : Int) < b2.den := int_pos_of_nat_pos b2.den_pos
  constructor
  · intro h
    have hpos : (0 : Int) ≤ ↑a2.den * ↑b2.den := Int.le_of_lt (Int.mul_pos hd2 hb2)
    have hmul := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by
      calc (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den)
          = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by ac_rfl
        _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
        _ = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by ac_rfl
    have hR : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
      calc (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
          = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by ac_rfl
        _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
        _ = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by ac_rfl
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd1 hb1)
  · intro h
    have hpos : (0 : Int) ≤ ↑a1.den * ↑b1.den := Int.le_of_lt (Int.mul_pos hd1 hb1)
    have hmul := Int.mul_le_mul_of_nonneg_right h hpos
    have hL : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) = (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) := by
      calc (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den)
          = (a2.num * ↑a1.den) * (↑b2.den * ↑b1.den) := by ac_rfl
        _ = (a1.num * ↑a2.den) * (↑b2.den * ↑b1.den) := by rw [ha]
        _ = (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) := by ac_rfl
    have hR : (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) = (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) := by
      calc (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den)
          = (b2.num * ↑b1.den) * (↑a2.den * ↑a1.den) := by ac_rfl
        _ = (b1.num * ↑b2.den) * (↑a2.den * ↑a1.den) := by rw [hb]
        _ = (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) := by ac_rfl
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd2 hb2)

def le : Q → Q → Prop := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => propext (rawLe_congr ha hb))
def lt (a b : Q) : Prop := le a b ∧ ¬ le b a

instance : OrderedField Q where
  add := add
  sub := fun a b => add a (neg b)
  neg := neg
  mul := mul
  div := fun a b => mul a (inv b)
  le := le
  lt := lt
  zero := zero
  one := one
  inv := inv
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawAdd; simp only [Int.natCast_mul]
    rw [Int.add_comm]; congr 1 <;> ac_rfl
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawAdd
    simp only [Int.natCast_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawAdd; simp
  add_neg_cancel := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawAdd rawNeg; simp [Int.neg_mul, Int.add_right_neg]
  sub_eq_add_neg := fun _ _ => rfl
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawMul; simp only [Int.natCast_mul]; ac_rfl
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawMul; simp only [Int.natCast_mul]; ac_rfl
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawMul; simp
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawAdd rawMul; simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => Quotient.sound <| by
    change QEquiv _ _; unfold QEquiv rawMul rawInv
    have hnz : x.num ≠ 0 := fun h0 => hx (Quotient.sound (by change QEquiv _ _; unfold QEquiv; simp [h0]))
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte, Int.natCast_mul]
      rw [Int.natAbs_of_nonneg (by omega)]
      simp only [Int.natCast_one, Int.one_mul, Int.mul_one]
      ac_rfl
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte, Int.natCast_mul]
      rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      simp only [Int.natCast_one, Int.one_mul, Int.mul_one, Int.mul_neg]
      rw [Int.mul_comm]) ha
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := fun h => by
    have hq : QEquiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    unfold QEquiv at hq; simp at hq
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl _
  le_trans := fun {a b c} => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLe x y at h1; change rawLe y z at h2; change rawLe x z
    unfold rawLe at *
    have hmul : (x.num * ↑y.den) * ↑z.den ≤ (z.num * ↑y.den) * ↑x.den := by
      calc (x.num * ↑y.den) * ↑z.den
          ≤ (y.num * ↑x.den) * ↑z.den := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg z.den)
        _ = (y.num * ↑z.den) * ↑x.den := by ac_rfl
        _ ≤ (z.num * ↑y.den) * ↑x.den := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg x.den)
    have hL : (x.num * ↑y.den) * ↑z.den = (x.num * ↑z.den) * ↑y.den := by ac_rfl
    have hR : (z.num * ↑y.den) * ↑x.den = (z.num * ↑x.den) * ↑y.den := by ac_rfl
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul (int_pos_of_nat_pos y.den_pos)
  le_antisymm := fun {a b} => Quotient.inductionOn₂ a b fun x y h1 h2 =>
    Quotient.sound (Int.le_antisymm h1 h2)
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun {a b} c => Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLe x y at h; change rawLe (rawAdd z x) (rawAdd z y)
    unfold rawLe rawAdd at *
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul]
    have hL : z.num * ↑x.den * (↑z.den * ↑y.den) = z.num * ↑y.den * (↑z.den * ↑x.den) := by ac_rfl
    rw [hL]
    apply Int.add_le_add_left
    have hpos : (0 : Int) ≤ ↑z.den * ↑z.den := Int.mul_nonneg (Int.natCast_nonneg z.den) (Int.natCast_nonneg z.den)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have h1 : x.num * ↑z.den * (↑z.den * ↑y.den) = x.num * ↑y.den * (↑z.den * ↑z.den) := by ac_rfl
    have h2 : y.num * ↑z.den * (↑z.den * ↑x.den) = y.num * ↑x.den * (↑z.den * ↑z.den) := by ac_rfl
    rwa [h1, h2]
  mul_nonneg := fun {a b} => Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLe ⟨0, 1, by omega⟩ x at hx
    change rawLe ⟨0, 1, by omega⟩ y at hy
    change rawLe ⟨0, 1, by omega⟩ (rawMul x y)
    unfold rawLe rawMul at *
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.natCast_mul] at hx hy ⊢
    exact Int.mul_nonneg hx hy

end Q


section ExtraOrderedField

variable {K : Type} [OrderedField K]
open OrderedField

theorem one_ne_zero : (1 : K) ≠ 0 := fun h => OrderedField.zero_ne_one h.symm

theorem ofInt_zero : ofInt K 0 = 0 := by simp [ofInt, ofNat]
theorem ofInt_one : ofInt K 1 = 1 := by simp [ofInt, ofNat, zero_add']

theorem ofInt_neg (z : Int) : ofInt K (-z) = -(ofInt K z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => simp [ofInt, ofNat, neg_zero]
      | succ m =>
          change ofInt K (Int.negSucc m) = -(ofNat K (m + 1))
          rfl
  | negSucc m =>
      change ofNat K (m + 1) = -(-(ofNat K (m + 1)))
      exact (neg_neg _).symm

theorem ofInt_ofNat (n : Nat) : ofInt K (n : Int) = ofNat K n := rfl
theorem ofInt_ofNat' (n : Nat) : ofInt K (Int.ofNat n) = ofNat K n := rfl

theorem ofInt_add (a b : Int) : ofInt K (a + b) = ofInt K a + ofInt K b := by
  have hsub : ∀ m n : Nat, ofInt K ((m : Int) - (n : Int)) = ofNat K m - ofNat K n := by
    intro m n
    by_cases h : n ≤ m
    · have heq : ((m : Int) - (n : Int)) = ((m - n : Nat) : Int) := by omega
      rw [heq, ofInt_ofNat, ofNat_sub h]
    · have heq : ((m : Int) - (n : Int)) = -((n - m : Nat) : Int) := by omega
      rw [heq, ofInt_neg, ofInt_ofNat, ofNat_sub (by omega : m ≤ n),
          sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change ofNat K (m + n) = ofNat K m + ofNat K n
          exact ofNat_add m n
      | negSucc n =>
          have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
            change (m : Int) + (-((n + 1 : Nat) : Int)) = _; omega
          rw [heq, hsub m (n + 1), sub_eq_add_neg]; rfl
  | negSucc m =>
      cases b with
      | ofNat n =>
          have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
            change (-((m + 1 : Nat) : Int)) + (n : Int) = _; omega
          rw [heq, hsub n (m + 1), sub_eq_add_neg, add_comm]; rfl
      | negSucc n =>
          have heq : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : Nat) : Int) := by
            change (-((m + 1 : Nat) : Int)) + (-((n + 1 : Nat) : Int)) = _; omega
          rw [heq, ofInt_neg, ofInt_ofNat, ofNat_add, neg_add]; rfl

theorem ofInt_sub (a b : Int) : ofInt K (a - b) = ofInt K a - ofInt K b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt K (a * b) = ofInt K a * ofInt K b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change ofNat K (m * n) = ofNat K m * ofNat K n
          exact ofNat_mul m n
      | negSucc n =>
          have heq : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
            change (m : Int) * (-((n + 1 : Nat) : Int)) = -(((m * (n + 1) : Nat) : Int))
            rw [Int.mul_neg, Int.natCast_mul]
          rw [heq, ofInt_neg, ofInt_ofNat', ofNat_mul]
          change -(ofNat K m * ofNat K (n + 1)) = ofNat K m * -(ofNat K (n + 1))
          exact (mul_neg ..).symm
  | negSucc m =>
      cases b with
      | ofNat n =>
          have heq : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
            change (-((m + 1 : Nat) : Int)) * (n : Int) = -((((m + 1) * n : Nat) : Int))
            rw [Int.neg_mul, Int.natCast_mul]
          rw [heq, ofInt_neg, ofInt_ofNat', ofNat_mul]
          change -(ofNat K (m + 1) * ofNat K n) = -(ofNat K (m + 1)) * ofNat K n
          exact (neg_mul ..).symm
      | negSucc n =>
          have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
            change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
            rw [Int.neg_mul_neg, Int.natCast_mul]
          rw [heq, ofInt_ofNat', ofNat_mul]
          change ofNat K (m + 1) * ofNat K (n + 1) = -(ofNat K (m + 1)) * -(ofNat K (n + 1))
          exact (neg_mul_neg ..).symm

/-- Finite-sum Cauchy–Schwarz over any `OrderedField K`:
    `(∑ a_i b_i)² ≤ (∑ a_i²) (∑ b_i²)`. -/
theorem fsum_cauchy_schwarz {n : Nat} (a b : Fin n → K) :
    fsum n (fun i => a i * b i) * fsum n (fun i => a i * b i) ≤
      fsum n (fun i => a i * a i) * fsum n (fun i => b i * b i) := by
  let A := fsum n (fun i => a i * a i)
  let B := fsum n (fun i => b i * b i)
  let C := fsum n (fun i => a i * b i)
  have hA : (0 : K) ≤ A := fsum_nonneg (fun i => sq_nonneg (a i))
  by_cases hA0 : A = 0
  · have ha0 : ∀ i : Fin n, a i = 0 := by
      intro i
      by_cases hi : a i = 0
      · exact hi
      · have hpos : (0 : K) < a i * a i := by
          rcases le_total (0 : K) (a i) with h | h
          · have hlt : (0 : K) < a i := by
              rw [lt_iff_le_not_le]; exact ⟨h, fun hle => hi (le_antisymm hle h)⟩
            exact mul_pos hlt hlt
          · have hlt : (0 : K) < -(a i) := by
              have hne : -(a i) ≠ 0 := fun hz => hi (by have := congrArg (fun x => -x) hz; rwa [neg_neg, neg_zero] at this)
              have hge : (0 : K) ≤ -(a i) := by
                have := neg_le_neg h; rwa [neg_zero] at this
              rw [lt_iff_le_not_le]; exact ⟨hge, fun hle => hne (le_antisymm hle hge)⟩
            rw [← neg_mul_neg]; exact mul_pos hlt hlt
        have hle : a i * a i ≤ A := by
          have hle_sum : ∀ (m : Nat) (f : Fin m → K) (j : Fin m), (∀ k, (0 : K) ≤ f k) → f j ≤ fsum m f := by
            intro m f j hf
            induction m with
            | zero => exact Fin.elim0 j
            | succ k ih =>
                simp only [fsum]
                by_cases hj : j.val < k
                · let j' : Fin k := ⟨j.val, hj⟩
                  have hjeq : j = j'.castSucc := Fin.ext rfl
                  rw [hjeq]
                  have h1 := ih (fun x => f x.castSucc) j' (fun x => hf x.castSucc)
                  have h2 := add_le_add h1 (hf (Fin.last k))
                  rwa [add_zero] at h2
                · have hjeq : j = Fin.last k := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
                  rw [hjeq]
                  have h1 := fsum_nonneg (fun x : Fin k => hf x.castSucc)
                  have h2 := add_le_add h1 (le_refl (f (Fin.last k)))
                  rwa [zero_add'] at h2
          exact hle_sum n (fun k => a k * a k) i (fun k => sq_nonneg (a k))
        rw [hA0] at hle
        exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
    have hC0 : C = 0 := by
      dsimp only [C]
      rw [fsum_congr (g := fun _ => (0 : K)) (fun i => by rw [ha0 i, zero_mul]), fsum_zero]
    change C * C ≤ A * B; rw [hC0, hA0, zero_mul, zero_mul]; exact le_refl 0
  · have hA_pos : (0 : K) < A := by
      rw [lt_iff_le_not_le]; exact ⟨hA, fun hle => hA0 (le_antisymm hle hA)⟩
    have hnonneg : (0 : K) ≤ fsum n (fun i => (A * b i - C * a i) * (A * b i - C * a i)) :=
      fsum_nonneg (fun i => sq_nonneg _)
    have hexp : fsum n (fun i => (A * b i - C * a i) * (A * b i - C * a i)) =
        A * (A * B - C * C) := by
      have hterm : ∀ i : Fin n, (A * b i - C * a i) * (A * b i - C * a i) =
          (A * A) * (b i * b i) + -(A * C) * (a i * b i) + -(A * C) * (a i * b i) + (C * C) * (a i * a i) := by
        intro i
        rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            neg_add, neg_neg, neg_mul]
        have h1 : A * b i * (A * b i) = A * A * (b i * b i) := by ac_rfl
        have h2 : A * b i * (C * a i) = A * C * (a i * b i) := by ac_rfl
        have h3 : C * a i * (A * b i) = A * C * (a i * b i) := by ac_rfl
        have h4 : C * a i * (C * a i) = C * C * (a i * a i) := by ac_rfl
        rw [h1, h2, h3, h4]; ac_rfl
      rw [fsum_congr hterm, fsum_add, fsum_add, fsum_add,
          fsum_mul_left, fsum_mul_left, fsum_mul_left]
      change A * A * B + -(A * C) * C + -(A * C) * C + C * C * A = A * (A * B - C * C)
      rw [mul_sub, sub_eq_add_neg, neg_mul]
      have h1 : A * (A * B) = A * A * B := (mul_assoc ..).symm
      have h2 : A * (C * C) = A * C * C := (mul_assoc ..).symm
      have h3 : C * C * A = A * C * C := by ac_rfl
      rw [h1, h2, h3]
      calc A * A * B + -(A * C * C) + -(A * C * C) + A * C * C
          = (A * A * B + -(A * C * C)) + (A * C * C + -(A * C * C)) := by ac_rfl
        _ = A * A * B + -(A * C * C) := by rw [add_neg_cancel', add_zero]
    rw [hexp] at hnonneg
    have hsub : (0 : K) ≤ A * B - C * C := by
      have h := mul_le_mul_of_nonneg_left hnonneg (le_of_lt (inv_pos hA_pos))
      rw [mul_zero, ← mul_assoc, inv_mul_cancel hA0, one_mul'] at h
      exact h
    exact sub_nonneg.mp hsub

end ExtraOrderedField


/-! ## Additional Ordered-Field Convenience Lemmas -/

section ExtraHelpers

open OrderedField

variable {K : Type} [OrderedField K]

theorem eq_div_iff {a b c : K} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h; rw [h, div_mul_cancel hc]
  · intro h; rw [← h, mul_div_cancel hc]

theorem div_eq_iff {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h; exact ((eq_div_iff hb).mp h.symm).symm
  · intro h; exact ((eq_div_iff hb).mpr h.symm).symm

theorem mul_lt_mul_right {a b c : K} (hc : 0 < c) : a * c < b * c ↔ a < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [OrderedField.mul_assoc, OrderedField.mul_assoc, show c * inv c = 1 from OrderedField.mul_inv_cancel c (ne_of_gt hc),
      mul_one, mul_one] at h1
    exact h1
  · intro h; exact mul_lt_mul_of_pos_right h hc

theorem mul_le_mul_right {a b c : K} (hc : 0 < c) : a * c ≤ b * c ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [OrderedField.mul_assoc, OrderedField.mul_assoc, show c * inv c = 1 from OrderedField.mul_inv_cancel c (ne_of_gt hc),
      mul_one, mul_one] at h1
    exact h1
  · intro h; exact mul_le_mul_of_nonneg_right h (le_of_lt hc)

theorem sub_le_sub_right {a b : K} (h : a ≤ b) (c : K) : a - c ≤ b - c := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
  exact add_le_add_right (-c) h

theorem le_of_add_le_add_right {a b c : K} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := add_le_add_right (-c) h
  rw [OrderedField.add_assoc, OrderedField.add_assoc, add_neg_cancel', add_zero, add_zero] at h1
  exact h1

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a + 0 ≤ a + b := OrderedField.add_le_add_left a hb
  rw [add_zero] at h1
  exact lt_of_lt_of_le ha h1

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [OrderedField.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem neg_lt_neg {a b : K} (h : a < b) : -b < -a := by
  have hpos : 0 < b - a := sub_pos.mpr h
  have heq : -a - -b = b - a := by
    simp only [OrderedField.sub_eq_add_neg, neg_neg]; ac_rfl
  exact sub_pos.mp (heq ▸ hpos)

theorem add_lt_add {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h1' : a + c < b + c := by
    rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
    exact OrderedField.add_lt_add_left c h1
  have h2' : b + c < b + d := OrderedField.add_lt_add_left b h2
  exact lt_trans h1' h2'


theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb
  rwa [add_zero] at this

theorem neg_lt_zero {a : K} (ha : 0 < a) : -a < 0 := by
  have := neg_lt_neg ha
  rwa [neg_zero] at this

theorem mul_le_mul {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

noncomputable def fmin (a b : K) : K :=
  by classical exact if a ≤ b then a else b

theorem fmin_le_left (a b : K) : fmin a b ≤ a := by
  unfold fmin
  by_cases h : a ≤ b
  · simp only [if_pos h]; exact le_refl a
  · simp only [if_neg h]
    rcases OrderedField.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem fmin_le_right (a b : K) : fmin a b ≤ b := by
  unfold fmin
  by_cases h : a ≤ b
  · simp only [if_pos h]; exact h
  · simp only [if_neg h]; exact le_refl b

theorem le_fmin {x a b : K} (ha : x ≤ a) (hb : x ≤ b) : x ≤ fmin a b := by
  unfold fmin
  by_cases h : a ≤ b
  · simp only [if_pos h]; exact ha
  · simp only [if_neg h]; exact hb

theorem fmin_eq_left {a b : K} (h : a ≤ b) : fmin a b = a := by
  unfold fmin; simp only [if_pos h]

theorem fmin_eq_right {a b : K} (h : b ≤ a) : fmin a b = b := by
  unfold fmin
  by_cases h1 : a ≤ b
  · simp only [if_pos h1]; exact le_antisymm h1 h
  · simp only [if_neg h1]

theorem not_le_of_gt {a b : K} (h : a < b) : ¬ (b ≤ a) :=
  (OrderedField.lt_iff_le_not_le a b).mp h |>.2

theorem lt_of_not_ge {a b : K} (h : ¬ (a ≤ b)) : b < a := by
  rcases OrderedField.le_total a b with h1 | h2
  · exact absurd h1 h
  · exact (OrderedField.lt_iff_le_not_le b a).mpr ⟨h2, h⟩

theorem le_of_sq_le_sq {a b : K} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hgt : b < a := lt_of_not_ge hle
    have ha_pos : 0 < a := lt_of_le_of_lt hb hgt
    have h1 : b * b ≤ b * a := mul_le_mul_of_nonneg_left (le_of_lt hgt) hb
    have h2 : b * a < a * a := mul_lt_mul_of_pos_right hgt ha_pos
    exact not_le_of_gt (lt_of_le_of_lt h1 h2) hsq

end ExtraHelpers

end AntisymLoccFidelityGap
