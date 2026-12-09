/-
  ExceptionalSpectrum/RatArith.lean
  Self-contained exact rational arithmetic (`Q`) and elementary `Nat`/`Int`
  divisibility, `gcd`/`lcm`, and finite-sum Cauchy–Schwarz foundations.
  Pure Lean 4.33.1, zero external dependencies.
-/

namespace ExceptionalSpectrum

/-- Exact rational numbers represented as `(num, den)` with `den > 0`. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den
deriving Repr

namespace Q

/-- Rational equality (cross-multiplication equivalence). -/
def Eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den

infix:50 " ≈ " => Q.Eqv

/-- Rational order `≤`. -/
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

/-- Rational strict order `<`. -/
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

instance (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

/-- Construct a rational from an integer. -/
def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

/-- Construct a rational from a natural number. -/
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

/-- Construct a rational `p / q` given `0 < q`. -/
def mkQ (p : Int) (q : Int) (hq : 0 < q := by omega) : Q := ⟨p, q, hq⟩

/-- Rational zero and one. -/
def zero : Q := ofInt 0
def one : Q := ofInt 1

instance : Zero Q := ⟨Q.zero⟩
instance : One Q := ⟨Q.one⟩
instance (n : Nat) : OfNat Q n := ⟨Q.ofNat n⟩

/-- Addition of rationals. -/
def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Negation of a rational. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Subtraction of rationals. -/
def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Multiplication of rationals. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

/-- Safe division (returns `0` if divisor has numerator `0`). -/
def div (a b : Q) : Q :=
  if h : b.num > 0 then
    ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.den_pos h⟩
  else if h' : b.num < 0 then
    ⟨-(a.num * b.den), a.den * (-b.num), Int.mul_pos a.den_pos (by omega)⟩
  else
    Q.zero

/-- Absolute value of a rational. -/
def abs (a : Q) : Q :=
  ⟨Int.natAbs a.num, a.den, a.den_pos⟩

/-- Natural-number power of a rational. -/
def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => mul a (pow a n)

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨Q.div⟩
instance : HPow Q Nat Q := ⟨Q.pow⟩

theorem eqv_refl (a : Q) : a ≈ a := rfl

theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : Q} (h1 : a ≈ b) (h2 : b ≈ c) : a ≈ c := by
  unfold Eqv at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den ≤ c.num * b.den at h2
  change a.num * c.den ≤ c.num * a.den
  have ha := a.den_pos
  have hb := b.den_pos
  have hc := c.den_pos
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have heq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    rw [heq1, ← heq3]
    exact Int.le_trans h1' (by rw [heq2]; exact h2')
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := by
  change a.num * b.den < b.num * a.den at h1
  change b.num * c.den < c.num * b.den at h2
  change a.num * c.den < c.num * a.den
  have ha := a.den_pos
  have hb := b.den_pos
  have hc := c.den_pos
  have h1' : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have heq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    rw [heq1, ← heq3]
    exact Int.lt_trans h1' (by rw [heq2]; exact h2')
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  change a.num * b.den < b.num * a.den at h1
  change b.num * c.den ≤ c.num * b.den at h2
  change a.num * c.den < c.num * a.den
  have ha := a.den_pos
  have hb := b.den_pos
  have hc := c.den_pos
  have h1' : (a.num * b.den) * c.den < (b.num * a.den) * c.den :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have heq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    rw [heq1, ← heq3]
    exact Int.lt_of_lt_of_le h1' (by rw [heq2]; exact h2')
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den < c.num * b.den at h2
  change a.num * c.den < c.num * a.den
  have ha := a.den_pos
  have hb := b.den_pos
  have hc := c.den_pos
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have h2' : (b.num * c.den) * a.den < (c.num * b.den) * a.den :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
    have heq1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
    have heq2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
    have heq3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    rw [heq1, ← heq3]
    exact Int.lt_of_le_of_lt h1' (by rw [heq2]; exact h2')
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

theorem le_of_eqv {a b : Q} (h : a ≈ b) : a ≤ b := by
  change a.num * b.den ≤ b.num * a.den
  rw [h]
  exact Int.le_refl _

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem num_pos_of_pos {a : Q} (h : (0 : Q) < a) : 0 < a.num := by
  change (0 : Int) * a.den < a.num * 1 at h
  omega

theorem num_nonneg_of_nonneg {a : Q} (h : (0 : Q) ≤ a) : 0 ≤ a.num := by
  change (0 : Int) * a.den ≤ a.num * 1 at h
  omega

theorem pos_of_num_pos {a : Q} (h : 0 < a.num) : (0 : Q) < a := by
  change (0 : Int) * a.den < a.num * 1
  omega

theorem nonneg_of_num_nonneg {a : Q} (h : 0 ≤ a.num) : (0 : Q) ≤ a := by
  change (0 : Int) * a.den ≤ a.num * 1
  omega

theorem mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b :=
  pos_of_num_pos (Int.mul_pos (num_pos_of_pos ha) (num_pos_of_pos hb))

theorem lt_div_iff {a b c : Q} (hc : (0 : Q) < c) : a < b / c ↔ a * c < b := by
  have hcn : c.num > 0 := num_pos_of_pos hc
  show a.num * (Q.div b c).den < (Q.div b c).num * a.den ↔
       (a.num * c.num) * b.den < b.num * (a.den * c.den)
  unfold Q.div
  rw [dif_pos hcn]
  dsimp only
  have e1 : a.num * (b.den * c.num) = (a.num * c.num) * b.den := by grind
  have e2 : (b.num * c.den) * a.den = b.num * (a.den * c.den) := by grind
  rw [e1, e2]

theorem div_lt_iff {a b c : Q} (hc : (0 : Q) < c) : a / c < b ↔ a < b * c := by
  have hcn : c.num > 0 := num_pos_of_pos hc
  show (Q.div a c).num * b.den < b.num * (Q.div a c).den ↔
       a.num * (b.den * c.den) < (b.num * c.num) * a.den
  unfold Q.div
  rw [dif_pos hcn]
  dsimp only
  have e1 : (a.num * c.den) * b.den = a.num * (b.den * c.den) := by grind
  have e2 : b.num * (a.den * c.num) = (b.num * c.num) * a.den := by grind
  rw [e1, e2]

theorem le_div_iff {a b c : Q} (hc : (0 : Q) < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcn : c.num > 0 := num_pos_of_pos hc
  show a.num * (Q.div b c).den ≤ (Q.div b c).num * a.den ↔
       (a.num * c.num) * b.den ≤ b.num * (a.den * c.den)
  unfold Q.div
  rw [dif_pos hcn]
  dsimp only
  have e1 : a.num * (b.den * c.num) = (a.num * c.num) * b.den := by grind
  have e2 : (b.num * c.den) * a.den = b.num * (a.den * c.den) := by grind
  rw [e1, e2]

theorem div_le_iff {a b c : Q} (hc : (0 : Q) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hcn : c.num > 0 := num_pos_of_pos hc
  show (Q.div a c).num * b.den ≤ b.num * (Q.div a c).den ↔
       a.num * (b.den * c.den) ≤ (b.num * c.num) * a.den
  unfold Q.div
  rw [dif_pos hcn]
  dsimp only
  have e1 : (a.num * c.den) * b.den = a.num * (b.den * c.den) := by grind
  have e2 : b.num * (a.den * c.num) = (b.num * c.num) * a.den := by grind
  rw [e1, e2]

theorem div_eqv_iff {a b c : Q} (hc : (0 : Q) < c) : a / c ≈ b ↔ a ≈ b * c := by
  have hcn : c.num > 0 := num_pos_of_pos hc
  show (Q.div a c).num * b.den = b.num * (Q.div a c).den ↔
       a.num * (b.den * c.den) = (b.num * c.num) * a.den
  unfold Q.div
  rw [dif_pos hcn]
  dsimp only
  have e1 : (a.num * c.den) * b.den = a.num * (b.den * c.den) := by grind
  have e2 : b.num * (a.den * c.num) = (b.num * c.num) * a.den := by grind
  rw [e1, e2]

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]

theorem add_zero (a : Q) : a + 0 ≈ a := by
  change (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  simp

theorem zero_add (a : Q) : 0 + a ≈ a :=
  eqv_trans (add_comm 0 a) (add_zero a)

theorem mul_one (a : Q) : a * 1 ≈ a := by
  change (a.num * 1) * a.den = a.num * (a.den * 1)
  simp

theorem one_mul (a : Q) : 1 * a ≈ a :=
  eqv_trans (mul_comm 1 a) (mul_one a)

theorem mul_zero (a : Q) : a * 0 ≈ 0 := by
  change (a.num * 0) * 1 = 0 * (a.den * 1)
  simp

theorem zero_mul (a : Q) : 0 * a ≈ 0 :=
  eqv_trans (mul_comm 0 a) (mul_zero a)

theorem add_eqv_add {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a + c ≈ b + d := by
  unfold Eqv at *
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) =
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  grind

theorem mul_eqv_mul {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a * c ≈ b * d := by
  unfold Eqv at *
  change (a.num * c.num) * (b.den * d.den) = (b.num * d.num) * (a.den * c.den)
  grind

theorem sub_eqv_sub {a b c d : Q} (h1 : a ≈ b) (h2 : c ≈ d) : a - c ≈ b - d := by
  unfold Eqv at *
  change (a.num * c.den - c.num * a.den) * (b.den * d.den) =
         (b.num * d.den - d.num * b.den) * (a.den * c.den)
  grind

theorem neg_eqv_neg {a b : Q} (h : a ≈ b) : -a ≈ -b := by
  unfold Eqv at *
  change (-a.num) * b.den = (-b.num) * a.den
  grind

theorem add_assoc (a b c : Q) : (a + b) + c ≈ a + (b + c) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
           (a.den * b.den * c.den)
  grind

theorem mul_assoc (a b c : Q) : (a * b) * c ≈ a * (b * c) := by
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  grind

theorem left_distrib (a b c : Q) : a * (b + c) ≈ a * b + a * c := by
  change (a.num * (b.num * c.den + c.num * b.den)) * (a.den * b.den * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
           (a.den * (b.den * c.den))
  grind

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * b.den ≤ b.num * a.den at h1
  change c.num * d.den ≤ d.num * c.den at h2
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have hcd : 0 ≤ c.den * d.den := Int.le_of_lt (Int.mul_pos c.den_pos d.den_pos)
  have hab : 0 ≤ a.den * b.den := Int.le_of_lt (Int.mul_pos a.den_pos b.den_pos)
  have t1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    have h := Int.mul_le_mul_of_nonneg_right h1 hcd
    have e1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by grind
    have e2 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by grind
    rw [e1, e2]; exact h
  have t2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have h := Int.mul_le_mul_of_nonneg_right h2 hab
    have e1 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by grind
    have e2 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by grind
    rw [e1, e2]; exact h
  rw [Int.add_mul, Int.add_mul]
  exact Int.add_le_add t1 t2

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) :
    c * a ≤ c * b := by
  change a.num * b.den ≤ b.num * a.den at h
  have hcn : 0 ≤ c.num := num_nonneg_of_nonneg hc
  have hcd : 0 ≤ c.den := Int.le_of_lt c.den_pos
  change (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  have h1 : (c.num * c.den) * (a.num * b.den) ≤ (c.num * c.den) * (b.num * a.den) :=
    Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hcn hcd)
  have e1 : (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by grind
  have e2 : (c.num * b.num) * (c.den * a.den) = (c.num * c.den) * (b.num * a.den) := by grind
  rw [e1, e2]; exact h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) :
    a * c ≤ b * c := by
  have h1 := mul_le_mul_of_nonneg_left h hc
  exact le_trans (le_of_eqv (mul_comm a c)) (le_trans h1 (le_of_eqv (mul_comm c b)))

theorem int_sq_nonneg (k : Int) : 0 ≤ k * k := by
  by_cases h : 0 ≤ k
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -k := by omega
    have hprod : 0 ≤ (-k) * (-k) := Int.mul_nonneg hneg hneg
    have heq : (-k) * (-k) = k * k := by grind
    rw [← heq]; exact hprod

theorem sq_nonneg (a : Q) : (0 : Q) ≤ a * a := by
  change (0 : Int) * (a.den * a.den) ≤ (a.num * a.num) * 1
  simp only [Int.zero_mul, Int.mul_one]
  exact int_sq_nonneg a.num

theorem pow_nonneg {a : Q} (ha : (0 : Q) ≤ a) : ∀ n : Nat, (0 : Q) ≤ a ^ n
  | 0 => by change (0 : Int) * 1 ≤ 1 * 1; omega
  | n + 1 => by
    show (0 : Q) ≤ a * (a ^ n)
    have ih := pow_nonneg ha n
    exact le_trans (le_of_eqv (eqv_symm (mul_zero a))) (mul_le_mul_of_nonneg_left ih ha)

theorem pow_le_one {a : Q} (ha0 : (0 : Q) ≤ a) (ha1 : a ≤ 1) : ∀ n : Nat, a ^ n ≤ 1
  | 0 => le_refl 1
  | n + 1 => by
    show a * (a ^ n) ≤ 1
    have ih := pow_le_one ha0 ha1 n
    exact le_trans (mul_le_mul_of_nonneg_left ih ha0) (le_trans (le_of_eqv (mul_one a)) ha1)

/-- Sum of a list of rationals. -/
def sumList : List Q → Q
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_nonneg : ∀ (l : List Q), (∀ x ∈ l, (0 : Q) ≤ x) → (0 : Q) ≤ sumList l
  | [], _ => le_refl 0
  | x :: xs, h => by
    have hx : (0 : Q) ≤ x := h x (by simp)
    have hxs : (0 : Q) ≤ sumList xs := sumList_nonneg xs (fun y hy => h y (by simp [hy]))
    exact le_trans (le_of_eqv (eqv_symm (add_zero 0))) (add_le_add hx hxs)

/-- Exact finite-sum Cauchy–Schwarz inequality over `Q`:
    `(∑ x_i y_i)^2 ≤ (∑ x_i^2) (∑ y_i^2)`. -/
theorem cauchy_schwarz_aux : ∀ (xs ys : List Q), xs.length = ys.length →
    (sumList (List.zipWith (· * ·) xs ys)) * (sumList (List.zipWith (· * ·) xs ys)) ≤
    (sumList (xs.map (fun x => x * x))) * (sumList (ys.map (fun y => y * y)))
  | [], [], _ => by decide
  | x :: xs, y :: ys, hlen => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    have ih := cauchy_schwarz_aux xs ys hlen'
    let Sxy := sumList (List.zipWith (· * ·) xs ys)
    let Sx2 := sumList (xs.map (fun a => a * a))
    let Sy2 := sumList (ys.map (fun b => b * b))
    have hcross : (0 : Q) ≤ (x * x) * Sy2 + (y * y) * Sx2 - (2 : Q) * (x * y) * Sxy := by
      suffices h_id : ∀ (us vs : List Q), us.length = vs.length →
          (0 : Q) ≤ (x * x) * sumList (vs.map (fun b => b * b)) +
                    (y * y) * sumList (us.map (fun a => a * a)) -
                    (2 : Q) * (x * y) * sumList (List.zipWith (· * ·) us vs) from
        h_id xs ys hlen'
      intro us
      induction us with
      | nil =>
        intro vs hv
        cases vs with
        | nil =>
          change (0 : Int) * _ ≤ (((x.num * x.num * 0) * (y.den * y.den * 1) +
            (y.num * y.num * 0) * (x.den * x.den * 1)) * (1 * (x.den * y.den) * 1) -
            (2 * (x.num * y.num) * 0) * ((x.den * x.den * 1) * (y.den * y.den * 1))) * 1
          simp
        | cons _ _ => simp at hv
      | cons u us' ihu =>
        intro vs hv
        cases vs with
        | nil => simp at hv
        | cons v vs' =>
          have hv' : us'.length = vs'.length := by simpa using hv
          have htail := ihu vs' hv'
          have hterm : (0 : Q) ≤ (x * v - y * u) * (x * v - y * u) := sq_nonneg (x * v - y * u)
          have hsum_nonneg :
              (0 : Q) ≤ (x * v - y * u) * (x * v - y * u) +
                ((x * x) * sumList (vs'.map (fun b => b * b)) +
                 (y * y) * sumList (us'.map (fun a => a * a)) -
                 (2 : Q) * (x * y) * sumList (List.zipWith (· * ·) us' vs')) :=
            le_trans (le_of_eqv (eqv_symm (add_zero 0))) (add_le_add hterm htail)
          let A := sumList (us'.map (fun a => a * a))
          let B := sumList (vs'.map (fun b => b * b))
          let C := sumList (List.zipWith (· * ·) us' vs')
          have hstep :
              (x * v - y * u) * (x * v - y * u) + ((x * x) * B + (y * y) * A - (2 : Q) * (x * y) * C) ≤
              (x * x) * (v * v + B) + (y * y) * (u * u + A) - (2 : Q) * (x * y) * (u * v + C) := by
            apply le_of_eqv
            change (((x.num * v.num * (y.den * u.den) - y.num * u.num * (x.den * v.den)) *
                     (x.num * v.num * (y.den * u.den) - y.num * u.num * (x.den * v.den))) *
                    (((x.den * x.den * B.den) * (y.den * y.den * A.den)) * ((1 * (x.den * y.den)) * C.den)) +
                    (((x.num * x.num * B.num * (y.den * y.den * A.den) +
                       y.num * y.num * A.num * (x.den * x.den * B.den)) * ((1 * (x.den * y.den)) * C.den) -
                      (2 * (x.num * y.num) * C.num) * ((x.den * x.den * B.den) * (y.den * y.den * A.den)))) *
                    ((x.den * v.den * (y.den * u.den)) * (x.den * v.den * (y.den * u.den)))) *
                   (((x.den * x.den * (v.den * v.den * B.den)) * (y.den * y.den * (u.den * u.den * A.den))) *
                    ((1 * (x.den * y.den)) * (u.den * v.den * C.den))) =
                   (((x.num * x.num * (v.num * v.num * B.den + B.num * (v.den * v.den)) *
                      (y.den * y.den * (u.den * u.den * A.den)) +
                      y.num * y.num * (u.num * u.num * A.den + A.num * (u.den * u.den)) *
                      (x.den * x.den * (v.den * v.den * B.den))) *
                     ((1 * (x.den * y.den)) * (u.den * v.den * C.den)) -
                     (2 * (x.num * y.num) * (u.num * v.num * C.den + C.num * (u.den * v.den))) *
                     ((x.den * x.den * (v.den * v.den * B.den)) * (y.den * y.den * (u.den * u.den * A.den))))) *
                   (((x.den * v.den * (y.den * u.den)) * (x.den * v.den * (y.den * u.den))) *
                    (((x.den * x.den * B.den) * (y.den * y.den * A.den)) * ((1 * (x.den * y.den)) * C.den)))
            grind
          exact le_trans hsum_nonneg hstep
    have hdiff_ih : (0 : Q) ≤ Sx2 * Sy2 - Sxy * Sxy := by
      change (0 : Int) * _ ≤ ((Sx2.num * Sy2.num) * (Sxy.den * Sxy.den) - (Sxy.num * Sxy.num) * (Sx2.den * Sy2.den)) * 1
      change (Sxy.num * Sxy.num) * (Sx2.den * Sy2.den) ≤ (Sx2.num * Sy2.num) * (Sxy.den * Sxy.den) at ih
      omega
    have htot : (0 : Q) ≤ ((x * x) * Sy2 + (y * y) * Sx2 - (2 : Q) * (x * y) * Sxy) + (Sx2 * Sy2 - Sxy * Sxy) :=
      le_trans (le_of_eqv (eqv_symm (add_zero 0))) (add_le_add hcross hdiff_ih)
    have heq_diff :
        ((x * x) * Sy2 + (y * y) * Sx2 - (2 : Q) * (x * y) * Sxy) + (Sx2 * Sy2 - Sxy * Sxy) ≈
        (x * x + Sx2) * (y * y + Sy2) - (x * y + Sxy) * (x * y + Sxy) := by
      change ((((x.num * x.num * Sy2.num * (y.den * y.den * Sx2.den) +
                 y.num * y.num * Sx2.num * (x.den * x.den * Sy2.den)) * ((1 * (x.den * y.den)) * Sxy.den) -
                (2 * (x.num * y.num) * Sxy.num) * ((x.den * x.den * Sy2.den) * (y.den * y.den * Sx2.den))) *
               (Sx2.den * Sy2.den * (Sxy.den * Sxy.den)) +
               ((Sx2.num * Sy2.num) * (Sxy.den * Sxy.den) - (Sxy.num * Sxy.num) * (Sx2.den * Sy2.den)) *
               (((x.den * x.den * Sy2.den) * (y.den * y.den * Sx2.den)) * ((1 * (x.den * y.den)) * Sxy.den)))) *
             ((x.den * x.den * Sx2.den * (y.den * y.den * Sy2.den)) *
              ((x.den * y.den * Sxy.den) * (x.den * y.den * Sxy.den))) =
             ((((x.num * x.num * Sx2.den + Sx2.num * (x.den * x.den)) *
                (y.num * y.num * Sy2.den + Sy2.num * (y.den * y.den))) *
               ((x.den * y.den * Sxy.den) * (x.den * y.den * Sxy.den)) -
               ((x.num * y.num * Sxy.den + Sxy.num * (x.den * y.den)) *
                (x.num * y.num * Sxy.den + Sxy.num * (x.den * y.den))) *
               (x.den * x.den * Sx2.den * (y.den * y.den * Sy2.den)))) *
             ((((x.den * x.den * Sy2.den) * (y.den * y.den * Sx2.den)) * ((1 * (x.den * y.den)) * Sxy.den)) *
              (Sx2.den * Sy2.den * (Sxy.den * Sxy.den)))
      grind
    have hfinal : (0 : Q) ≤ (x * x + Sx2) * (y * y + Sy2) - (x * y + Sxy) * (x * y + Sxy) :=
      le_trans htot (le_of_eqv heq_diff)
    change (0 : Int) * _ ≤
      (((x * x + Sx2) * (y * y + Sy2)).num * ((x * y + Sxy) * (x * y + Sxy)).den -
       ((x * y + Sxy) * (x * y + Sxy)).num * ((x * x + Sx2) * (y * y + Sy2)).den) * 1 at hfinal
    show ((x * y + Sxy) * (x * y + Sxy)).num * ((x * x + Sx2) * (y * y + Sy2)).den ≤
         ((x * x + Sx2) * (y * y + Sy2)).num * ((x * y + Sxy) * (x * y + Sxy)).den
    omega

end Q

/-- Elementary `Nat` divisibility: `gcd(a, b)^2 ≤ a * b`. -/
theorem nat_gcd_sq_le_mul (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd a b * Nat.gcd a b ≤ a * b := by
  have h1 : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have h2 : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  exact Nat.mul_le_mul h1 h2

/-- Elementary `Nat` identity: `a * b ≤ lcm(a, b)^2` for `a, b > 0`
    (equivalently `ab / gcd(a,b) ≥ √(ab)`). -/
theorem nat_mul_le_lcm_sq (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a * b ≤ Nat.lcm a b * Nat.lcm a b := by
  have h1 : a ≤ Nat.lcm a b := Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_left a b)
  have h2 : b ≤ Nat.lcm a b := Nat.le_of_dvd (Nat.lcm_pos ha hb) (Nat.dvd_lcm_right a b)
  exact Nat.mul_le_mul h1 h2

/-- Level factorization: `lcm (a * N) (b * N) = lcm a b * N`. -/
theorem nat_lcm_mul_right (a b N : Nat) :
    Nat.lcm (a * N) (b * N) = Nat.lcm a b * N := by
  by_cases hN : N = 0
  · subst hN; simp [Nat.lcm]
  · have hgcd : Nat.gcd (a * N) (b * N) = Nat.gcd a b * N := by
      rw [Nat.gcd_mul_right]
    have hmul : Nat.gcd (a * N) (b * N) * Nat.lcm (a * N) (b * N) = (a * N) * (b * N) :=
      Nat.gcd_mul_lcm (a * N) (b * N)
    have hmul0 : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
    by_cases hab : a = 0 ∨ b = 0
    · cases hab with
      | inl ha => subst ha; simp [Nat.lcm]
      | inr hb => subst hb; simp [Nat.lcm]
    · have ha : 0 < a := by omega
      have hb : 0 < b := by omega
      have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
      have hgNpos : 0 < Nat.gcd a b * N := Nat.mul_pos hgpos (by omega)
      have hlhs : (Nat.gcd a b * N) * Nat.lcm (a * N) (b * N) =
                  (Nat.gcd a b * N) * (Nat.lcm a b * N) := by
        calc
          (Nat.gcd a b * N) * Nat.lcm (a * N) (b * N)
              = Nat.gcd (a * N) (b * N) * Nat.lcm (a * N) (b * N) := by rw [hgcd]
          _ = (a * N) * (b * N) := hmul
          _ = (a * b) * (N * N) := by grind
          _ = (Nat.gcd a b * Nat.lcm a b) * (N * N) := by rw [hmul0]
          _ = (Nat.gcd a b * N) * (Nat.lcm a b * N) := by grind
      exact Nat.eq_of_mul_eq_mul_left hgNpos hlhs

end ExceptionalSpectrum
