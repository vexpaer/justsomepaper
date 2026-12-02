/-
  MO512552/RatReal.lean
  Self-contained rational numbers (QRat), real numbers (Real) via Cauchy
  sequences, order, arithmetic, and convergence of rational sequences.
  Pure Lean 4.36.0 — zero Mathlib dependencies.
-/

namespace MO512552

/-! ### 1. Rational numbers `QRat` -/

structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RawRat

def equiv (a b : RawRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RawRat) : equiv a a := rfl

theorem equiv_symm {a b : RawRat} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawRat} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h1

def setoid : Setoid RawRat where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : RawRat := ⟨0, 1, Nat.zero_lt_one⟩
def one : RawRat := ⟨1, 1, Nat.zero_lt_one⟩
def ofInt (n : Int) : RawRat := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : RawRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def add (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RawRat) : RawRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RawRat) : RawRat := add a (neg b)

def mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RawRat) : RawRat :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

def abs (a : RawRat) : RawRat :=
  ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

def le (a b : RawRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : RawRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

theorem add_congr {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  calc (a₁.num * ↑b₁.den + b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) + (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) + (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by
          rw [ha, hb]
    _ = (a₂.num * ↑b₂.den + b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem neg_congr {a₁ a₂ : RawRat} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := by
  unfold equiv neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_congr {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  calc (a₁.num * b₁.num) * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by ac_rfl
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (↑a₁.den * ↑b₁.den) := by ac_rfl

theorem inv_congr {a₁ a₂ : RawRat} (ha : equiv a₁ a₂) : equiv (inv a₁) (inv a₂) := by
  unfold equiv inv at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  split
  · rename_i h1
    have h2 : a₂.num > 0 := by
      have hpos : a₂.num * ↑a₁.den > 0 := by rw [← ha]; exact Int.mul_pos h1 hd2
      exact Int.pos_of_mul_pos_left hpos (by omega)
    simp only [h2, ↓reduceDIte]
    have e1 : (a₁.num.toNat : Int) = a₁.num := by omega
    have e2 : (a₂.num.toNat : Int) = a₂.num := by omega
    rw [e1, e2, Int.mul_comm (↑a₁.den), Int.mul_comm (↑a₂.den)]
    exact ha.symm
  · rename_i h1
    split
    · rename_i h1n
      have h2n : a₂.num < 0 := by
        have hneg : a₂.num * ↑a₁.den < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n hd2
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ a₂.num := by omega
          have := Int.mul_nonneg hge' (by omega : (0 : Int) ≤ ↑a₁.den)
          omega
      have h2p : ¬(a₂.num > 0) := by omega
      simp only [h2p, h2n, ↓reduceDIte]
      have e1 : ((-a₁.num).toNat : Int) = -a₁.num := by omega
      have e2 : ((-a₂.num).toNat : Int) = -a₂.num := by omega
      rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (↑a₁.den), Int.mul_comm (↑a₂.den)]
      exact ha.symm
    · rename_i h1n
      have h1z : a₁.num = 0 := by omega
      have h2z : a₂.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        have hd1ne : (a₁.den : Int) ≠ 0 := by omega
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right hd1ne
      have h2p : ¬(a₂.num > 0) := by omega
      have h2n : ¬(a₂.num < 0) := by omega
      simp only [h2p, h2n, ↓reduceDIte]

theorem abs_congr {a₁ a₂ : RawRat} (ha : equiv a₁ a₂) : equiv (abs a₁) (abs a₂) := by
  unfold equiv abs at *
  have h : (a₁.num * ↑a₂.den).natAbs = (a₂.num * ↑a₁.den).natAbs := congrArg Int.natAbs ha
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  have h' : ((a₁.num.natAbs * a₂.den : Nat) : Int) = ((a₂.num.natAbs * a₁.den : Nat) : Int) :=
    congrArg Int.ofNat h
  simpa [Int.natCast_mul] using h'

theorem le_congr {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ ↔ le a₂ b₂ := by
  unfold equiv le at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have hb1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have hb2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  have hpos1 : (0 : Int) < ↑a₂.den * ↑b₂.den := Int.mul_pos hd2 hb2
  have hpos2 : (0 : Int) < ↑a₁.den * ↑b₁.den := Int.mul_pos hd1 hb1
  constructor
  · intro h
    have hmul : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) ≤ b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hl : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
      calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
          = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
        _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
        _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
    have hr : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
      calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
          = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
        _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
        _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) ≤ b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hl : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by
      calc a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den)
          = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
        _ = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
        _ = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by ac_rfl
    have hr : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by
      calc b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den)
          = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
        _ = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
        _ = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

theorem lt_congr {a₁ a₂ b₁ b₂ : RawRat} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    lt a₁ b₁ ↔ lt a₂ b₂ := by
  have h1 := le_congr ha hb
  have h2 := le_congr hb ha
  unfold lt le at *
  omega

end RawRat

abbrev QRat := Quotient RawRat.setoid

namespace QRat

def mk (num : Int) (den : Nat) (h : 0 < den) : QRat :=
  Quotient.mk RawRat.setoid ⟨num, den, h⟩

def zero : QRat := Quotient.mk RawRat.setoid RawRat.zero
def one : QRat := Quotient.mk RawRat.setoid RawRat.one
def ofInt (n : Int) : QRat := Quotient.mk RawRat.setoid (RawRat.ofInt n)
def ofNat (n : Nat) : QRat := Quotient.mk RawRat.setoid (RawRat.ofNat n)

def add : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk RawRat.setoid (RawRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_congr ha hb))

def neg : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk RawRat.setoid (RawRat.neg a))
    (fun _ _ ha => Quotient.sound (RawRat.neg_congr ha))

def sub (a b : QRat) : QRat := add a (neg b)

def mul : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk RawRat.setoid (RawRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_congr ha hb))

def inv : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk RawRat.setoid (RawRat.inv a))
    (fun _ _ ha => Quotient.sound (RawRat.inv_congr ha))

def div (a b : QRat) : QRat := mul a (inv b)

def abs : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk RawRat.setoid (RawRat.abs a))
    (fun _ _ ha => Quotient.sound (RawRat.abs_congr ha))

def le : QRat → QRat → Prop :=
  Quotient.lift₂ RawRat.le (fun _ _ _ _ ha hb => propext (RawRat.le_congr ha hb))

def lt : QRat → QRat → Prop :=
  Quotient.lift₂ RawRat.lt (fun _ _ _ _ ha hb => propext (RawRat.lt_congr ha hb))

instance : Zero QRat := ⟨zero⟩
instance : One QRat := ⟨one⟩
instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : Div QRat := ⟨div⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩
instance (n : Nat) : OfNat QRat n := ⟨ofNat n⟩

theorem mk_eq_mk {a₁ a₂ : Int} {b₁ b₂ : Nat} {h₁ : 0 < b₁} {h₂ : 0 < b₂} :
    mk a₁ b₁ h₁ = mk a₂ b₂ h₂ ↔ a₁ * (b₂ : Int) = a₂ * (b₁ : Int) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem add_comm (a b : QRat) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.add x y) (RawRat.add y x)
  unfold RawRat.equiv RawRat.add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (x.num * ↑y.den), Int.mul_comm (↑y.den : Int)]

theorem add_assoc (a b c : QRat) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.add (RawRat.add x y) z) (RawRat.add x (RawRat.add y z))
  unfold RawRat.equiv RawRat.add
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : x.num * ↑y.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
            x.num * (↑y.den * ↑z.den) * (↑x.den * ↑y.den * ↑z.den) := by ac_rfl
  have h2 : y.num * ↑x.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
            y.num * ↑z.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by ac_rfl
  have h3 : z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) =
            z.num * ↑y.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by ac_rfl
  omega

theorem zero_add (a : QRat) : (0 : QRat) + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.add (RawRat.ofNat 0) x) x
  unfold RawRat.equiv RawRat.add RawRat.ofNat
  simp

theorem add_zero (a : QRat) : a + (0 : QRat) = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : QRat) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.add x (RawRat.neg x)) (RawRat.ofNat 0)
  unfold RawRat.equiv RawRat.add RawRat.neg RawRat.ofNat
  simp only [Int.neg_mul, Int.add_right_neg]; simp

theorem sub_self (a : QRat) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : QRat) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul x y) (RawRat.mul y x)
  unfold RawRat.equiv RawRat.mul
  simp only [Int.natCast_mul]
  ac_rfl

instance : Std.Associative (· + · : QRat → QRat → QRat) := ⟨add_assoc⟩
instance : Std.Commutative (· + · : QRat → QRat → QRat) := ⟨add_comm⟩

theorem mul_assoc (a b c : QRat) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul (RawRat.mul x y) z) (RawRat.mul x (RawRat.mul y z))
  unfold RawRat.equiv RawRat.mul
  simp only [Int.natCast_mul]
  ac_rfl

theorem one_mul (a : QRat) : (1 : QRat) * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul (RawRat.ofNat 1) x) x
  unfold RawRat.equiv RawRat.mul RawRat.ofNat
  simp

theorem mul_one (a : QRat) : a * (1 : QRat) = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : QRat) : (0 : QRat) * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul (RawRat.ofNat 0) x) (RawRat.ofNat 0)
  unfold RawRat.equiv RawRat.mul RawRat.ofNat
  simp

theorem mul_zero (a : QRat) : a * (0 : QRat) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : QRat) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul x (RawRat.add y z)) (RawRat.add (RawRat.mul x y) (RawRat.mul x z))
  unfold RawRat.equiv RawRat.mul RawRat.add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : x.num * (y.num * ↑z.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
            x.num * y.num * (↑x.den * ↑z.den) * (↑x.den * (↑y.den * ↑z.den)) := by ac_rfl
  have h2 : x.num * (z.num * ↑y.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
            x.num * z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) := by ac_rfl
  omega

theorem right_distrib (a b c : QRat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : QRat} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ x =>
  have hne : x.num ≠ 0 := by
    intro h0
    apply ha
    apply Quotient.sound
    show RawRat.equiv x (RawRat.ofNat 0)
    unfold RawRat.equiv RawRat.ofNat
    simp [h0]
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul x (RawRat.inv x)) (RawRat.ofNat 1)
  unfold RawRat.equiv RawRat.mul RawRat.inv RawRat.ofNat
  split
  · rename_i hp
    have e : (x.num.toNat : Int) = x.num := by omega
    simp [Int.natCast_mul, e, Int.mul_comm]
  · rename_i hp
    have hn : x.num < 0 := by omega
    have e : ((-x.num).toNat : Int) = -x.num := by omega
    simp [hn, Int.natCast_mul, e, Int.mul_neg, Int.mul_comm]

theorem neg_mul (a b : QRat) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul (RawRat.neg x) y) (RawRat.neg (RawRat.mul x y))
  unfold RawRat.equiv RawRat.neg RawRat.mul
  rw [Int.neg_mul]

theorem mul_neg (a b : QRat) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : QRat) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.neg (RawRat.neg x)) x
  unfold RawRat.equiv RawRat.neg
  rw [Int.neg_neg]

theorem neg_add (a b : QRat) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.neg (RawRat.add x y)) (RawRat.add (RawRat.neg x) (RawRat.neg y))
  unfold RawRat.equiv RawRat.neg RawRat.add
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem le_refl (a : QRat) : a ≤ a := by
  induction a using Quotient.ind with | _ x =>
  exact Int.le_refl _

theorem le_trans {a b c : QRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change RawRat.le x y at hab
  change RawRat.le y z at hbc
  show RawRat.le x z
  unfold RawRat.le at *
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hz : (0 : Int) < z.den := by have := z.den_pos; omega
  have m1 : x.num * ↑y.den * ↑z.den ≤ y.num * ↑x.den * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have m2 : y.num * ↑z.den * ↑x.den ≤ z.num * ↑y.den * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have eq1 : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by ac_rfl
  have eq2 : x.num * ↑y.den * ↑z.den = (x.num * ↑z.den) * ↑y.den := by ac_rfl
  have eq3 : z.num * ↑y.den * ↑x.den = (z.num * ↑x.den) * ↑y.den := by ac_rfl
  rw [eq1] at m1
  have m3 := Int.le_trans m1 m2
  rw [eq2, eq3] at m3
  exact Int.le_of_mul_le_mul_right m3 hy

instance : Trans (· ≤ · : QRat → QRat → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

theorem le_antisymm {a b : QRat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change RawRat.le x y at h1
  change RawRat.le y x at h2
  apply Quotient.sound
  show RawRat.equiv x y
  unfold RawRat.le RawRat.equiv at *
  omega

theorem le_total (a b : QRat) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  show RawRat.le x y ∨ RawRat.le y x
  unfold RawRat.le
  omega

theorem lt_iff_le_not_le {a b : QRat} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  show RawRat.lt x y ↔ RawRat.le x y ∧ ¬RawRat.le y x
  unfold RawRat.lt RawRat.le
  omega

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1

theorem lt_of_le_of_lt {a b c : QRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : QRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_trans {a b c : QRat} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : QRat} (h : a ≤ b) (c : QRat) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change RawRat.le x y at h
  show RawRat.le (RawRat.add x z) (RawRat.add y z)
  unfold RawRat.le RawRat.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have hz : (0 : Int) < ↑z.den * ↑z.den := Int.mul_pos (by have := z.den_pos; omega) (by have := z.den_pos; omega)
  have m1 : x.num * ↑y.den * (↑z.den * ↑z.den) ≤ y.num * ↑x.den * (↑z.den * ↑z.den) :=
    Int.mul_le_mul_of_nonneg_right h (by omega)
  have e1 : x.num * ↑z.den * (↑y.den * ↑z.den) = x.num * ↑y.den * (↑z.den * ↑z.den) := by ac_rfl
  have e2 : y.num * ↑z.den * (↑x.den * ↑z.den) = y.num * ↑x.den * (↑z.den * ↑z.den) := by ac_rfl
  have e3 : z.num * ↑x.den * (↑y.den * ↑z.den) = z.num * ↑y.den * (↑x.den * ↑z.den) := by ac_rfl
  omega

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 := add_le_add_right h1 c
  have s2 := add_le_add_right h2 b
  rw [add_comm c b, add_comm d b] at s2
  exact le_trans s1 s2

theorem add_lt_add_right {a b : QRat} (h : a < b) (c : QRat) : a + c < b + c := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_right h.1 c, fun hbc => h.2 ?_⟩
  have h1 := add_le_add_right hbc (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change RawRat.le x y at h
  change RawRat.le (RawRat.ofNat 0) z at hc
  show RawRat.le (RawRat.mul x z) (RawRat.mul y z)
  unfold RawRat.le RawRat.mul RawRat.ofNat at *
  simp only [Int.natCast_mul] at *
  have hz0 : 0 ≤ z.num := by simpa using hc
  have hzden : (0 : Int) < z.den := by have := z.den_pos; omega
  have hnn : (0 : Int) ≤ z.num * ↑z.den := Int.mul_nonneg hz0 (by omega)
  have m := Int.mul_le_mul_of_nonneg_right h hnn
  have e1 : x.num * z.num * (↑y.den * ↑z.den) = x.num * ↑y.den * (z.num * ↑z.den) := by ac_rfl
  have e2 : y.num * z.num * (↑x.den * ↑z.den) = y.num * ↑x.den * (z.num * ↑z.den) := by ac_rfl
  rw [e1, e2]; exact m

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_of_nonneg_right h hc

theorem mul_pos {a b : QRat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change RawRat.lt (RawRat.ofNat 0) x at ha
  change RawRat.lt (RawRat.ofNat 0) y at hb
  show RawRat.lt (RawRat.ofNat 0) (RawRat.mul x y)
  unfold RawRat.lt RawRat.mul RawRat.ofNat at *
  have ha' : 0 < x.num := by simpa using ha
  have hb' : 0 < y.num := by simpa using hb
  simpa using Int.mul_pos ha' hb'

theorem inv_pos {a : QRat} (ha : 0 < a) : 0 < inv a := by
  induction a using Quotient.ind with | _ x =>
  change RawRat.lt (RawRat.ofNat 0) x at ha
  show RawRat.lt (RawRat.ofNat 0) (RawRat.inv x)
  unfold RawRat.lt RawRat.inv RawRat.ofNat at *
  have hx' : x.num > 0 := by simpa using ha
  simp only [hx', ↓reduceDIte]
  have := x.den_pos; simp; omega

theorem div_pos {a b : QRat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem neg_le_neg {a b : QRat} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hl, hr] at h1
  exact h1

theorem abs_nonneg (a : QRat) : 0 ≤ abs a := by
  induction a using Quotient.ind with | _ x =>
  show RawRat.le (RawRat.ofNat 0) (RawRat.abs x)
  unfold RawRat.le RawRat.abs RawRat.ofNat
  simp

theorem le_abs_self (a : QRat) : a ≤ abs a := by
  induction a using Quotient.ind with | _ x =>
  show RawRat.le x (RawRat.abs x)
  unfold RawRat.le RawRat.abs
  have hd : (0 : Int) ≤ x.den := Int.natCast_nonneg _
  exact Int.mul_le_mul_of_nonneg_right Int.le_natAbs hd

theorem neg_le_abs_self (a : QRat) : -a ≤ abs a := by
  induction a using Quotient.ind with | _ x =>
  show RawRat.le (RawRat.neg x) (RawRat.abs x)
  unfold RawRat.le RawRat.abs RawRat.neg
  have hd : (0 : Int) ≤ x.den := Int.natCast_nonneg _
  have h : -x.num ≤ (x.num.natAbs : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right h hd

theorem abs_le {a b : QRat} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  show RawRat.le (RawRat.abs x) y ↔ RawRat.le (RawRat.neg y) x ∧ RawRat.le x y
  unfold RawRat.le RawRat.abs RawRat.neg
  dsimp only
  have hx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  constructor
  · intro h
    have h1 : x.num * ↑y.den ≤ y.num * ↑x.den := by
      have : x.num * ↑y.den ≤ (x.num.natAbs : Int) * ↑y.den :=
        Int.mul_le_mul_of_nonneg_right Int.le_natAbs (by omega)
      have h' : (x.num.natAbs : Int) * ↑y.den ≤ y.num * ↑x.den := h
      omega
    have h2 : -y.num * ↑x.den ≤ x.num * ↑y.den := by
      have : -x.num * ↑y.den ≤ (x.num.natAbs : Int) * ↑y.den :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h' : (x.num.natAbs : Int) * ↑y.den ≤ y.num * ↑x.den := h
      rw [Int.neg_mul] at this ⊢
      omega
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    by_cases hsign : 0 ≤ x.num
    · have e : Int.ofNat x.num.natAbs = x.num := Int.natAbs_of_nonneg hsign
      rw [e]; exact h2
    · have e : Int.ofNat x.num.natAbs = -x.num := by
        have hneg : 0 ≤ -x.num := by omega
        have := Int.natAbs_of_nonneg hneg
        rw [Int.natAbs_neg] at this
        exact this
      rw [e, Int.neg_mul]
      rw [Int.neg_mul] at h1
      omega

theorem abs_add (a b : QRat) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    have h1 := neg_le_neg (neg_le_abs_self a)
    rw [neg_neg] at h1
    have h2 := neg_le_neg (neg_le_abs_self b)
    rw [neg_neg] at h2
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_comm (a b : QRat) : abs (a - b) = abs (b - a) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  show RawRat.equiv (RawRat.abs (RawRat.add x (RawRat.neg y))) (RawRat.abs (RawRat.add y (RawRat.neg x)))
  unfold RawRat.equiv RawRat.abs RawRat.add RawRat.neg
  simp only [Int.natCast_mul, Int.neg_mul]
  have h : (x.num * ↑y.den + -(y.num * ↑x.den)).natAbs = (y.num * ↑x.den + -(x.num * ↑y.den)).natAbs := by
    omega
  rw [h, Int.mul_comm (↑y.den : Int)]

theorem abs_of_nonneg {a : QRat} (h : 0 ≤ a) : abs a = a := by
  apply le_antisymm
  · rw [abs_le]
    have hz : -(0 : QRat) = 0 := by
      apply Quotient.sound
      show RawRat.equiv (RawRat.neg (RawRat.ofNat 0)) (RawRat.ofNat 0)
      unfold RawRat.equiv RawRat.neg RawRat.ofNat; simp
    exact ⟨le_trans (neg_le_neg h) (by rw [hz]; exact h), le_refl a⟩
  · exact le_abs_self a

theorem ofNat_le_ofNat {m n : Nat} : (ofNat m ≤ ofNat n) ↔ m ≤ n := by
  change RawRat.le (RawRat.ofNat m) (RawRat.ofNat n) ↔ m ≤ n
  unfold RawRat.le RawRat.ofNat
  simp

theorem ofNat_lt_ofNat {m n : Nat} : (ofNat m < ofNat n) ↔ m < n := by
  change RawRat.lt (RawRat.ofNat m) (RawRat.ofNat n) ↔ m < n
  unfold RawRat.lt RawRat.ofNat
  simp

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : QRat) < ofNat n :=
  ofNat_lt_ofNat.mpr h

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show RawRat.equiv (RawRat.ofNat (m + n)) (RawRat.add (RawRat.ofNat m) (RawRat.ofNat n))
  unfold RawRat.equiv RawRat.ofNat RawRat.add
  simp

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  show RawRat.equiv (RawRat.ofNat (m * n)) (RawRat.mul (RawRat.ofNat m) (RawRat.ofNat n))
  unfold RawRat.equiv RawRat.ofNat RawRat.mul
  simp [Int.natCast_mul]

theorem archimedean (ε : QRat) (hε : 0 < ε) : ∃ N : Nat, 1 ≤ N ∧ (1 : QRat) / ofNat N < ε := by
  induction ε using Quotient.ind with | _ x =>
  change RawRat.lt (RawRat.ofNat 0) x at hε
  unfold RawRat.lt RawRat.ofNat at hε
  have hxpos : 0 < x.num := by simpa using hε
  refine ⟨x.den + 1, by omega, ?_⟩
  show RawRat.lt (RawRat.mul (RawRat.ofNat 1) (RawRat.inv (RawRat.ofNat (x.den + 1)))) x
  unfold RawRat.lt RawRat.mul RawRat.inv RawRat.ofNat
  have hpos : (↑(x.den + 1) : Int) > 0 := by omega
  simp only [hpos, ↓reduceDIte]
  have e : ((↑(x.den + 1) : Int).toNat : Int) = ↑(x.den + 1) := by omega
  simp only [Int.natCast_mul, e]
  have hx1 : 1 ≤ x.num := by omega
  have hmul : (1 : Int) * (↑(x.den + 1) : Int) ≤ x.num * (↑(x.den + 1) : Int) :=
    Int.mul_le_mul_of_nonneg_right hx1 (by omega)
  simp only [Int.cast_ofNat_Int, Int.one_mul] at hmul ⊢
  omega

theorem half_pos {ε : QRat} (hε : 0 < ε) : 0 < ε / (2 : QRat) :=
  div_pos hε (ofNat_pos (Nat.zero_lt_succ 1))

theorem half_add_half (ε : QRat) : ε / (2 : QRat) + ε / (2 : QRat) = ε := by
  change ε * inv 2 + ε * inv 2 = ε
  rw [← left_distrib]
  have h2 : inv (2 : QRat) + inv (2 : QRat) = 1 := by
    apply Quotient.sound
    show RawRat.equiv (RawRat.add (RawRat.inv (RawRat.ofNat 2)) (RawRat.inv (RawRat.ofNat 2))) (RawRat.ofNat 1)
    unfold RawRat.equiv RawRat.add RawRat.inv RawRat.ofNat
    decide
  rw [h2, mul_one]

theorem ne_zero_of_pos {a : QRat} (h : 0 < a) : a ≠ 0 := by
  intro heq; rw [heq] at h
  exact (lt_iff_le_not_le.mp h).2 (le_refl 0)

theorem div_self {a : QRat} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem div_le_div_of_nonneg_right {a b c : QRat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem le_div_iff {a b c : QRat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    change a * c ≤ b * inv c * c at h1
    rw [mul_assoc, mul_comm (inv c) c, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1
    exact h1

theorem div_le_iff {a b c : QRat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    change a * inv c * c ≤ b * c at h1
    rw [mul_assoc, mul_comm (inv c) c, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1
    exact h1

theorem sub_add_cancel (a b : QRat) : (a - b) + b = a := by
  change (a + -b) + b = a
  rw [add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]

theorem add_sub_cancel (a b : QRat) : (a + b) - b = a := by
  change (a + b) + -b = a
  rw [add_assoc, add_neg_cancel, add_zero]

theorem sub_eq_add_neg (a b : QRat) : a - b = a + (-b) := rfl

theorem mul_sub (a b c : QRat) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : QRat) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem abs_sub_le (a b c : QRat) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_assoc, ← add_assoc (-b) b (-c), add_comm (-b) b, add_neg_cancel, zero_add]
  rw [heq]
  exact abs_add (a - b) (b - c)

theorem ofNat_div_eq_mk (a : Nat) (b : Nat) (hb : 0 < b) :
    ofNat a / ofNat b = mk (a : Int) b hb := by
  apply Quotient.sound
  show RawRat.equiv (RawRat.mul (RawRat.ofNat a) (RawRat.inv (RawRat.ofNat b))) ⟨↑a, b, hb⟩
  unfold RawRat.equiv RawRat.mul RawRat.inv RawRat.ofNat
  simp [hb]

end QRat

/-! ### 2. Real numbers `Real` via Cauchy sequences of `QRat` -/

structure CauchySeq where
  seq : Nat → QRat
  is_cauchy : ∀ ε : QRat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    QRat.abs (seq m - seq n) ≤ ε

namespace CauchySeq

def equiv (a b : CauchySeq) : Prop :=
  ∀ ε : QRat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → QRat.abs (a.seq n - b.seq n) ≤ ε

theorem equiv_refl (a : CauchySeq) : equiv a a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [QRat.sub_self, QRat.abs_of_nonneg (QRat.le_refl 0)]
  exact QRat.le_of_lt hε

theorem equiv_symm {a b : CauchySeq} (h : equiv a b) : equiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [QRat.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CauchySeq} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hab (ε / 2) (QRat.half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hbc (ε / 2) (QRat.half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  calc QRat.abs (a.seq n - c.seq n)
      ≤ QRat.abs (a.seq n - b.seq n) + QRat.abs (b.seq n - c.seq n) := QRat.abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := QRat.add_le_add h1 h2
    _ = ε := QRat.half_add_half ε

def setoid : Setoid CauchySeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def const (q : QRat) : CauchySeq where
  seq := fun _ => q
  is_cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by
    rw [QRat.sub_self, QRat.abs_of_nonneg (QRat.le_refl 0)]
    exact QRat.le_of_lt hε⟩

def le (a b : CauchySeq) : Prop :=
  ∀ ε : QRat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

def lt (a b : CauchySeq) : Prop :=
  ∃ δ : QRat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n + δ ≤ b.seq n

private theorem thirds_sum (ε : QRat) : ε / 3 + ε / 3 + ε / 3 = ε := by
  change ε * QRat.inv 3 + ε * QRat.inv 3 + ε * QRat.inv 3 = ε
  rw [← QRat.left_distrib, ← QRat.left_distrib]
  have h3i : QRat.inv (3 : QRat) + QRat.inv (3 : QRat) + QRat.inv (3 : QRat) = 1 := by
    apply Quotient.sound
    show RawRat.equiv
      (RawRat.add (RawRat.add (RawRat.inv (RawRat.ofNat 3)) (RawRat.inv (RawRat.ofNat 3)))
        (RawRat.inv (RawRat.ofNat 3)))
      (RawRat.ofNat 1)
    unfold RawRat.equiv RawRat.add RawRat.inv RawRat.ofNat
    decide
  rw [h3i, QRat.mul_one]

theorem le_congr {a₁ a₂ b₁ b₂ : CauchySeq} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ ↔ le a₂ b₂ := by
  have dir : ∀ {x₁ x₂ y₁ y₂ : CauchySeq}, equiv x₁ x₂ → equiv y₁ y₂ → le x₁ y₁ → le x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy hle ε hε
    have hε3 : 0 < ε / 3 := QRat.div_pos hε (QRat.ofNat_pos (Nat.zero_lt_succ 2))
    obtain ⟨N₁, h1⟩ := hx (ε / 3) hε3
    obtain ⟨N₂, h2⟩ := hy (ε / 3) hε3
    obtain ⟨N₃, h3⟩ := hle (ε / 3) hε3
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have s1 := (QRat.abs_le.mp (h1 n hn1)).1
    have s2 := (QRat.abs_le.mp (h2 n hn2)).2
    have s3 := h3 n hn3
    have t1 : x₂.seq n ≤ x₁.seq n + ε / 3 := by
      have := QRat.add_le_add_right s1 (x₂.seq n + ε / 3)
      have hl : -(ε / 3) + (x₂.seq n + ε / 3) = x₂.seq n := by
        rw [QRat.add_comm (x₂.seq n), ← QRat.add_assoc, QRat.add_comm (-(ε/3)), QRat.add_neg_cancel, QRat.zero_add]
      have hr : (x₁.seq n - x₂.seq n) + (x₂.seq n + ε / 3) = x₁.seq n + ε / 3 := by
        rw [← QRat.add_assoc, QRat.sub_add_cancel]
      rw [hl, hr] at this; exact this
    have t2 : y₁.seq n ≤ y₂.seq n + ε / 3 := by
      have := QRat.add_le_add_right s2 (y₂.seq n)
      rw [QRat.sub_add_cancel, QRat.add_comm (ε / 3)] at this; exact this
    have t3 : x₂.seq n ≤ y₂.seq n + (ε / 3 + ε / 3 + ε / 3) := by
      have u1 := QRat.le_trans t1 (QRat.add_le_add_right s3 (ε / 3))
      have u2 := QRat.le_trans u1 (QRat.add_le_add_right (QRat.add_le_add_right t2 (ε / 3)) (ε / 3))
      rw [QRat.add_assoc, QRat.add_assoc, ← QRat.add_assoc (ε / 3) (ε / 3)] at u2
      exact u2
    rw [thirds_sum] at t3
    exact t3
  exact ⟨dir ha hb, dir (equiv_symm ha) (equiv_symm hb)⟩

theorem lt_congr {a₁ a₂ b₁ b₂ : CauchySeq} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    lt a₁ b₁ ↔ lt a₂ b₂ := by
  have dir : ∀ {x₁ x₂ y₁ y₂ : CauchySeq}, equiv x₁ x₂ → equiv y₁ y₂ → lt x₁ y₁ → lt x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy ⟨δ, hδ, N₃, h3⟩
    have hδ3 : 0 < δ / 3 := QRat.div_pos hδ (QRat.ofNat_pos (Nat.zero_lt_succ 2))
    obtain ⟨N₁, h1⟩ := hx (δ / 3) hδ3
    obtain ⟨N₂, h2⟩ := hy (δ / 3) hδ3
    refine ⟨δ / 3, hδ3, max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have s1 := (QRat.abs_le.mp (h1 n hn1)).1
    have s2 := (QRat.abs_le.mp (h2 n hn2)).2
    have s3 := h3 n hn3
    have t1 : x₂.seq n ≤ x₁.seq n + δ / 3 := by
      have := QRat.add_le_add_right s1 (x₂.seq n + δ / 3)
      have hl : -(δ / 3) + (x₂.seq n + δ / 3) = x₂.seq n := by
        rw [QRat.add_comm (x₂.seq n), ← QRat.add_assoc, QRat.add_comm (-(δ/3)), QRat.add_neg_cancel, QRat.zero_add]
      have hr : (x₁.seq n - x₂.seq n) + (x₂.seq n + δ / 3) = x₁.seq n + δ / 3 := by
        rw [← QRat.add_assoc, QRat.sub_add_cancel]
      rw [hl, hr] at this; exact this
    have t2 : y₁.seq n ≤ y₂.seq n + δ / 3 := by
      have := QRat.add_le_add_right s2 (y₂.seq n)
      rw [QRat.sub_add_cancel, QRat.add_comm (δ / 3)] at this; exact this
    have u1 : x₂.seq n + (δ / 3 + δ / 3) ≤ x₁.seq n + δ := by
      have := QRat.add_le_add_right t1 (δ / 3 + δ / 3)
      rw [QRat.add_assoc, ← QRat.add_assoc (δ / 3) (δ / 3), thirds_sum] at this
      exact this
    have u2 := QRat.le_trans u1 (QRat.le_trans s3 t2)
    have u3 := QRat.add_le_add_right u2 (-(δ / 3))
    have hl : (x₂.seq n + (δ / 3 + δ / 3)) + -(δ / 3) = x₂.seq n + δ / 3 := by
      rw [QRat.add_assoc, QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    have hr : (y₂.seq n + δ / 3) + -(δ / 3) = y₂.seq n := by
      rw [QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    rw [hl, hr] at u3
    exact u3
  exact ⟨dir ha hb, dir (equiv_symm ha) (equiv_symm hb)⟩

end CauchySeq

abbrev Real := Quotient CauchySeq.setoid

namespace Real

def ofRat (q : QRat) : Real := Quotient.mk CauchySeq.setoid (CauchySeq.const q)
def zero : Real := ofRat 0
def one : Real := ofRat 1

def le : Real → Real → Prop :=
  Quotient.lift₂ CauchySeq.le (fun _ _ _ _ ha hb => propext (CauchySeq.le_congr ha hb))

def lt : Real → Real → Prop :=
  Quotient.lift₂ CauchySeq.lt (fun _ _ _ _ ha hb => propext (CauchySeq.lt_congr ha hb))

instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩

theorem le_refl (x : Real) : x ≤ x := by
  induction x using Quotient.ind with | _ a =>
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have := QRat.add_le_add_right (QRat.le_of_lt hε) (a.seq n)
  rw [QRat.zero_add, QRat.add_comm] at this
  exact this

theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (QRat.half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) (QRat.half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have s1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have s3 := QRat.le_trans s1 (QRat.add_le_add_right s2 (ε / 2))
  rw [QRat.add_assoc, QRat.half_add_half] at s3
  exact s3

instance : Trans (· ≤ · : Real → Real → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h1 ε hε
  obtain ⟨N₂, hN₂⟩ := h2 ε hε
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have s1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [QRat.abs_le]
  constructor
  · have := QRat.add_le_add_right s2 (-(b.seq n) + -ε)
    have hl : b.seq n + (-b.seq n + -ε) = -ε := by
      rw [← QRat.add_assoc, QRat.add_neg_cancel, QRat.zero_add]
    have hr : (a.seq n + ε) + (-b.seq n + -ε) = a.seq n - b.seq n := by
      rw [QRat.add_comm (-b.seq n), ← QRat.add_assoc, QRat.add_assoc (a.seq n),
          QRat.add_neg_cancel, QRat.add_zero]; rfl
    rw [hl, hr] at this; exact this
  · have := QRat.add_le_add_right s1 (-b.seq n)
    have hr : (b.seq n + ε) + -b.seq n = ε := by
      rw [QRat.add_comm (b.seq n), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    rw [hr] at this; exact this

private theorem not_le_gives_inf {u v : CauchySeq} (hnot : ¬CauchySeq.le u v) :
    ∃ ε : QRat, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ v.seq n + ε < u.seq n :=
  Classical.byContradiction fun hall => by
    apply hnot
    intro ε hε
    exact Classical.byContradiction fun hne => by
      apply hall
      refine ⟨ε, hε, fun N => Classical.byContradiction fun hne2 => ?_⟩
      apply hne
      refine ⟨N, fun n hn => Classical.byContradiction fun hne3 => ?_⟩
      apply hne2
      refine ⟨n, hn, ?_⟩
      rcases QRat.le_total (v.seq n + ε) (u.seq n) with hle | hge
      · exact QRat.lt_iff_le_not_le.mpr ⟨hle, hne3⟩
      · exact absurd hge hne3

theorem lt_iff_le_not_le {x y : Real} : x < y ↔ x ≤ y ∧ ¬(y ≤ x) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  constructor
  · rintro ⟨δ, hδ, N, hN⟩
    constructor
    · intro ε hε
      refine ⟨N, fun n hn => ?_⟩
      have s1 := hN n hn
      have s2 : a.seq n ≤ a.seq n + δ := by
        have := QRat.add_le_add_right (QRat.le_of_lt hδ) (a.seq n)
        rw [QRat.zero_add, QRat.add_comm] at this; exact this
      have s3 : b.seq n ≤ b.seq n + ε := by
        have := QRat.add_le_add_right (QRat.le_of_lt hε) (b.seq n)
        rw [QRat.zero_add, QRat.add_comm] at this; exact this
      exact QRat.le_trans s2 (QRat.le_trans s1 s3)
    · intro hba
      obtain ⟨M, hM⟩ := hba (δ / 2) (QRat.half_pos hδ)
      let n := max N M
      have s1 := hN n (Nat.le_max_left _ _)
      have s2 := hM n (Nat.le_max_right _ _)
      have s3 := QRat.le_trans s1 s2
      have s4 := QRat.add_le_add_right s3 (-a.seq n)
      have hl : (a.seq n + δ) + -a.seq n = δ := by
        rw [QRat.add_comm (a.seq n), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
      have hr : (a.seq n + δ / 2) + -a.seq n = δ / 2 := by
        rw [QRat.add_comm (a.seq n), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
      rw [hl, hr] at s4
      have hlt : δ / 2 < δ := by
        have := QRat.add_lt_add_right (QRat.half_pos hδ) (δ / 2)
        rw [QRat.zero_add, QRat.half_add_half] at this; exact this
      exact (QRat.lt_iff_le_not_le.mp hlt).2 s4
  · rintro ⟨_, hnot⟩
    obtain ⟨ε, hε, hinf⟩ := not_le_gives_inf hnot
    have hε3 : 0 < ε / 3 := QRat.div_pos hε (QRat.ofNat_pos (Nat.zero_lt_succ 2))
    obtain ⟨Na, hNa⟩ := a.is_cauchy (ε / 3) hε3
    obtain ⟨Nb, hNb⟩ := b.is_cauchy (ε / 3) hε3
    obtain ⟨n₀, hn₀, hlt₀⟩ := hinf (max Na Nb)
    refine ⟨ε / 3, hε3, max Na Nb, fun n hn => ?_⟩
    have ha1 := (QRat.abs_le.mp (hNa n n₀ (Nat.le_trans (Nat.le_max_left _ _) hn)
      (Nat.le_trans (Nat.le_max_left _ _) hn₀))).2
    have hb1 := (QRat.abs_le.mp (hNb n₀ n (Nat.le_trans (Nat.le_max_right _ _) hn₀)
      (Nat.le_trans (Nat.le_max_right _ _) hn))).2
    have t1 : a.seq n ≤ a.seq n₀ + ε / 3 := by
      have := QRat.add_le_add_right ha1 (a.seq n₀)
      rw [QRat.sub_add_cancel, QRat.add_comm (ε / 3)] at this; exact this
    have t2 : b.seq n₀ ≤ b.seq n + ε / 3 := by
      have := QRat.add_le_add_right hb1 (b.seq n)
      rw [QRat.sub_add_cancel, QRat.add_comm (ε / 3)] at this; exact this
    have h3thirds : ε / 3 + ε / 3 + ε / 3 = ε := by
      change ε * QRat.inv 3 + ε * QRat.inv 3 + ε * QRat.inv 3 = ε
      rw [← QRat.left_distrib, ← QRat.left_distrib]
      have h3i : QRat.inv (3 : QRat) + QRat.inv (3 : QRat) + QRat.inv (3 : QRat) = 1 := by
        apply Quotient.sound
        show RawRat.equiv
          (RawRat.add (RawRat.add (RawRat.inv (RawRat.ofNat 3)) (RawRat.inv (RawRat.ofNat 3)))
            (RawRat.inv (RawRat.ofNat 3)))
          (RawRat.ofNat 1)
        unfold RawRat.equiv RawRat.add RawRat.inv RawRat.ofNat
        decide
      rw [h3i, QRat.mul_one]
    have u1 : a.seq n + (ε / 3 + ε / 3) ≤ a.seq n₀ + ε := by
      have := QRat.add_le_add_right t1 (ε / 3 + ε / 3)
      rw [QRat.add_assoc, ← QRat.add_assoc (ε / 3) (ε / 3), h3thirds] at this
      exact this
    have u2 := QRat.le_trans u1 (QRat.le_trans (QRat.le_of_lt hlt₀) t2)
    have u3 := QRat.add_le_add_right u2 (-(ε / 3))
    have hl : (a.seq n + (ε / 3 + ε / 3)) + -(ε / 3) = a.seq n + ε / 3 := by
      rw [QRat.add_assoc, QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    have hr : (b.seq n + ε / 3) + -(ε / 3) = b.seq n := by
      rw [QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    rw [hl, hr] at u3
    exact u3

private theorem quarter_add_quarter (ε : QRat) : ε / 4 + ε / 4 = ε / 2 := by
  change ε * QRat.inv 4 + ε * QRat.inv 4 = ε * QRat.inv 2
  rw [← QRat.left_distrib]; congr 1
  apply Quotient.sound
  show RawRat.equiv (RawRat.add (RawRat.inv (RawRat.ofNat 4)) (RawRat.inv (RawRat.ofNat 4))) (RawRat.inv (RawRat.ofNat 2))
  unfold RawRat.equiv RawRat.add RawRat.inv RawRat.ofNat; decide

theorem trichotomy (x y : Real) : x < y ∨ x = y ∨ y < x := by
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · exact Or.inr (Or.inl (le_antisymm hxy hyx))
    · exact Or.inl (lt_iff_le_not_le.mpr ⟨hxy, hyx⟩)
  · by_cases hyx : y ≤ x
    · exact Or.inr (Or.inr (lt_iff_le_not_le.mpr ⟨hyx, hxy⟩))
    · exfalso
      induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      obtain ⟨ε₁, hε₁, hinf1⟩ := not_le_gives_inf hxy
      obtain ⟨ε₂, hε₂, hinf2⟩ := not_le_gives_inf hyx
      letI := Classical.propDecidable
      let ε := if ε₁ ≤ ε₂ then ε₁ else ε₂
      have hε : 0 < ε := by dsimp [ε]; split <;> assumption
      have hε_le1 : ε ≤ ε₁ := by
        dsimp [ε]; split
        · exact QRat.le_refl _
        · rename_i h; exact (QRat.le_total ε₁ ε₂).resolve_left h
      have hε_le2 : ε ≤ ε₂ := by
        dsimp [ε]; split
        · assumption
        · exact QRat.le_refl _
      have hε4 : 0 < ε / 4 := QRat.div_pos hε (QRat.ofNat_pos (Nat.zero_lt_succ 3))
      obtain ⟨Na, hNa⟩ := a.is_cauchy (ε / 4) hε4
      obtain ⟨Nb, hNb⟩ := b.is_cauchy (ε / 4) hε4
      obtain ⟨m, hm, hbm⟩ := hinf1 (max Na Nb)
      obtain ⟨n, hn, han⟩ := hinf2 (max Na Nb)
      have ha_diff := (QRat.abs_le.mp (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm)
        (Nat.le_trans (Nat.le_max_left _ _) hn))).2
      have hb_diff := (QRat.abs_le.mp (hNb n m (Nat.le_trans (Nat.le_max_right _ _) hn)
        (Nat.le_trans (Nat.le_max_right _ _) hm))).2
      have s1 : b.seq m + ε < a.seq m :=
        QRat.lt_of_le_of_lt (by have := QRat.add_le_add_right hε_le1 (b.seq m); rw [QRat.add_comm, QRat.add_comm ε₁] at this; exact this) hbm
      have s2 : a.seq n + ε < b.seq n :=
        QRat.lt_of_le_of_lt (by have := QRat.add_le_add_right hε_le2 (a.seq n); rw [QRat.add_comm, QRat.add_comm ε₂] at this; exact this) han
      have s3 : (b.seq m + ε) + (a.seq n + ε) < a.seq m + b.seq n := by
        have u1 := QRat.add_lt_add_right s1 (a.seq n + ε)
        have u2 := QRat.add_lt_add_right s2 (a.seq m)
        rw [QRat.add_comm (a.seq n + ε) (a.seq m), QRat.add_comm (b.seq n) (a.seq m)] at u2
        exact QRat.lt_trans u1 u2
      have s4 : (a.seq m - a.seq n) + (b.seq n - b.seq m) ≤ ε / 4 + ε / 4 :=
        QRat.add_le_add ha_diff hb_diff
      have hle_sum : a.seq m + b.seq n ≤ (b.seq m + a.seq n) + (ε / 4 + ε / 4) := by
        have := QRat.add_le_add_right s4 (b.seq m + a.seq n)
        have hl : ((a.seq m - a.seq n) + (b.seq n - b.seq m)) + (b.seq m + a.seq n) = a.seq m + b.seq n := by
          rw [QRat.sub_eq_add_neg, QRat.sub_eq_add_neg]
          have e1 : (a.seq m + -a.seq n) + (b.seq n + -b.seq m) + (b.seq m + a.seq n) =
                    a.seq m + b.seq n + (a.seq n + -a.seq n) + (b.seq m + -b.seq m) := by ac_rfl
          rw [e1, QRat.add_neg_cancel, QRat.add_neg_cancel, QRat.add_zero, QRat.add_zero]
        rw [hl, QRat.add_comm (ε / 4 + ε / 4)] at this; exact this
      have hcomb := QRat.lt_of_lt_of_le s3 hle_sum
      have hl2 : (b.seq m + ε) + (a.seq n + ε) = (b.seq m + a.seq n) + (ε + ε) := by ac_rfl
      rw [hl2] at hcomb
      have hcomb2 := QRat.add_lt_add_right hcomb (-(b.seq m + a.seq n))
      rw [QRat.add_comm (b.seq m + a.seq n), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero,
          QRat.add_comm (b.seq m + a.seq n), QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero] at hcomb2
      have hq : ε / 4 + ε / 4 ≤ ε + ε := by
        rw [quarter_add_quarter]
        have h1 : ε / 2 ≤ ε := by
          have := QRat.add_le_add_right (QRat.le_of_lt (QRat.half_pos hε)) (ε / 2)
          rw [QRat.zero_add, QRat.half_add_half] at this; exact this
        have h2 : ε ≤ ε + ε := by
          have := QRat.add_le_add_right (QRat.le_of_lt hε) ε
          rw [QRat.zero_add] at this; exact this
        exact QRat.le_trans h1 h2
      exact (QRat.lt_iff_le_not_le.mp hcomb2).2 hq

theorem ofRat_le_ofRat {a b : QRat} : ofRat a ≤ ofRat b ↔ a ≤ b := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hlt : b < a := QRat.lt_iff_le_not_le.mpr ⟨(QRat.le_total a b).resolve_left hnot, hnot⟩
      have hpos : 0 < a - b := by
        have := QRat.add_lt_add_right hlt (-b)
        rw [QRat.add_neg_cancel] at this; exact this
      obtain ⟨N, hN⟩ := h ((a - b) / 2) (QRat.half_pos hpos)
      have s : a ≤ b + (a - b) / 2 := hN N (Nat.le_refl _)
      have s2 := QRat.add_le_add_right s (-b)
      rw [QRat.add_comm b, QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero] at s2
      have hlt2 : (a - b) / 2 < a - b := by
        have := QRat.add_lt_add_right (QRat.half_pos hpos) ((a - b) / 2)
        rw [QRat.zero_add, QRat.half_add_half] at this; exact this
      exact (QRat.lt_iff_le_not_le.mp hlt2).2 s2
  · intro h ε hε
    refine ⟨0, fun _ _ => ?_⟩
    have s := QRat.add_le_add_right (QRat.le_of_lt hε) b
    rw [QRat.zero_add, QRat.add_comm] at s
    exact QRat.le_trans h s

theorem ofRat_lt_ofRat {a b : QRat} : ofRat a < ofRat b ↔ a < b := by
  rw [lt_iff_le_not_le, QRat.lt_iff_le_not_le, ofRat_le_ofRat, ofRat_le_ofRat]

/-- Convergence of a rational sequence `f : Nat → QRat` to a real number `α : Real`. -/
def TendstoRat (f : Nat → QRat) (α : Real) : Prop :=
  ∀ ε : QRat, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k →
    α ≤ ofRat (f k + ε) ∧ ofRat (f k - ε) ≤ α

theorem tendstoRat_const (q : QRat) : TendstoRat (fun _ => q) (ofRat q) := by
  intro ε hε
  refine ⟨0, fun _ _ => ⟨?_, ?_⟩⟩
  · rw [ofRat_le_ofRat]
    have := QRat.add_le_add_right (QRat.le_of_lt hε) q
    rw [QRat.zero_add, QRat.add_comm] at this; exact this
  · rw [ofRat_le_ofRat]
    have := QRat.add_le_add_right (QRat.le_of_lt hε) (q - ε)
    rw [QRat.zero_add, QRat.add_comm, QRat.sub_add_cancel] at this; exact this

theorem exists_rat_between {x y : Real} (h : x < y) : ∃ q : QRat, x < ofRat q ∧ ofRat q < y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  obtain ⟨δ, hδ, N, hN⟩ := h
  have hδ4 : 0 < δ / 4 := QRat.div_pos hδ (QRat.ofNat_pos (Nat.zero_lt_succ 3))
  obtain ⟨Na, hNa⟩ := a.is_cauchy (δ / 4) hδ4
  obtain ⟨Nb, hNb⟩ := b.is_cauchy (δ / 4) hδ4
  let m := max N (max Na Nb)
  let q := a.seq m + δ / 2
  refine ⟨q, ?_, ?_⟩
  · refine ⟨δ / 4, hδ4, m, fun n hn => ?_⟩
    have ha := (QRat.abs_le.mp (hNa n m (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2
    have t1 : a.seq n ≤ a.seq m + δ / 4 := by
      have := QRat.add_le_add_right ha (a.seq m)
      rw [QRat.sub_add_cancel, QRat.add_comm (δ / 4)] at this; exact this
    have t2 := QRat.add_le_add_right t1 (δ / 4)
    have h4 : δ / 4 + δ / 4 = δ / 2 := by
      change δ * QRat.inv 4 + δ * QRat.inv 4 = δ * QRat.inv 2
      rw [← QRat.left_distrib]; congr 1
      apply Quotient.sound
      show RawRat.equiv (RawRat.add (RawRat.inv (RawRat.ofNat 4)) (RawRat.inv (RawRat.ofNat 4))) (RawRat.inv (RawRat.ofNat 2))
      unfold RawRat.equiv RawRat.add RawRat.inv RawRat.ofNat; decide
    rw [QRat.add_assoc, h4] at t2
    exact t2
  · refine ⟨δ / 4, hδ4, m, fun n hn => ?_⟩
    have hb := (QRat.abs_le.mp (hNb m n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _) |> fun t => Nat.le_trans t hn))).2
    have t1 : b.seq m ≤ b.seq n + δ / 4 := by
      have := QRat.add_le_add_right hb (b.seq n)
      rw [QRat.sub_add_cancel, QRat.add_comm (δ / 4)] at this; exact this
    have hm := hN m (Nat.le_max_left _ _)
    have h4 : δ / 2 + δ / 4 + δ / 4 = δ := by
      change δ * QRat.inv 2 + δ * QRat.inv 4 + δ * QRat.inv 4 = δ
      rw [← QRat.left_distrib, ← QRat.left_distrib]
      have : QRat.inv (2 : QRat) + QRat.inv (4 : QRat) + QRat.inv (4 : QRat) = 1 := by
        apply Quotient.sound
        show RawRat.equiv
          (RawRat.add (RawRat.add (RawRat.inv (RawRat.ofNat 2)) (RawRat.inv (RawRat.ofNat 4)))
            (RawRat.inv (RawRat.ofNat 4)))
          (RawRat.ofNat 1)
        unfold RawRat.equiv RawRat.add RawRat.inv RawRat.ofNat; decide
      rw [this, QRat.mul_one]
    have u1 : (a.seq m + δ / 2 + δ / 4) + δ / 4 ≤ b.seq n + δ / 4 := by
      rw [QRat.add_assoc, QRat.add_assoc, ← QRat.add_assoc (δ / 2), h4]
      exact QRat.le_trans hm t1
    have u2 := QRat.add_le_add_right u1 (-(δ / 4))
    have hl : (a.seq m + δ / 2 + δ / 4) + δ / 4 + -(δ / 4) = a.seq m + δ / 2 + δ / 4 := by
      rw [QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    have hr : b.seq n + δ / 4 + -(δ / 4) = b.seq n := by
      rw [QRat.add_assoc, QRat.add_neg_cancel, QRat.add_zero]
    rw [hl, hr] at u2
    exact u2

end Real

end MO512552
