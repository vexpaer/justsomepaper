/-
  PTRTStability/QRatField.lean
  Exact quotient rationals RatQ (Quotient of QRat by cross-multiplication),
  forming a full OrderedField, plus homomorphic embedding RatQ.mk.
-/


import PTRTStability.Algebra


namespace PTRTStability


namespace QRat


def eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)


theorem eqv_refl (a : QRat) : eqv a a := rfl
theorem eqv_symm {a b : QRat} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : QRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb_ne : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_left hb_ne
  calc (b.den : Int) * (a.num * (c.den : Int))
      = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = (b.den : Int) * (c.num * (a.den : Int)) := by ac_rfl


instance instSetoid : Setoid QRat where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩


theorem norm_eqv (n : Int) (d : Nat) (hd : 0 < d) :
    (norm n d hd).num * (d : Int) = n * ((norm n d hd).den : Int) := by
  unfold norm
  by_cases hn : (n == 0) = true
  · simp [hn]
    have h0 : n = 0 := by cases n <;> simp_all
    simp [h0]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd n.natAbs d
    have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hd_dvd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hn_dvd : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
    cases hd_dvd with | intro kd hkd =>
    cases hn_dvd with | intro kn hkn =>
    have hg_ne : (g : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg)
    have h1 : n / (g : Int) = kn := by rw [hkn, Int.mul_ediv_cancel_left kn hg_ne]
    have h2 : d / g = kd := by rw [hkd, Nat.mul_div_cancel_left kd hg]
    change (n / (g : Int)) * (d : Int) = n * ((d / g : Nat) : Int)
    rw [h1, h2, hkd, hkn]
    simp only [Int.natCast_mul]
    ac_rfl


theorem den_ne_zero (a : QRat) : (a.den : Int) ≠ 0 :=
  Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a.den_pos)


theorem add_eqv_raw (a b : QRat) :
    (a + b).num * ((a.den : Int) * (b.den : Int)) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) := by
  have h := norm_eqv (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)
  change (add a b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((add a b).den : Int)
  rw [Int.natCast_mul] at h
  exact h


theorem mul_eqv_raw (a b : QRat) :
    (a * b).num * ((a.den : Int) * (b.den : Int)) =
    (a.num * b.num) * ((a * b).den : Int) := by
  have h := norm_eqv (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
  change (mul a b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((mul a b).den : Int)
  rw [Int.natCast_mul] at h
  exact h


end QRat


/-- Quotient rationals for clean OrderedField laws. -/
def RatQ : Type := Quotient QRat.instSetoid


namespace RatQ


def mk (a : QRat) : RatQ := Quotient.mk QRat.instSetoid a


theorem lift_eqv {a b : QRat} (h : QRat.eqv a b) : mk a = mk b :=
  Quotient.sound h


def zero : RatQ := mk 0
def one : RatQ := mk 1
def neg : RatQ → RatQ :=
  Quotient.lift (fun a => mk (-a)) fun a b h => lift_eqv (by
    change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    have h' : a.num * (b.den : Int) = b.num * (a.den : Int) := h
    rw [Int.neg_mul, Int.neg_mul, h'])


def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => mk (a + b)) fun a1 b1 a2 b2 ha hb => lift_eqv (by
    change (a1 + b1).num * ((a2 + b2).den : Int) = (a2 + b2).num * ((a1 + b1).den : Int)
    have h1 := QRat.add_eqv_raw a1 b1
    have h2 := QRat.add_eqv_raw a2 b2
    have hd : ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero (QRat.den_ne_zero a1) (QRat.den_ne_zero b1))
                      (Int.mul_ne_zero (QRat.den_ne_zero a2) (QRat.den_ne_zero b2))
    apply Int.eq_of_mul_eq_mul_left hd
    have ha' : a1.num * (a2.den : Int) = a2.num * (a1.den : Int) := ha
    have hb' : b1.num * (b2.den : Int) = b2.num * (b1.den : Int) := hb
    calc ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) *
          ((a1 + b1).num * ((a2 + b2).den : Int))
        = ((a1 + b1).num * ((a1.den : Int) * (b1.den : Int))) * ((a2.den : Int) * (b2.den : Int)) * ((a2 + b2).den : Int) := by ac_rfl
      _ = (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a1 + b1).den : Int) *
            ((a2.den : Int) * (b2.den : Int)) * ((a2 + b2).den : Int) := by rw [h1]
      _ = ((a1.num * (a2.den : Int)) * (b1.den : Int) * (b2.den : Int) +
            (b1.num * (b2.den : Int)) * (a1.den : Int) * (a2.den : Int)) *
            ((a1 + b1).den : Int) * ((a2 + b2).den : Int) := by
            simp only [Int.add_mul]; ac_rfl
      _ = ((a2.num * (a1.den : Int)) * (b1.den : Int) * (b2.den : Int) +
            (b2.num * (b1.den : Int)) * (a1.den : Int) * (a2.den : Int)) *
            ((a1 + b1).den : Int) * ((a2 + b2).den : Int) := by rw [ha', hb']
      _ = (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a2 + b2).den : Int) *
            ((a1.den : Int) * (b1.den : Int)) * ((a1 + b1).den : Int) := by
            simp only [Int.add_mul]; ac_rfl
      _ = ((a2 + b2).num * ((a2.den : Int) * (b2.den : Int))) *
            ((a1.den : Int) * (b1.den : Int)) * ((a1 + b1).den : Int) := by rw [← h2]
      _ = ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) *
            ((a2 + b2).num * ((a1 + b1).den : Int)) := by ac_rfl)


def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => mk (a * b)) fun a1 b1 a2 b2 ha hb => lift_eqv (by
    change (a1 * b1).num * ((a2 * b2).den : Int) = (a2 * b2).num * ((a1 * b1).den : Int)
    have h1 := QRat.mul_eqv_raw a1 b1
    have h2 := QRat.mul_eqv_raw a2 b2
    have hd : ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero (QRat.den_ne_zero a1) (QRat.den_ne_zero b1))
                      (Int.mul_ne_zero (QRat.den_ne_zero a2) (QRat.den_ne_zero b2))
    apply Int.eq_of_mul_eq_mul_left hd
    have ha' : a1.num * (a2.den : Int) = a2.num * (a1.den : Int) := ha
    have hb' : b1.num * (b2.den : Int) = b2.num * (b1.den : Int) := hb
    calc ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) *
          ((a1 * b1).num * ((a2 * b2).den : Int))
        = ((a1 * b1).num * ((a1.den : Int) * (b1.den : Int))) * ((a2.den : Int) * (b2.den : Int)) * ((a2 * b2).den : Int) := by ac_rfl
      _ = (a1.num * b1.num) * ((a1 * b1).den : Int) * ((a2.den : Int) * (b2.den : Int)) * ((a2 * b2).den : Int) := by rw [h1]
      _ = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) * ((a1 * b1).den : Int) * ((a2 * b2).den : Int) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) * ((a1 * b1).den : Int) * ((a2 * b2).den : Int) := by rw [ha', hb']
      _ = (a2.num * b2.num) * ((a2 * b2).den : Int) * ((a1.den : Int) * (b1.den : Int)) * ((a1 * b1).den : Int) := by ac_rfl
      _ = ((a2 * b2).num * ((a2.den : Int) * (b2.den : Int))) * ((a1.den : Int) * (b1.den : Int)) * ((a1 * b1).den : Int) := by rw [← h2]
      _ = ((a1.den : Int) * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) *
          ((a2 * b2).num * ((a1 * b1).den : Int)) := by ac_rfl)


def inv : RatQ → RatQ :=
  Quotient.lift (fun a => mk a.inv) fun a b h => lift_eqv (by
    change a.inv.num * (b.inv.den : Int) = b.inv.num * (a.inv.den : Int)
    have h' : a.num * (b.den : Int) = b.num * (a.den : Int) := h
    unfold QRat.inv
    by_cases ha0 : a.num = 0
    · have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h'
        exact (Int.mul_eq_zero.mp h'.symm).resolve_right (QRat.den_ne_zero a)
      simp [ha0, hb0]
    · have hb0 : b.num ≠ 0 := by
        intro hb; rw [hb, Int.zero_mul] at h'
        exact ha0 ((Int.mul_eq_zero.mp h').resolve_right (QRat.den_ne_zero b))
      have ha_b : ¬ (a.num == 0) = true := by intro hx; exact ha0 (beq_iff_eq.mp hx)
      have hb_b : ¬ (b.num == 0) = true := by intro hx; exact hb0 (beq_iff_eq.mp hx)
      have ha_bf : (a.num == 0) = false := Bool.eq_false_iff.mpr ha_b
      have hb_bf : (b.num == 0) = false := Bool.eq_false_iff.mpr hb_b
      have had : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
      have hbd : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
      have hsame_sign : (a.num > 0 ↔ b.num > 0) := by
        constructor <;> intro hp
        · have hpos : (0 : Int) < a.num * (b.den : Int) := Int.mul_pos hp hbd
          rw [h'] at hpos
          exact Classical.byContradiction fun hnb => by
            have hle : b.num * (a.den : Int) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt hnb) (Int.le_of_lt had)
            omega
        · have hpos : (0 : Int) < b.num * (a.den : Int) := Int.mul_pos hp had
          rw [← h'] at hpos
          exact Classical.byContradiction fun hna => by
            have hle : a.num * (b.den : Int) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt hna) (Int.le_of_lt hbd)
            omega
      by_cases hap : a.num > 0
      · have hbp : b.num > 0 := hsame_sign.mp hap
        simp [ha_bf, hb_bf, hap, hbp]
        have ha_abs : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hap)
        have hb_abs : (b.num.natAbs : Int) = b.num := Int.natAbs_of_nonneg (Int.le_of_lt hbp)
        change (a.den : Int) * (b.num.natAbs : Int) = (b.den : Int) * (a.num.natAbs : Int)
        rw [ha_abs, hb_abs]
        calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
          _ = a.num * (b.den : Int) := h'.symm
          _ = (b.den : Int) * a.num := Int.mul_comm _ _
      · have hbp : ¬ b.num > 0 := fun x => hap (hsame_sign.mpr x)
        simp [ha_bf, hb_bf, hap, hbp]
        have han : a.num ≤ 0 := Int.le_of_not_gt hap
        have hbn : b.num ≤ 0 := Int.le_of_not_gt hbp
        have ha_abs : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos han
        have hb_abs : (b.num.natAbs : Int) = -b.num := Int.ofNat_natAbs_of_nonpos hbn
        change (-(a.den : Int)) * (b.num.natAbs : Int) = (-(b.den : Int)) * (a.num.natAbs : Int)
        rw [ha_abs, hb_abs]
        simp only [Int.neg_mul, Int.mul_neg]
        simp only [Int.neg_neg]
        calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
          _ = a.num * (b.den : Int) := h'.symm
          _ = (b.den : Int) * a.num := Int.mul_comm _ _)


def sub (a b : RatQ) : RatQ := add a (neg b)
def div (a b : RatQ) : RatQ := mul a (inv b)


def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun a b => a ≤ b) fun a1 b1 a2 b2 ha hb => propext (by
    change a1.num * (b1.den : Int) ≤ b1.num * (a1.den : Int) ↔
           a2.num * (b2.den : Int) ≤ b2.num * (a2.den : Int)
    have hd1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr a2.den_pos) (Int.natCast_pos.mpr b2.den_pos)
    have hd2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr a1.den_pos) (Int.natCast_pos.mpr b1.den_pos)
    have ha' : a1.num * (a2.den : Int) = a2.num * (a1.den : Int) := ha
    have hb' : b1.num * (b2.den : Int) = b2.num * (b1.den : Int) := hb
    have hlhs : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
                (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
      calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * (b1.den : Int) * (b2.den : Int) := by ac_rfl
        _ = (a2.num * (a1.den : Int)) * (b1.den : Int) * (b2.den : Int) := by rw [ha']
        _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    have hrhs : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
                (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
      calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * (a1.den : Int) * (a2.den : Int) := by ac_rfl
        _ = (b2.num * (b1.den : Int)) * (a1.den : Int) * (a2.den : Int) := by rw [hb']
        _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    constructor <;> intro h
    · have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
      rw [hlhs, hrhs] at h'
      exact Int.le_of_mul_le_mul_right h' hd2
    · have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
      rw [← hlhs, ← hrhs] at h'
      exact Int.le_of_mul_le_mul_right h' hd1)


def lt (a b : RatQ) : Prop := le a b ∧ ¬ le b a


instance : Zero RatQ := ⟨zero⟩
instance : One RatQ := ⟨one⟩
instance : Neg RatQ := ⟨neg⟩
instance : Add RatQ := ⟨add⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩


theorem mk_add (a b : QRat) : mk a + mk b = mk (a + b) := rfl
theorem mk_sub (a b : QRat) : mk a - mk b = mk (a - b) := rfl
theorem mk_mul (a b : QRat) : mk a * mk b = mk (a * b) := rfl
theorem mk_neg (a : QRat) : -mk a = mk (-a) := rfl
theorem mk_le (a b : QRat) : mk a ≤ mk b ↔ a ≤ b := Iff.rfl
theorem mk_lt (a b : QRat) : mk a < mk b ↔ a < b := by
  change (a ≤ b ∧ ¬ b ≤ a) ↔ a < b
  change (a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧
          ¬ b.num * (a.den : Int) ≤ a.num * (b.den : Int)) ↔
         a.num * (b.den : Int) < b.num * (a.den : Int)
  omega






private theorem q_add_comm (a b : RatQ) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => lift_eqv ?_
  have h1 := QRat.add_eqv_raw x y
  have h2 := QRat.add_eqv_raw y x
  change (x + y).num * ((y + x).den : Int) = (y + x).num * ((x + y).den : Int)
  have hd : (x.den : Int) * (y.den : Int) ≠ 0 :=
    Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero y)
  apply Int.eq_of_mul_eq_mul_left hd
  calc (x.den : Int) * (y.den : Int) * ((x + y).num * ((y + x).den : Int))
      = ((x + y).num * ((x.den : Int) * (y.den : Int))) * ((y + x).den : Int) := by ac_rfl
    _ = (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x + y).den : Int) * ((y + x).den : Int) := by rw [h1]
    _ = (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((y + x).den : Int) * ((x + y).den : Int) := by
          rw [Int.add_comm (x.num * (y.den : Int))]; ac_rfl
    _ = ((y + x).num * ((y.den : Int) * (x.den : Int))) * ((x + y).den : Int) := by rw [← h2]
    _ = (x.den : Int) * (y.den : Int) * ((y + x).num * ((x + y).den : Int)) := by ac_rfl


private theorem q_add_assoc (a b c : RatQ) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => lift_eqv ?_
  change ((x + y) + z).num * ((x + (y + z)).den : Int) = (x + (y + z)).num * (((x + y) + z).den : Int)
  have hxy := QRat.add_eqv_raw x y
  have hyz := QRat.add_eqv_raw y z
  have hxy_z := QRat.add_eqv_raw (x + y) z
  have hx_yz := QRat.add_eqv_raw x (y + z)
  have hd : ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
            (((x + y).den : Int) * (z.den : Int)) * ((x.den : Int) * ((y + z).den : Int)) ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero y))
      (Int.mul_ne_zero (QRat.den_ne_zero y) (QRat.den_ne_zero z)))
      (Int.mul_ne_zero (QRat.den_ne_zero (x + y)) (QRat.den_ne_zero z)))
      (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero (y + z)))
  apply Int.eq_of_mul_eq_mul_left hd
  calc ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x + y).den : Int) * (z.den : Int)) * ((x.den : Int) * ((y + z).den : Int)) *
        (((x + y) + z).num * ((x + (y + z)).den : Int))
      = (((x + y) + z).num * (((x + y).den : Int) * (z.den : Int))) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y + z).den : Int)) * ((x + (y + z)).den : Int) := by ac_rfl
    _ = ((x + y).num * (z.den : Int) + z.num * ((x + y).den : Int)) * (((x + y) + z).den : Int) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y + z).den : Int)) * ((x + (y + z)).den : Int) := by rw [hxy_z]
    _ = (((x + y).num * ((x.den : Int) * (y.den : Int))) * (z.den : Int) +
         z.num * ((x + y).den : Int) * ((x.den : Int) * (y.den : Int))) *
        (((x + y) + z).den : Int) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y + z).den : Int)) * ((x + (y + z)).den : Int) := by
          simp only [Int.add_mul]; ac_rfl
    _ = ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
         z.num * ((x.den : Int) * (y.den : Int))) * ((x + y).den : Int) *
        (((x + y) + z).den : Int) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y + z).den : Int)) * ((x + (y + z)).den : Int) := by
          rw [hxy]; simp only [Int.add_mul]; ac_rfl
    _ = (x.num * ((y + z).den : Int) * ((y.den : Int) * (z.den : Int)) +
         ((y.num * (z.den : Int) + z.num * (y.den : Int)) * ((y + z).den : Int)) * (x.den : Int)) *
        ((x + y).den : Int) * (((x + y) + z).den : Int) *
        ((x.den : Int) * ((y.den : Int) * (z.den : Int))) * ((x + (y + z)).den : Int) := by
          simp only [Int.add_mul]; ac_rfl
    _ = (x.num * ((y + z).den : Int) * ((y.den : Int) * (z.den : Int)) +
         ((y + z).num * ((y.den : Int) * (z.den : Int))) * (x.den : Int)) *
        ((x + y).den : Int) * (((x + y) + z).den : Int) *
        ((x.den : Int) * ((y.den : Int) * (z.den : Int))) * ((x + (y + z)).den : Int) := by
          rw [← hyz]
    _ = (x.num * ((y + z).den : Int) + (y + z).num * (x.den : Int)) * ((x + (y + z)).den : Int) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x + y).den : Int) * (z.den : Int)) * (((x + y) + z).den : Int) := by
          simp only [Int.add_mul]; ac_rfl
    _ = ((x + (y + z)).num * ((x.den : Int) * ((y + z).den : Int))) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x + y).den : Int) * (z.den : Int)) * (((x + y) + z).den : Int) := by rw [← hx_yz]
    _ = ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x + y).den : Int) * (z.den : Int)) * ((x.den : Int) * ((y + z).den : Int)) *
        ((x + (y + z)).num * (((x + y) + z).den : Int)) := by ac_rfl


private theorem q_zero_add (a : RatQ) : (0 : RatQ) + a = a := by
  refine Quotient.inductionOn a fun x => lift_eqv ?_
  have h := QRat.add_eqv_raw 0 x
  change (0 + x).num * (x.den : Int) = x.num * ((0 + x).den : Int)
  have hx : ((0 : QRat).num) = 0 := rfl
  have hd0 : ((0 : QRat).den : Int) = 1 := rfl
  rw [hx, hd0, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul] at h
  exact h


private theorem q_add_neg_cancel (a : RatQ) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun x => lift_eqv ?_
  have h := QRat.add_eqv_raw x (-x)
  change (x + (-x)).num * (1 : Int) = (0 : Int) * ((x + (-x)).den : Int)
  have hn : (-x).num = -x.num := rfl
  have hd : (-x).den = x.den := rfl
  rw [hn, hd, Int.neg_mul, Int.add_right_neg, Int.zero_mul] at h
  have hdx : (x.den : Int) * (x.den : Int) ≠ 0 := Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero x)
  have hz : (x + (-x)).num = 0 := (Int.mul_eq_zero.mp h).resolve_right hdx
  rw [hz, Int.zero_mul, Int.zero_mul]


private theorem q_mul_comm (a b : RatQ) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => lift_eqv ?_
  have h1 := QRat.mul_eqv_raw x y
  have h2 := QRat.mul_eqv_raw y x
  change (x * y).num * ((y * x).den : Int) = (y * x).num * ((x * y).den : Int)
  have hd : (x.den : Int) * (y.den : Int) ≠ 0 := Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero y)
  apply Int.eq_of_mul_eq_mul_left hd
  calc (x.den : Int) * (y.den : Int) * ((x * y).num * ((y * x).den : Int))
      = ((x * y).num * ((x.den : Int) * (y.den : Int))) * ((y * x).den : Int) := by ac_rfl
    _ = (x.num * y.num) * ((x * y).den : Int) * ((y * x).den : Int) := by rw [h1]
    _ = (y.num * x.num) * ((y * x).den : Int) * ((x * y).den : Int) := by ac_rfl
    _ = ((y * x).num * ((y.den : Int) * (x.den : Int))) * ((x * y).den : Int) := by rw [← h2]
    _ = (x.den : Int) * (y.den : Int) * ((y * x).num * ((x * y).den : Int)) := by ac_rfl


private theorem q_mul_assoc (a b c : RatQ) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => lift_eqv ?_
  change ((x * y) * z).num * ((x * (y * z)).den : Int) = (x * (y * z)).num * (((x * y) * z).den : Int)
  have hxy := QRat.mul_eqv_raw x y
  have hyz := QRat.mul_eqv_raw y z
  have hxy_z := QRat.mul_eqv_raw (x * y) z
  have hx_yz := QRat.mul_eqv_raw x (y * z)
  have hd : ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
            (((x * y).den : Int) * (z.den : Int)) * ((x.den : Int) * ((y * z).den : Int)) ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero y))
      (Int.mul_ne_zero (QRat.den_ne_zero y) (QRat.den_ne_zero z)))
      (Int.mul_ne_zero (QRat.den_ne_zero (x * y)) (QRat.den_ne_zero z)))
      (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero (y * z)))
  apply Int.eq_of_mul_eq_mul_left hd
  calc ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x * y).den : Int) * (z.den : Int)) * ((x.den : Int) * ((y * z).den : Int)) *
        (((x * y) * z).num * ((x * (y * z)).den : Int))
      = (((x * y) * z).num * (((x * y).den : Int) * (z.den : Int))) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y * z).den : Int)) * ((x * (y * z)).den : Int) := by ac_rfl
    _ = ((x * y).num * z.num) * (((x * y) * z).den : Int) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y * z).den : Int)) * ((x * (y * z)).den : Int) := by rw [hxy_z]
    _ = ((x * y).num * ((x.den : Int) * (y.den : Int))) * z.num * (((x * y) * z).den : Int) *
        ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y * z).den : Int)) * ((x * (y * z)).den : Int) := by ac_rfl
    _ = (x.num * y.num) * ((x * y).den : Int) * z.num * (((x * y) * z).den : Int) *
        ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y * z).den : Int)) * ((x * (y * z)).den : Int) := by rw [hxy]
    _ = (x.num * ((y.num * z.num) * ((y * z).den : Int))) *
        ((x * y).den : Int) * (((x * y) * z).den : Int) * (x.den : Int) *
        ((y.den : Int) * (z.den : Int)) * ((x * (y * z)).den : Int) := by ac_rfl
    _ = (x.num * ((y * z).num * ((y.den : Int) * (z.den : Int)))) *
        ((x * y).den : Int) * (((x * y) * z).den : Int) * (x.den : Int) *
        ((y.den : Int) * (z.den : Int)) * ((x * (y * z)).den : Int) := by rw [← hyz]
    _ = (x.num * (y * z).num) * ((x * (y * z)).den : Int) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x * y).den : Int) * (z.den : Int)) * (((x * y) * z).den : Int) := by ac_rfl
    _ = ((x * (y * z)).num * ((x.den : Int) * ((y * z).den : Int))) *
        ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x * y).den : Int) * (z.den : Int)) * (((x * y) * z).den : Int) := by rw [← hx_yz]
    _ = ((x.den : Int) * (y.den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x * y).den : Int) * (z.den : Int)) * ((x.den : Int) * ((y * z).den : Int)) *
        ((x * (y * z)).num * (((x * y) * z).den : Int)) := by ac_rfl


private theorem q_one_mul (a : RatQ) : (1 : RatQ) * a = a := by
  refine Quotient.inductionOn a fun x => lift_eqv ?_
  have h := QRat.mul_eqv_raw 1 x
  change (1 * x).num * (x.den : Int) = x.num * ((1 * x).den : Int)
  have h1 : ((1 : QRat).num) = 1 := rfl
  have hd1 : ((1 : QRat).den : Int) = 1 := rfl
  rw [h1, hd1, Int.one_mul, Int.one_mul] at h
  exact h


private theorem q_left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => lift_eqv ?_
  change (x * (y + z)).num * ((x * y + x * z).den : Int) = (x * y + x * z).num * ((x * (y + z)).den : Int)
  have hyz := QRat.add_eqv_raw y z
  have hx_yz := QRat.mul_eqv_raw x (y + z)
  have hxy := QRat.mul_eqv_raw x y
  have hxz := QRat.mul_eqv_raw x z
  have hxy_xz := QRat.add_eqv_raw (x * y) (x * z)
  have hd : ((x.den : Int) * ((y + z).den : Int)) * ((y.den : Int) * (z.den : Int)) *
            (((x * y).den : Int) * ((x * z).den : Int)) * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
      (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero (y + z)))
      (Int.mul_ne_zero (QRat.den_ne_zero y) (QRat.den_ne_zero z)))
      (Int.mul_ne_zero (QRat.den_ne_zero (x * y)) (QRat.den_ne_zero (x * z))))
      (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero y)))
      (Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero z))
  apply Int.eq_of_mul_eq_mul_left hd
  calc ((x.den : Int) * ((y + z).den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x * y).den : Int) * ((x * z).den : Int)) * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) *
        ((x * (y + z)).num * ((x * y + x * z).den : Int))
      = ((x * (y + z)).num * ((x.den : Int) * ((y + z).den : Int))) *
        ((y.den : Int) * (z.den : Int)) * (((x * y).den : Int) * ((x * z).den : Int)) *
        ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) * ((x * y + x * z).den : Int) := by ac_rfl
    _ = (x.num * (y + z).num) * ((x * (y + z)).den : Int) *
        ((y.den : Int) * (z.den : Int)) * (((x * y).den : Int) * ((x * z).den : Int)) *
        ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) * ((x * y + x * z).den : Int) := by rw [hx_yz]
    _ = x.num * ((y + z).num * ((y.den : Int) * (z.den : Int))) * ((x * (y + z)).den : Int) *
        (((x * y).den : Int) * ((x * z).den : Int)) *
        ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) * ((x * y + x * z).den : Int) := by ac_rfl
    _ = x.num * ((y.num * (z.den : Int) + z.num * (y.den : Int)) * ((y + z).den : Int)) * ((x * (y + z)).den : Int) *
        (((x * y).den : Int) * ((x * z).den : Int)) *
        ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) * ((x * y + x * z).den : Int) := by rw [hyz]
    _ = ((x.num * y.num) * ((x * y).den : Int) * ((x * z).den : Int) * ((x.den : Int) * (z.den : Int)) +
         (x.num * z.num) * ((x * z).den : Int) * ((x * y).den : Int) * ((x.den : Int) * (y.den : Int))) *
        (x.den : Int) * (y.den : Int) * (z.den : Int) * ((y + z).den : Int) * ((x * (y + z)).den : Int) * ((x * y + x * z).den : Int) := by
          simp only [Int.mul_add, Int.add_mul]; ac_rfl
    _ = (((x * y).num * ((x.den : Int) * (y.den : Int))) * ((x * z).den : Int) * ((x.den : Int) * (z.den : Int)) +
         ((x * z).num * ((x.den : Int) * (z.den : Int))) * ((x * y).den : Int) * ((x.den : Int) * (y.den : Int))) *
        (x.den : Int) * (y.den : Int) * (z.den : Int) * ((y + z).den : Int) * ((x * (y + z)).den : Int) * ((x * y + x * z).den : Int) := by
          rw [← hxy, ← hxz]
    _ = (((x * y).num * ((x * z).den : Int) + (x * z).num * ((x * y).den : Int)) * ((x * y + x * z).den : Int)) *
        ((x.den : Int) * ((y + z).den : Int)) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) * ((x * (y + z)).den : Int) := by
          simp only [Int.add_mul]; ac_rfl
    _ = ((x * y + x * z).num * (((x * y).den : Int) * ((x * z).den : Int))) *
        ((x.den : Int) * ((y + z).den : Int)) * ((y.den : Int) * (z.den : Int)) *
        ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) * ((x * (y + z)).den : Int) := by rw [← hxy_xz]
    _ = ((x.den : Int) * ((y + z).den : Int)) * ((y.den : Int) * (z.den : Int)) *
        (((x * y).den : Int) * ((x * z).den : Int)) * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) *
        ((x * y + x * z).num * ((x * (y + z)).den : Int)) := by ac_rfl


private theorem q_mul_inv_cancel (a : RatQ) (ha : a ≠ 0) : a * (1 / a) = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  change mk x * (1 / mk x) = 1
  have h1 : (1 : RatQ) / mk x = mk x.inv := q_one_mul (mk x.inv)
  rw [h1]
  apply lift_eqv
  have hmul := QRat.mul_eqv_raw x x.inv
  change (x * x.inv).num * (1 : Int) = (1 : Int) * ((x * x.inv).den : Int)
  have hx0 : x.num ≠ 0 := by
    intro h0
    apply hx
    apply lift_eqv
    change x.num * (1 : Int) = (0 : Int) * (x.den : Int)
    rw [h0, Int.zero_mul, Int.zero_mul]
  have hx_bf : (x.num == 0) = false := Bool.eq_false_iff.mpr (fun h => hx0 (beq_iff_eq.mp h))
  have hinv_eq : x.num * x.inv.num = (x.den : Int) * (x.inv.den : Int) := by
    unfold QRat.inv
    by_cases hap : x.num > 0
    · simp [hx_bf, hap]
      have ha_abs : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (Int.le_of_lt hap)
      rw [ha_abs, Int.mul_comm]
    · simp [hx_bf, hap]
      have han : x.num ≤ 0 := Int.le_of_not_gt hap
      have ha_abs : (x.num.natAbs : Int) = -x.num := Int.ofNat_natAbs_of_nonpos han
      rw [ha_abs, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  have hd : (x.den : Int) * (x.inv.den : Int) ≠ 0 :=
    Int.mul_ne_zero (QRat.den_ne_zero x) (QRat.den_ne_zero x.inv)
  rw [hinv_eq] at hmul
  have heq : (x * x.inv).num = ((x * x.inv).den : Int) := by
    apply Int.eq_of_mul_eq_mul_right hd
    rw [hmul, Int.mul_comm]
  rw [heq, Int.mul_one, Int.one_mul]


private theorem q_sub_eq_add_neg (a b : RatQ) : a - b = a + (-b) := rfl
private theorem q_div_eq_mul_inv (a b : RatQ) : a / b = a * (1 / b) := by
  have h : (1 : RatQ) / b = inv b := q_one_mul (inv b)
  change mul a (inv b) = a * (1 / b)
  rw [h]
  rfl


private theorem q_zero_ne_one : (0 : RatQ) ≠ 1 := by
  intro h
  have h1 : (0 : QRat).num * ((1 : QRat).den : Int) = (1 : QRat).num * ((0 : QRat).den : Int) :=
    Quotient.exact h
  have h2 : (0 : Int) * 1 = 1 * 1 := h1
  omega


private theorem q_le_refl (a : RatQ) : a ≤ a := by
  refine Quotient.inductionOn a fun x => ?_
  change x.num * (x.den : Int) ≤ x.num * (x.den : Int)
  exact Int.le_refl _


private theorem q_le_trans (a b c : RatQ) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) hab hbc
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
  change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at h2
  change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
  have hy_pos : (0 : Int) < (y.den : Int) := Int.natCast_pos.mpr y.den_pos
  have hx_nn : (0 : Int) ≤ (x.den : Int) := Int.le_of_lt (Int.natCast_pos.mpr x.den_pos)
  have hz_nn : (0 : Int) ≤ (z.den : Int) := Int.le_of_lt (Int.natCast_pos.mpr z.den_pos)
  have m1 := Int.mul_le_mul_of_nonneg_right h1 hz_nn
  have m2 := Int.mul_le_mul_of_nonneg_right h2 hx_nn
  have hmid : (x.num * (z.den : Int)) * (y.den : Int) ≤ (z.num * (x.den : Int)) * (y.den : Int) := by
    calc (x.num * (z.den : Int)) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by ac_rfl
      _ ≤ (y.num * (x.den : Int)) * (z.den : Int) := m1
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by ac_rfl
      _ ≤ (z.num * (y.den : Int)) * (x.den : Int) := m2
      _ = (z.num * (x.den : Int)) * (y.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right hmid hy_pos


private theorem q_le_antisymm (a b : RatQ) (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => lift_eqv ?_) hab hba
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
  change y.num * (x.den : Int) ≤ x.num * (y.den : Int) at h2
  change x.num * (y.den : Int) = y.num * (x.den : Int)
  exact Int.le_antisymm h1 h2


private theorem q_le_total (a b : RatQ) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) ∨ y.num * (x.den : Int) ≤ x.num * (y.den : Int)
  exact Int.le_total _ _


private theorem q_lt_iff_le_not_le (a b : RatQ) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := Iff.rfl


private theorem q_add_le_add_left (a b c : RatQ) (h : a ≤ b) : c + a ≤ c + b := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) h
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at hxy
  change (z + x).num * ((z + y).den : Int) ≤ (z + y).num * ((z + x).den : Int)
  have hzx := QRat.add_eqv_raw z x
  have hzy := QRat.add_eqv_raw z y
  have hd : (0 : Int) < ((z.den : Int) * (x.den : Int)) * ((z.den : Int) * (y.den : Int)) :=
    Int.mul_pos (Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr x.den_pos))
                (Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr y.den_pos))
  apply Int.le_of_mul_le_mul_left _ hd
  have hzx' : ((z.den : Int) * (x.den : Int)) * (z + x).num =
              (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z + x).den : Int) := by
    rw [Int.mul_comm]; exact hzx
  have hzy' : ((z.den : Int) * (y.den : Int)) * (z + y).num =
              (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z + y).den : Int) := by
    rw [Int.mul_comm]; exact hzy
  have hzd2 : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
    Int.le_of_lt (Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr z.den_pos))
  have hzx_nn : (0 : Int) ≤ ((z + x).den : Int) := Int.le_of_lt (Int.natCast_pos.mpr (z + x).den_pos)
  have hzy_nn : (0 : Int) ≤ ((z + y).den : Int) := Int.le_of_lt (Int.natCast_pos.mpr (z + y).den_pos)
  have hxy_s : x.num * (z.den : Int) * (y.den : Int) ≤ y.num * (z.den : Int) * (x.den : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt (Int.natCast_pos.mpr z.den_pos))
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by ac_rfl
      _ ≤ (y.num * (x.den : Int)) * (z.den : Int) := this
      _ = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
  have hstep : (z.num * (x.den : Int) * (y.den : Int) + x.num * (z.den : Int) * (y.den : Int)) * (z.den : Int) ≤
               (z.num * (y.den : Int) * (x.den : Int) + y.num * (z.den : Int) * (x.den : Int)) * (z.den : Int) := by
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt (Int.natCast_pos.mpr z.den_pos))
    rw [Int.mul_assoc z.num (x.den : Int) (y.den : Int), Int.mul_comm (x.den : Int) (y.den : Int),
        ← Int.mul_assoc z.num (y.den : Int) (x.den : Int)]
    exact Int.add_le_add_left hxy_s _
  have hstep2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hstep hzx_nn) hzy_nn
  calc ((z.den : Int) * (x.den : Int)) * ((z.den : Int) * (y.den : Int)) * ((z + x).num * ((z + y).den : Int))
      = (((z.den : Int) * (x.den : Int)) * (z + x).num) * ((z.den : Int) * (y.den : Int)) * ((z + y).den : Int) := by ac_rfl
    _ = ((z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z + x).den : Int)) * ((z.den : Int) * (y.den : Int)) * ((z + y).den : Int) := by rw [hzx']
    _ = (z.num * (x.den : Int) * (y.den : Int) + x.num * (z.den : Int) * (y.den : Int)) * (z.den : Int) * ((z + x).den : Int) * ((z + y).den : Int) := by
          simp only [Int.add_mul]; ac_rfl
    _ ≤ (z.num * (y.den : Int) * (x.den : Int) + y.num * (z.den : Int) * (x.den : Int)) * (z.den : Int) * ((z + x).den : Int) * ((z + y).den : Int) := hstep2
    _ = ((z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z + y).den : Int)) * ((z.den : Int) * (x.den : Int)) * ((z + x).den : Int) := by
          simp only [Int.add_mul]; ac_rfl
    _ = (((z.den : Int) * (y.den : Int)) * (z + y).num) * ((z.den : Int) * (x.den : Int)) * ((z + x).den : Int) := by rw [← hzy']
    _ = ((z.den : Int) * (x.den : Int)) * ((z.den : Int) * (y.den : Int)) * ((z + y).num * ((z + x).den : Int)) := by ac_rfl


private theorem q_mul_nonneg (a b : RatQ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change (0 : Int) * (x.den : Int) ≤ x.num * (1 : Int) at hx
  change (0 : Int) * (y.den : Int) ≤ y.num * (1 : Int) at hy
  have hx0 : (0 : Int) ≤ x.num := by omega
  have hy0 : (0 : Int) ≤ y.num := by omega
  change (0 : Int) * ((x * y).den : Int) ≤ (x * y).num * (1 : Int)
  rw [Int.zero_mul, Int.mul_one]
  have hmul := QRat.mul_eqv_raw x y
  have hd : (0 : Int) < (x.den : Int) * (y.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr x.den_pos) (Int.natCast_pos.mpr y.den_pos)
  have hrhs : (0 : Int) ≤ (x.num * y.num) * ((x * y).den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg hx0 hy0) (Int.le_of_lt (Int.natCast_pos.mpr (x * y).den_pos))
  rw [← hmul] at hrhs
  exact Int.nonneg_of_mul_nonneg_left hrhs hd


private theorem q_mul_pos (a b : RatQ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  have hx' : (0 : QRat) < x := (mk_lt 0 x).mp hx
  have hy' : (0 : QRat) < y := (mk_lt 0 y).mp hy
  change (0 : Int) * (x.den : Int) < x.num * (1 : Int) at hx'
  change (0 : Int) * (y.den : Int) < y.num * (1 : Int) at hy'
  have hx0 : (0 : Int) < x.num := by omega
  have hy0 : (0 : Int) < y.num := by omega
  apply (mk_lt 0 (x * y)).mpr
  change (0 : Int) * ((x * y).den : Int) < (x * y).num * (1 : Int)
  rw [Int.zero_mul, Int.mul_one]
  have hmul := QRat.mul_eqv_raw x y
  have hd : (0 : Int) < (x.den : Int) * (y.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr x.den_pos) (Int.natCast_pos.mpr y.den_pos)
  have hrhs : (0 : Int) < (x.num * y.num) * ((x * y).den : Int) :=
    Int.mul_pos (Int.mul_pos hx0 hy0) (Int.natCast_pos.mpr (x * y).den_pos)
  rw [← hmul] at hrhs
  exact Classical.byContradiction fun hnp => by
    have hle := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt hnp) (Int.le_of_lt hd)
    omega


instance : OrderedField RatQ where
  add_comm := q_add_comm
  add_assoc := q_add_assoc
  zero_add := q_zero_add
  add_neg_cancel := q_add_neg_cancel
  sub_eq_add_neg := q_sub_eq_add_neg
  mul_comm := q_mul_comm
  mul_assoc := q_mul_assoc
  one_mul := q_one_mul
  left_distrib := q_left_distrib
  mul_inv_cancel := q_mul_inv_cancel
  div_eq_mul_inv := q_div_eq_mul_inv
  zero_ne_one := q_zero_ne_one
  le_refl := q_le_refl
  le_trans := q_le_trans
  le_antisymm := q_le_antisymm
  le_total := q_le_total
  lt_iff_le_not_le := q_lt_iff_le_not_le
  add_le_add_left := q_add_le_add_left
  mul_nonneg := q_mul_nonneg
  mul_pos := q_mul_pos


theorem mk_zero : mk (0 : QRat) = (0 : RatQ) := rfl
theorem mk_one : mk (1 : QRat) = (1 : RatQ) := rfl


theorem mk_div (a b : QRat) : mk a / mk b = mk (a / b) := by
  change mul (mk a) (inv (mk b)) = mk (QRat.mul a (QRat.inv b))
  rfl


end RatQ
end PTRTStability