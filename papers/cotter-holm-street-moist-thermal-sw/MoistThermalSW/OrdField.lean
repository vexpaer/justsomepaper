/-
  MoistThermalSW/OrdField.lean
  Pure Lean 4.36.0 ordered field typeclass and basic algebraic/order lemmas (no Mathlib).
-/

namespace MoistThermalSW

class OrdField (F : Type u) extends Add F, Sub F, Mul F, Div F, Neg F, Zero F, One F, LT F, LE F where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_left_neg : ∀ a : F, -a + a = 0
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ {a : F}, a ≠ 0 → a * (1 / a) = 1
  div_eq_mul_inv : ∀ a b : F, a / b = a * (1 / b)
  sub_eq_add_neg : ∀ a b : F, a - b = a + -b
  zero_ne_one : (0 : F) ≠ 1
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : F}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : F, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : F}, a ≤ b → ∀ c : F, c + a ≤ c + b
  mul_pos : ∀ {a b : F}, 0 < a → 0 < b → 0 < a * b

namespace OrdField

variable {F : Type u} [OrdField F]

def ofNat (F : Type u) [OrdField F] : Nat → F
  | 0 => 0
  | n + 1 => ofNat F n + 1

def ofInt (F : Type u) [OrdField F] : Int → F
  | Int.ofNat n => ofNat F n
  | Int.negSucc n => -ofNat F (n + 1)

def pow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => pow a n * a

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : F) : a + -a = 0 := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_right_neg]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem zero_mul (a : F) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : F) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : F) : -a * b = -(a * b) := by
  have h : a * b + -a * b = a * b + -(a * b) := by
    rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : F) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : F) : -(-a) = a := by
  have h : -a + -(-a) = -a + a := by
    rw [add_right_neg, add_left_neg]
  exact add_left_cancel h

theorem neg_zero : -(0 : F) = 0 := by
  have h : (0 : F) + -(0 : F) = 0 + 0 := by rw [add_right_neg, add_zero]
  exact add_left_cancel h

theorem neg_add (a b : F) : -(a + b) = -a + -b := by
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
    rw [add_right_neg]
    symm
    calc a + b + (-a + -b) = (a + -a) + (b + -b) := by
          rw [add_assoc, add_assoc]
          congr 1
          rw [← add_assoc, add_comm b (-a), add_assoc]
      _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
      _ = 0 := zero_add 0
  exact add_left_cancel h

theorem neg_neg_mul (a b : F) : -a * -b = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem one_ne_zero : (1 : F) ≠ 0 := fun h => zero_ne_one h.symm

theorem lt_irrefl (a : F) : ¬(a < a) := by
  rw [lt_iff_le_not_le]
  intro ⟨h1, h2⟩
  exact h2 h1

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact lt_irrefl a h

theorem ne_of_gt {a b : F} (h : b < a) : a ≠ b := fun heq => ne_of_lt h heq.symm

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  refine ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  refine ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at this
  exact this

theorem add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_left hb a
  rw [add_zero] at h
  exact lt_trans ha h

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem zero_lt_one : (0 : F) < 1 := by
  rcases le_total (0 : F) 1 with h01 | h10
  · rw [lt_iff_le_not_le]
    refine ⟨h01, fun h10 => zero_ne_one (le_antisymm h01 h10)⟩
  · exfalso
    have h1lt0 : (1 : F) < 0 := (lt_iff_le_not_le 1 0).mpr ⟨h10, fun h01 => zero_ne_one (le_antisymm h01 h10)⟩
    have hneg_pos : (0 : F) < -1 := by
      have := add_lt_add_right h1lt0 (-1)
      rw [add_right_neg, zero_add] at this
      exact this
    have hpos := mul_pos hneg_pos hneg_pos
    rw [neg_neg_mul, one_mul] at hpos
    exact (lt_iff_le_not_le (0 : F) 1).mp hpos |>.2 h10

theorem ofNat_pos (n : Nat) : (0 : F) < ofNat F (n + 1) := by
  induction n with
  | zero => simp [ofNat]; rw [zero_add]; exact @zero_lt_one F _
  | succ k ih =>
    simp only [ofNat]
    exact add_pos ih zero_lt_one

theorem ofNat_ne_zero (n : Nat) : ofNat F (n + 1) ≠ 0 :=
  ne_of_gt (ofNat_pos n)

theorem ofNat_add (m n : Nat) : ofNat F (m + n) = ofNat F m + ofNat F n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat F (m * n) = ofNat F m * ofNat F n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat]
    rw [left_distrib, mul_one]

theorem inv_pos {a : F} (ha : 0 < a) : 0 < 1 / a := by
  rcases le_total (1 / a) 0 with hle | hge
  · exfalso
    have heq : a * (1 / a) = 1 := mul_inv_cancel (ne_of_gt ha)
    by_cases h0 : 0 ≤ 1 / a
    · have : 1 / a = 0 := le_antisymm hle h0
      rw [this, mul_zero] at heq
      exact zero_ne_one heq
    · have hlt : 1 / a < 0 := (lt_iff_le_not_le (1 / a) 0).mpr ⟨hle, h0⟩
      have hneg_pos : 0 < -(1 / a) := by
        have := add_lt_add_right hlt (-(1 / a))
        rw [add_right_neg, zero_add] at this
        exact this
      have hp := mul_pos ha hneg_pos
      rw [mul_neg, heq] at hp
      have h1lt0 : (1 : F) < 0 := by
        have := add_lt_add_right hp 1
        rw [zero_add, add_left_neg] at this
        exact this
      exact lt_irrefl (0 : F) (lt_trans zero_lt_one h1lt0)
  · rw [lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h0 : 1 / a = 0 := le_antisymm hle hge
    have heq : a * (1 / a) = 1 := mul_inv_cancel (ne_of_gt ha)
    rw [h0, mul_zero] at heq
    exact zero_ne_one heq

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a ≤ 0
  · have : a = 0 := le_antisymm ha0 ha
    rw [this, zero_mul]
    exact le_refl 0
  · by_cases hb0 : b ≤ 0
    · have : b = 0 := le_antisymm hb0 hb
      rw [this, mul_zero]
      exact le_refl 0
    · exact le_of_lt (mul_pos ((lt_iff_le_not_le 0 a).mpr ⟨ha, ha0⟩)
                              ((lt_iff_le_not_le 0 b).mpr ⟨hb, hb0⟩))

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 0 ≤ -a := by
      have := add_le_add_right ha (-a)
      rw [add_right_neg, zero_add] at this
      exact this
    rw [← neg_neg_mul a a]
    exact mul_nonneg hna hna

theorem sq_pos {a : F} (ha : a ≠ 0) : 0 < a * a := by
  rcases le_total 0 a with h | h
  · have hpos : 0 < a := (lt_iff_le_not_le 0 a).mpr ⟨h, fun h0 => ha (le_antisymm h0 h)⟩
    exact mul_pos hpos hpos
  · have hlt : a < 0 := (lt_iff_le_not_le a 0).mpr ⟨h, fun h0 => ha (le_antisymm h h0)⟩
    have hpos : 0 < -a := by
      have := add_lt_add_right hlt (-a)
      rw [add_right_neg, zero_add] at this
      exact this
    rw [← neg_neg_mul a a]
    exact mul_pos hpos hpos

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    rw [sub_eq_add_neg]
    have := add_le_add_right h (-a)
    rw [add_right_neg] at this
    exact this
  have hmul : 0 ≤ c * (b - a) := mul_nonneg hc hba
  rw [sub_eq_add_neg, left_distrib, mul_neg] at hmul
  have := add_le_add_right hmul (c * a)
  rw [zero_add, add_assoc, add_left_neg, add_zero] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sub_pos_of_lt {a b : F} (h : a < b) : 0 < b - a := by
  rw [sub_eq_add_neg]
  have := add_lt_add_right h (-a)
  rw [add_right_neg] at this
  exact this

theorem lt_of_sub_pos {a b : F} (h : 0 < b - a) : a < b := by
  rw [sub_eq_add_neg] at h
  have := add_lt_add_right h a
  rw [zero_add, add_assoc, add_left_neg, add_zero] at this
  exact this

theorem sub_nonneg_of_le {a b : F} (h : a ≤ b) : 0 ≤ b - a := by
  rw [sub_eq_add_neg]
  have := add_le_add_right h (-a)
  rw [add_right_neg] at this
  exact this

theorem le_of_sub_nonneg {a b : F} (h : 0 ≤ b - a) : a ≤ b := by
  rw [sub_eq_add_neg] at h
  have := add_le_add_right h a
  rw [zero_add, add_assoc, add_left_neg, add_zero] at this
  exact this

theorem div_self_eq_one {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv]
  exact mul_inv_cancel ha

theorem mul_div_cancel' {a b : F} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [div_eq_mul_inv, mul_comm a (1 / b), ← mul_assoc, mul_inv_cancel hb, one_mul]

theorem div_mul_cancel' {a b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [mul_comm, mul_div_cancel' hb]

theorem div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a + b) c, ← right_distrib]

theorem pow_zero (a : F) : pow a 0 = 1 := rfl
theorem pow_succ (a : F) (n : Nat) : pow a (n + 1) = pow a n * a := rfl

theorem pow_nonneg {a : F} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ pow a n
  | 0 => le_of_lt zero_lt_one
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : F} (ha : 0 < a) : ∀ n : Nat, 0 < pow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

/-- Finite sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)

theorem finSum_zero (f : Fin 0 → F) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ) := rfl


theorem finSum_snoc {n : Nat} (f : Fin (n + 1) → F) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero =>
    simp only [finSum, add_zero, zero_add]
    rfl
  | succ k ih =>
    change f ⟨0, Nat.zero_lt_succ (k + 1)⟩ + finSum (k + 1) (fun i => f i.succ) =
      (f ⟨0, Nat.zero_lt_succ (k + 1)⟩ + finSum k (fun i => f i.castSucc.succ)) + f (Fin.last (k + 1))
    rw [ih (fun i => f i.succ), ← add_assoc]
    rfl



theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => h i.succ)]

theorem finSum_zero_fn (n : Nat) : finSum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, add_zero]

theorem finSum_single (n m : Nat) (hm : m < n) (g : Nat → F) :
    finSum n (fun i => if i.val = m then g i.val else 0) = g m := by
  induction n with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    rw [finSum_snoc]
    by_cases hmk : m = k
    · subst hmk
      have hzero : finSum m (fun i => if i.val = m then g i.val else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F)) (fun i => by
          have hne : i.val ≠ m := Nat.ne_of_lt i.isLt
          simp [hne])]
        exact finSum_zero_fn m
      change (finSum m (fun i => if i.val = m then g i.val else 0)) +
          (if (Fin.last m).val = m then g (Fin.last m).val else 0) = g m
      rw [hzero, zero_add]
      simp [Fin.last]
    · have hm' : m < k := by omega
      have hlast : (if (Fin.last k).val = m then g (Fin.last k).val else 0) = 0 := by
        simp [Fin.last, Ne.symm hmk]
      change (finSum k (fun i => if i.val = m then g i.val else 0)) +
          (if (Fin.last k).val = m then g (Fin.last k).val else 0) = g m
      rw [hlast, add_zero]
      exact ih hm'

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    calc (f ⟨0, Nat.zero_lt_succ k⟩ + g ⟨0, Nat.zero_lt_succ k⟩) +
            (finSum k (fun i => f i.succ) + finSum k (fun i => g i.succ))
        = f ⟨0, Nat.zero_lt_succ k⟩ + (g ⟨0, Nat.zero_lt_succ k⟩ +
            (finSum k (fun i => f i.succ) + finSum k (fun i => g i.succ))) := add_assoc _ _ _
      _ = f ⟨0, Nat.zero_lt_succ k⟩ + (finSum k (fun i => f i.succ) +
            (g ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => g i.succ))) := by
            congr 1
            rw [← add_assoc, add_comm (g _) (finSum k _), add_assoc]
      _ = (f ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => f i.succ)) +
            (g ⟨0, Nat.zero_lt_succ k⟩ + finSum k (fun i => g i.succ)) := (add_assoc _ _ _).symm


theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.succ), neg_add]

theorem finSum_smul {n : Nat} (c : F) (f : Fin n → F) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih, left_distrib]

theorem finSum_smul_right {n : Nat} (c : F) (f : Fin n → F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ k ih =>
    simp only [finSum]
    rw [ih, right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero_fn]
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]


theorem finSum_rev {n : Nat} (f : Fin n → F) :
    finSum n (fun i => f ⟨n - 1 - i.val, by omega⟩) = finSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_snoc]
    have hfirst : f ⟨k + 1 - 1 - 0, by omega⟩ = f (Fin.last k) := by
      congr 1
    have htail : finSum k (fun i => f ⟨k + 1 - 1 - i.succ.val, by omega⟩) =
        finSum k (fun i => f i.castSucc) := by
      have h1 := ih (fun i => f i.castSucc)
      rw [← h1]
      refine finSum_congr (fun i => ?_)
      congr 1; ext; simp [Fin.val_succ]; omega
    rw [hfirst, htail, add_comm]

theorem finSum_nonneg {n : Nat} (f : Fin n → F) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact add_nonneg (hf ⟨0, Nat.zero_lt_succ k⟩) (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem finSum_eq_zero_iff {n : Nat} (f : Fin n → F) (hf : ∀ i, 0 ≤ f i) :
    finSum n f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hsum i
    induction n with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      simp only [finSum] at hsum
      have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ k⟩ := hf ⟨0, Nat.zero_lt_succ k⟩
      have htail : 0 ≤ finSum k (fun j => f j.succ) :=
        finSum_nonneg (fun j => f j.succ) (fun j => hf j.succ)
      have h0_eq : f ⟨0, Nat.zero_lt_succ k⟩ = 0 := by
        have hle : f ⟨0, Nat.zero_lt_succ k⟩ ≤ 0 := by
          have := add_le_add_left htail (f ⟨0, Nat.zero_lt_succ k⟩)
          rw [add_zero, hsum] at this
          exact this
        exact le_antisymm hle h0
      have htail_eq : finSum k (fun j => f j.succ) = 0 := by
        rw [h0_eq, zero_add] at hsum
        exact hsum
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero => exact h0_eq
      | succ idx' =>
        exact ih (fun j => f j.succ) (fun j => hf j.succ) htail_eq ⟨idx', Nat.lt_of_succ_lt_succ hidx⟩
  · intro hzero
    rw [finSum_congr hzero, finSum_zero_fn]


theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a * b) * (1 / b) = 0 * (1 / b) := congrArg (· * (1 / b)) hab
  rw [mul_assoc, mul_inv_cancel hb, mul_one, zero_mul] at h1
  exact ha h1

theorem mul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : (1 / a) * (a * b) = (1 / a) * (a * c) := congrArg ((1 / a) * ·) h
  rw [← mul_assoc, ← mul_assoc, mul_comm (1 / a) a, mul_inv_cancel ha, one_mul, one_mul] at h1
  exact h1

end OrdField


instance instAssocAdd {F : Type u} [OrdField F] : Std.Associative (α := F) (· + ·) where
  assoc := OrdField.add_assoc

instance instCommAdd {F : Type u} [OrdField F] : Std.Commutative (α := F) (· + ·) where
  comm := OrdField.add_comm

instance instAssocMul {F : Type u} [OrdField F] : Std.Associative (α := F) (· * ·) where
  assoc := OrdField.mul_assoc

instance instCommMul {F : Type u} [OrdField F] : Std.Commutative (α := F) (· * ·) where
  comm := OrdField.mul_comm

end MoistThermalSW
