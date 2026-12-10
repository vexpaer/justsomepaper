/-
  PTRTStability/Algebra.lean
  Pure Init-only exact rational arithmetic (QRat), abstract OrderedField,
  complexification Cx K, finite sums, and Hermitian matrix / quadratic form algebra.
-/


namespace PTRTStability


/-- Exact normalized rational numbers. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr


namespace QRat


def norm (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  if n == 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else
    let g := Nat.gcd n.natAbs d
    have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    ⟨n / (g : Int), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩


def ofInt (n : Int) : QRat := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩


def mk' (n : Int) (d : Nat) : QRat :=
  if hd : 0 < d then norm n d hd else ⟨0, 1, Nat.zero_lt_one⟩


def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩


def add (a b : QRat) : QRat :=
  norm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)


def sub (a b : QRat) : QRat := add a (neg b)


def mul (a b : QRat) : QRat :=
  norm (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)


def inv (a : QRat) : QRat :=
  if h : a.num == 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else
    have hnz : a.num ≠ 0 := by
      intro hz; simp [hz] at h
    have hpos : 0 < a.num.natAbs := Int.natAbs_pos.mpr hnz
    if a.num > 0 then ⟨(a.den : Int), a.num.natAbs, hpos⟩
    else ⟨-(a.den : Int), a.num.natAbs, hpos⟩


def div (a b : QRat) : QRat := mul a (inv b)


def le (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : QRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)


instance : Zero QRat := ⟨ofInt 0⟩
instance : One QRat := ⟨ofInt 1⟩
instance : Neg QRat := ⟨neg⟩
instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : Div QRat := ⟨div⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩


instance (a b : QRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))


instance (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))


instance : OfNat QRat n := ⟨ofNat n⟩


end QRat


/-- Abstract commutative ring / ordered field interface for symbolic theorems over ℝ or ℚ. -/
class OrderedField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, Zero K, One K, LE K, LT K where
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * (1 / a) = 1
  div_eq_mul_inv : ∀ a b : K, a / b = a * (1 / b)
  zero_ne_one : (0 : K) ≠ 1
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  mul_pos : ∀ a b : K, 0 < a → 0 < b → 0 < a * b


section FieldLemmas
variable {K : Type} [OrderedField K]


theorem add_zero (a : K) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]


theorem mul_one (a : K) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]


theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]


theorem zero_mul (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + (0 : K) * a = (0 : K) * a + 0 := by
    rw [← right_distrib, OrderedField.zero_add, add_zero]
  have h2 := congrArg (fun x => x + (-(0 * a))) h
  rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero,
      OrderedField.add_neg_cancel] at h2
  exact h2


theorem mul_zero (a : K) : a * (0 : K) = 0 := by
  rw [OrderedField.mul_comm, zero_mul]


theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, OrderedField.add_neg_cancel, zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_comm (-(a * b)) (a * b),
      OrderedField.add_neg_cancel, OrderedField.zero_add, add_zero] at h2
  exact h2


theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [OrderedField.mul_comm, neg_mul, OrderedField.mul_comm]


theorem neg_neg (a : K) : -(-a) = a := by
  have h : (-a) + a = 0 := by rw [OrderedField.add_comm, OrderedField.add_neg_cancel]
  have h2 := congrArg (fun x => -(-a) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_comm (-(-a)) (-a),
      OrderedField.add_neg_cancel, OrderedField.zero_add, add_zero] at h2
  exact h2.symm


theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [OrderedField.add_assoc a b (-a + -b), OrderedField.add_comm b (-a + -b),
        OrderedField.add_assoc (-a) (-b) b, OrderedField.add_comm (-b) b,
        OrderedField.add_neg_cancel, add_zero, OrderedField.add_neg_cancel]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_comm (-(a + b)) (a + b),
      OrderedField.add_neg_cancel, OrderedField.zero_add, add_zero] at h2
  exact h2.symm


theorem sub_self (a : K) : a - a = 0 := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_neg_cancel]


theorem lt_of_le_of_lt (a b c : K) (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h2 ⊢
  exact ⟨OrderedField.le_trans a b c h1 h2.1,
    fun hca => h2.2 (OrderedField.le_trans c a b hca h1)⟩


theorem le_of_lt (a b : K) (h : a < b) : a ≤ b :=
  (OrderedField.lt_iff_le_not_le a b).mp h |>.1


theorem lt_irrefl (a : K) : ¬ a < a := by
  intro h
  exact ((OrderedField.lt_iff_le_not_le a a).mp h).2 (OrderedField.le_refl a)


theorem sq_nonneg (a : K) : (0 : K) ≤ a * a := by
  rcases OrderedField.le_total 0 a with ha | ha
  · exact OrderedField.mul_nonneg a a ha ha
  · have hna : (0 : K) ≤ -a := by
      have := OrderedField.add_le_add_left a 0 (-a) ha
      rw [OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel, add_zero] at this
      exact this
    have h := OrderedField.mul_nonneg (-a) (-a) hna hna
    rw [neg_mul, mul_neg, neg_neg] at h
    exact h


theorem add_nonneg (a b : K) (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h1 := OrderedField.add_le_add_left 0 b a hb
  rw [add_zero] at h1
  exact OrderedField.le_trans 0 a (a + b) ha h1


theorem add_pos_of_pos_of_nonneg (a b : K) (ha : (0 : K) < a) (hb : (0 : K) ≤ b) : (0 : K) < a + b := by
  have h1 := OrderedField.add_le_add_left 0 b a hb
  rw [add_zero] at h1
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.le_trans 0 a (a + b) (le_of_lt 0 a ha) h1, ?_⟩
  intro hba
  have hba2 := OrderedField.le_trans a (a + b) 0 h1 hba
  exact ((OrderedField.lt_iff_le_not_le 0 a).mp ha).2 hba2


theorem add_pos (a b : K) (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b :=
  add_pos_of_pos_of_nonneg a b ha (le_of_lt 0 b hb)


theorem nonneg_of_neg_le_zero (a : K) (h : a ≤ 0) : (0 : K) ≤ -a := by
  have h1 := OrderedField.add_le_add_left a 0 (-a) h
  rw [OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel, add_zero] at h1
  exact h1


theorem pos_of_lt_zero (a : K) (h : a < 0) : (0 : K) < -a := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨nonneg_of_neg_le_zero a h.1, ?_⟩
  intro hle
  have h1 := OrderedField.add_le_add_left (-a) 0 a hle
  rw [OrderedField.add_neg_cancel, add_zero] at h1
  exact h.2 h1


theorem lt_of_sub_pos (a b : K) (h : 0 < b - a) : a < b := by
  rw [OrderedField.sub_eq_add_neg] at h
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  constructor
  · have h1 := OrderedField.add_le_add_left 0 (b + -a) a h.1
    rw [add_zero, OrderedField.add_comm a (b + -a), OrderedField.add_assoc,
        OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel, add_zero] at h1
    exact h1
  · intro hba
    have h1 := OrderedField.add_le_add_left b a (-a) hba
    rw [OrderedField.add_comm (-a) a, OrderedField.add_neg_cancel,
        OrderedField.add_comm (-a) b] at h1
    exact h.2 h1


end FieldLemmas


/-- Finite sum over `Fin n`. -/
def finSum {α : Type} [Add α] [Zero α] : (n : Nat) → (Fin n → α) → α
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩


theorem finSum_zero {K : Type} [OrderedField K] (n : Nat) :
    finSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, add_zero]


theorem finSum_nonneg {K : Type} [OrderedField K] (n : Nat) (f : Fin n → K)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_nonneg _ _ (ih _ (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)


theorem finSum_add {K : Type} [OrderedField K] (n : Nat) (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [OrderedField.add_assoc, OrderedField.add_assoc]
    congr 1
    rw [← OrderedField.add_assoc, OrderedField.add_comm (finSum n (fun i => g i.castSucc)),
        OrderedField.add_assoc]


theorem finSum_mul_left {K : Type} [OrderedField K] (n : Nat) (c : K) (f : Fin n → K) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, OrderedField.left_distrib, ih]


theorem finSum_mul_right {K : Type} [OrderedField K] (n : Nat) (f : Fin n → K) (c : K) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum, right_distrib, ih]


theorem finSum_swap {K : Type} [OrderedField K] (m n : Nat) (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction n with
  | zero => simp [finSum, finSum_zero]
  | succ n ih =>
    simp only [finSum]
    rw [← ih (fun i j => f i j.castSucc)]
    rw [← finSum_add]


theorem finSum_congr {α : Type} [Add α] [Zero α] {n : Nat} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]


/-- Complexification `Cx K = K + i K`. -/
structure Cx (K : Type) where
  re : K
  im : K
  deriving DecidableEq, Repr


namespace Cx
section
variable {K : Type} [Add K] [Sub K] [Mul K] [Neg K] [Zero K] [One K]


def add (a b : Cx K) : Cx K := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Cx K) : Cx K := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Cx K) : Cx K := ⟨-a.re, -a.im⟩
def mul (a b : Cx K) : Cx K := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Cx K) : Cx K := ⟨a.re, -a.im⟩
def ofReal (r : K) : Cx K := ⟨r, 0⟩
def normSq (a : Cx K) : K := a.re * a.re + a.im * a.im


instance : Zero (Cx K) := ⟨⟨0, 0⟩⟩
instance : One (Cx K) := ⟨⟨1, 0⟩⟩
instance : Add (Cx K) := ⟨add⟩
instance : Sub (Cx K) := ⟨sub⟩
instance : Neg (Cx K) := ⟨neg⟩
instance : Mul (Cx K) := ⟨mul⟩
end


section CxField
variable {K : Type} [OrderedField K]


omit [OrderedField K] in
theorem ext {a b : Cx K} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp at hre him; subst hre; subst him; rfl


theorem normSq_nonneg (a : Cx K) : 0 ≤ a.normSq :=
  add_nonneg _ _ (sq_nonneg a.re) (sq_nonneg a.im)


theorem normSq_eq_zero_iff (a : Cx K) : a.normSq = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hre_le : a.re * a.re ≤ 0 := by
      have h1 : a.re * a.re + a.im * a.im ≤ 0 := by
        change a.normSq ≤ 0; rw [h]; exact OrderedField.le_refl 0
      have h2 := OrderedField.add_le_add_left 0 (a.im * a.im) (a.re * a.re) (sq_nonneg a.im)
      rw [add_zero] at h2
      exact OrderedField.le_trans _ _ _ h2 h1
    have hre_sq : a.re * a.re = 0 := OrderedField.le_antisymm _ _ hre_le (sq_nonneg a.re)
    have him_sq : a.im * a.im = 0 := by
      have h1 : (0 : K) + a.im * a.im = 0 := by
        have h' : a.re * a.re + a.im * a.im = 0 := h
        rw [hre_sq] at h'; exact h'
      rw [OrderedField.zero_add] at h1
      exact h1
    have hre0 : a.re = 0 := by
      by_cases hr : a.re = 0
      · exact hr
      · exfalso
        have hinv := OrderedField.mul_inv_cancel a.re hr
        have hmul := congrArg (fun x => x * (1 / a.re) * (1 / a.re)) hre_sq
        rw [zero_mul, zero_mul, OrderedField.mul_assoc a.re a.re (1 / a.re), hinv, mul_one, hinv] at hmul
        exact OrderedField.zero_ne_one hmul.symm
    have him0 : a.im = 0 := by
      by_cases hi : a.im = 0
      · exact hi
      · exfalso
        have hinv := OrderedField.mul_inv_cancel a.im hi
        have hmul := congrArg (fun x => x * (1 / a.im) * (1 / a.im)) him_sq
        rw [zero_mul, zero_mul, OrderedField.mul_assoc a.im a.im (1 / a.im), hinv, mul_one, hinv] at hmul
        exact OrderedField.zero_ne_one hmul.symm
    exact ext hre0 him0
  · intro h
    subst h
    change (0 : K) * 0 + 0 * 0 = 0
    rw [zero_mul, add_zero]


theorem conj_mul_self_re (a : Cx K) : (a.conj * a).re = a.normSq := by
  change a.re * a.re - (-a.im) * a.im = a.re * a.re + a.im * a.im
  rw [OrderedField.sub_eq_add_neg, neg_mul, neg_neg]


end CxField
end Cx


/-- Matrices and vectors over `Cx K`. -/
def CMat (K : Type) (n : Nat) := Fin n → Fin n → Cx K
def CVec (K : Type) (n : Nat) := Fin n → Cx K


section MatOps
variable {K : Type} [OrderedField K]


def cmatMul {n : Nat} (A B : CMat K n) : CMat K n :=
  fun i j => finSum n (fun k => A i k * B k j)


def cmatVec {n : Nat} (A : CMat K n) (v : CVec K n) : CVec K n :=
  fun i => finSum n (fun j => A i j * v j)


def cmatConjT {n : Nat} (A : CMat K n) : CMat K n :=
  fun i j => (A j i).conj


def cmatSub {n : Nat} (A B : CMat K n) : CMat K n :=
  fun i j => A i j - B i j


def cvecNormSq {n : Nat} (v : CVec K n) : K :=
  finSum n (fun i => (v i).normSq)


def quadFormRe {n : Nat} (P : CMat K n) (v : CVec K n) : K :=
  finSum n (fun i => ((v i).conj * cmatVec P v i).re)


def cmatPowVec {n : Nat} (A : CMat K n) : Nat → CVec K n → CVec K n
  | 0, v => v
  | m + 1, v => cmatVec A (cmatPowVec A m v)


end MatOps


end PTRTStability