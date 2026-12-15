namespace OddGramian

/-- Minimal linearly ordered field class for pure Init formalization. -/
class LinOrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  add_comm : ∀ a b : K, add a b = add b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)

section FieldInstances

variable {K : Type} [LinOrderedField K]

instance : Zero K where zero := LinOrderedField.zero
instance : One K where one := LinOrderedField.one
instance : Add K where add := LinOrderedField.add
instance : Neg K where neg := LinOrderedField.neg
instance : Sub K where sub a b := LinOrderedField.add a (LinOrderedField.neg b)
instance : Mul K where mul := LinOrderedField.mul
instance : Inv K where inv := LinOrderedField.inv
instance : Div K where div a b := LinOrderedField.mul a (LinOrderedField.inv b)
instance : LT K where lt := LinOrderedField.lt
instance : LE K where le := LinOrderedField.le

def natCast (n : Nat) : K :=
  match n with
  | 0 => 0
  | 1 => 1
  | n + 2 => natCast (n + 1) + 1

instance : NatCast K where natCast := natCast

def intCast (z : Int) : K :=
  match z with
  | Int.ofNat n => natCast n
  | Int.negSucc n => -(natCast (n + 1))

instance : IntCast K where intCast := intCast

instance (n : Nat) : OfNat K (n + 2) where
  ofNat := natCast (n + 2)

def pow (a : K) : Nat → K
  | 0 => 1
  | n + 1 => pow a n * a

instance : Pow K Nat where pow := pow

theorem add_zero (a : K) : a + 0 = a := by
  change LinOrderedField.add a LinOrderedField.zero = a
  rw [LinOrderedField.add_comm, LinOrderedField.zero_add]

theorem zero_add (a : K) : (0 : K) + a = a := LinOrderedField.zero_add a
theorem add_assoc (a b c : K) : a + b + c = a + (b + c) := LinOrderedField.add_assoc a b c
theorem add_comm (a b : K) : a + b = b + a := LinOrderedField.add_comm a b
theorem add_neg_cancel (a : K) : a + (-a) = 0 := LinOrderedField.add_neg_cancel a
theorem neg_add_cancel (a : K) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl
theorem sub_self (a : K) : a - a = 0 := add_neg_cancel a

theorem mul_one (a : K) : a * 1 = a := by
  change LinOrderedField.mul a LinOrderedField.one = a
  rw [LinOrderedField.mul_comm, LinOrderedField.one_mul]

theorem one_mul (a : K) : (1 : K) * a = a := LinOrderedField.one_mul a
theorem mul_assoc (a b c : K) : a * b * c = a * (b * c) := LinOrderedField.mul_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := LinOrderedField.mul_comm a b
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := LinOrderedField.left_distrib a b c
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm a c, mul_comm b c]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : (0 : K) * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (zero_add 0)

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
    _ = 0 := add_zero 0

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {a : K} (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  LinOrderedField.mul_inv_cancel a ha

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem pow_zero (a : K) : a ^ 0 = 1 := rfl
theorem pow_succ (a : K) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : K) : a ^ 1 = a := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (a : K) : a ^ 2 = a * a := by rw [pow_succ, pow_one]

theorem natCast_zero : (natCast 0 : K) = 0 := rfl
theorem natCast_one : (natCast 1 : K) = 1 := rfl
theorem natCast_succ (n : Nat) : (natCast (n + 1) : K) = natCast n + 1 := by
  cases n with
  | zero => rw [natCast_one, natCast_zero, zero_add]
  | succ k => rfl

theorem natCast_add (m n : Nat) : (natCast (m + n) : K) = natCast m + natCast n := by
  induction n with
  | zero => simp [natCast_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, natCast_succ, ih, natCast_succ, add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : K) = natCast m * natCast n := by
  induction n with
  | zero => simp [natCast_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add, ih, natCast_succ, left_distrib, mul_one]

-- Order lemmas
theorem le_refl (a : K) : a ≤ a := LinOrderedField.le_refl a
theorem le_trans {a b c : K} : a ≤ b → b ≤ c → a ≤ c := LinOrderedField.le_trans a b c
theorem le_antisymm {a b : K} : a ≤ b → b ≤ a → a = b := LinOrderedField.le_antisymm a b
theorem le_total (a b : K) : a ≤ b ∨ b ≤ a := LinOrderedField.le_total a b
theorem lt_iff_le_not_le {a b : K} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := LinOrderedField.lt_iff_le_not_le a b

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1
theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact (lt_iff_le_not_le.mp h).2 (le_refl a)

theorem add_le_add_left {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b :=
  LinOrderedField.add_le_add_left a b c h

theorem add_le_add_right {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_right (-a) h
  rw [add_neg_cancel, zero_add] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : K} (h : 0 ≤ -a) : a ≤ 0 := by
  have h1 := add_le_add_right a h
  rw [zero_add, neg_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left (-a) h
  rw [neg_add_cancel] at h1
  have h2 := add_le_add_right (-b) h1
  rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  LinOrderedField.mul_nonneg a b ha hb

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 0 ≤ -a := neg_nonneg_of_nonpos ha
    rw [← neg_mul_neg a a]
    exact mul_nonneg hna hna

theorem zero_lt_one : (0 : K) < 1 := by
  rw [lt_iff_le_not_le]
  refine ⟨?_, ?_⟩
  · have h := sq_nonneg (1 : K)
    rwa [mul_one] at h
  · intro h10
    have h01 : (0 : K) ≤ 1 := by
      have h := sq_nonneg (1 : K)
      rwa [mul_one] at h
    exact LinOrderedField.zero_ne_one (le_antisymm h01 h10)

theorem lt_add_of_pos_right (a : K) {b : K} (hb : 0 < b) : a < a + b := by
  rw [lt_iff_le_not_le]
  refine ⟨?_, ?_⟩
  · have h := add_le_add_left a (le_of_lt hb)
    rwa [add_zero] at h
  · intro hle
    have h2 := add_le_add_left (-a) hle
    rw [← add_assoc, neg_add_cancel, zero_add] at h2
    have h3 : b ≤ 0 := h2
    exact (lt_iff_le_not_le.mp hb).2 h3

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans (le_of_lt h1) (le_of_lt h2), ?_⟩
  intro hca
  have hba : b ≤ a := le_trans (le_of_lt h2) hca
  exact (lt_iff_le_not_le.mp h1).2 hba

theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  lt_trans ha (lt_add_of_pos_right a hb)

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [lt_iff_le_not_le]
  refine ⟨?_, ?_⟩
  · have h := add_le_add ha (le_of_lt hb)
    rwa [zero_add] at h
  · intro hle
    have h5 : b ≤ -a := by
      calc b = 0 + b := (zero_add b).symm
        _ = (a + -a) + b := by rw [add_neg_cancel]
        _ = (a + b) + -a := by rw [add_assoc, add_comm (-a) b, ← add_assoc]
        _ ≤ 0 + -a := add_le_add_right (-a) hle
        _ = -a := zero_add (-a)
    have h6 : -a ≤ 0 := by
      have h7 := neg_le_neg ha
      rwa [neg_zero] at h7
    exact (lt_iff_le_not_le.mp hb).2 (le_trans h5 h6)

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [add_comm]
  exact add_pos_of_nonneg_of_pos hb ha

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : K) < natCast n := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => rw [natCast_one]; exact zero_lt_one
    | succ m =>
      rw [natCast_succ]
      exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem natCast_ne_zero {n : Nat} (hn : 0 < n) : (natCast n : K) ≠ 0 :=
  (ne_of_lt (natCast_pos hn)).symm

theorem natCast_nonneg (n : Nat) : (0 : K) ≤ natCast n := by
  induction n with
  | zero => rw [natCast_zero]; exact le_refl 0
  | succ k ih =>
    rw [natCast_succ]
    exact le_of_lt (add_pos_of_nonneg_of_pos ih zero_lt_one)

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff_le_not_le]
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro hle
  have heq : a * b = 0 := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  rcases mul_eq_zero heq with ha0 | hb0
  · exact (ne_of_lt ha).symm ha0
  · exact (ne_of_lt hb).symm hb0

theorem lt_of_sub_pos {a b : K} (h : 0 < b - a) : a < b := by
  have h1 := lt_add_of_pos_right a h
  rw [sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : a < b) : 0 < b - a := by
  rw [lt_iff_le_not_le]
  refine ⟨?_, ?_⟩
  · have h1 := add_le_add_right (-a) (le_of_lt h)
    rwa [add_neg_cancel] at h1
  · intro hle
    have h1 := add_le_add_right a hle
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact (lt_iff_le_not_le.mp h).2 h1

theorem neg_lt_zero_of_pos {a : K} (ha : 0 < a) : -a < 0 := by
  apply lt_of_sub_pos
  rw [sub_eq_add_neg, zero_add, neg_neg]
  exact ha

theorem mul_neg_of_pos_of_neg {a b : K} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hnb : 0 < -b := by
    have h1 := sub_pos_of_lt hb
    rwa [sub_eq_add_neg, zero_add] at h1
  have h1 := mul_pos ha hnb
  rw [mul_neg] at h1
  apply lt_of_sub_pos
  rw [sub_eq_add_neg, zero_add]; exact h1

theorem inv_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  rcases le_total 0 a⁻¹ with hle | hle
  · rw [lt_iff_le_not_le]
    refine ⟨hle, ?_⟩
    intro h0
    have heq : a⁻¹ = 0 := le_antisymm h0 hle
    have h1 : a * a⁻¹ = 1 := mul_inv_cancel (ne_of_lt ha).symm
    rw [heq, mul_zero] at h1
    exact LinOrderedField.zero_ne_one h1
  · exfalso
    have hna : 0 ≤ -a⁻¹ := neg_nonneg_of_nonpos hle
    have h1 : 0 ≤ a * (-a⁻¹) := mul_nonneg (le_of_lt ha) hna
    rw [mul_neg, mul_inv_cancel (ne_of_lt ha).symm] at h1
    have h3 : (0 : K) < 1 + (-1) := add_pos_of_pos_of_nonneg zero_lt_one h1
    rw [add_neg_cancel] at h3
    exact ne_of_lt h3 rfl

def finSum {m : Nat} (f : Fin m → K) : K :=
  match m with
  | 0 => 0
  | k + 1 => finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem finSum_nonneg {m : Nat} (f : Fin m → K) (hf : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction m with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold finSum
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h2 := hf ⟨k, Nat.lt_succ_self k⟩
    have h := add_le_add h1 h2
    rwa [zero_add] at h

theorem finSum_eq_zero_of_nonneg {m : Nat} (f : Fin m → K) (hf : ∀ i, 0 ≤ f i)
    (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    unfold finSum at hsum
    have h1 : 0 ≤ finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      finSum_nonneg _ (fun i => hf _)
    have h2 : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hf _
    have hs1 : finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
      apply le_antisymm _ h1
      have ha : finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
          finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩ := by
        have := add_le_add_left (finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) h2
        rwa [add_zero] at this
      rwa [hsum] at ha
    have hs2 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by
      rw [hs1, zero_add] at hsum
      exact hsum
    have ihk := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _) hs1
    intro i
    by_cases hi : i.val < k
    · exact ihk ⟨i.val, hi⟩
    · have heq : i.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi)
      have hfin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hfin]
      exact hs2

theorem finSum_add {m : Nat} (f g : Fin m → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => simp [finSum, add_zero]
  | succ k ih =>
    unfold finSum
    rw [ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, ← add_assoc, add_comm (finSum (fun i : Fin k => g _)) (f _)]

theorem finSum_smul {m : Nat} (c : K) (f : Fin m → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum, mul_zero]
  | succ k ih =>
    unfold finSum
    rw [ih, left_distrib]

theorem finSum_sq_eq_zero_iff {m : Nat} (r : Fin m → K) :
    finSum (fun i => r i * r i) = 0 ↔ ∀ i, r i = 0 := by
  constructor
  · intro h i
    have hsq : r i * r i = 0 := finSum_eq_zero_of_nonneg _ (fun j => sq_nonneg (r j)) h i
    rcases mul_eq_zero hsq with h0 | h0 <;> exact h0
  · intro h
    induction m with
    | zero => rfl
    | succ k ih =>
      unfold finSum
      rw [ih (fun i => r ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)]
      have hk : r ⟨k, Nat.lt_succ_self k⟩ = 0 := h ⟨k, Nat.lt_succ_self k⟩
      dsimp
      rw [hk, mul_zero, zero_add]

end FieldInstances

end OddGramian
