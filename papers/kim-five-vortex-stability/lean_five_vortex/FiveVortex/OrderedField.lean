/-
  Pomaro/OrderedField.lean
  First-principles ordered field and ordered field with √5 abstractions
  (zero Mathlib, zero custom axioms), plus exact evaluation of univariate
  and bivariate polynomials over Z and Z[√5].
-/

namespace FiveVortex

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

class OrderedFieldSqrt5 (F : Type) extends OrderedField F where
  sq5 : F
  sq5_pos : lt zero sq5
  sq5_sq : mul sq5 sq5 = add one (add one (add one (add one one)))

section BasicField
variable {F : Type} [OrderedField F]

notation "fzero" => OrderedField.zero
notation "fone" => OrderedField.one
infixl:65 " +ᶠ " => OrderedField.add
prefix:75 "-ᶠ" => OrderedField.neg
infixl:70 " *ᶠ " => OrderedField.mul
notation "finv" => OrderedField.inv
infix:50 " <ᶠ " => OrderedField.lt

def fsub (a b : F) : F := a +ᶠ (-ᶠb)
def fdiv (a b : F) : F := a *ᶠ finv b
def fle (a b : F) : Prop := a <ᶠ b ∨ a = b

infixl:65 " -ᶠ " => fsub
infixl:70 " /ᶠ " => fdiv
infix:50 " ≤ᶠ " => fle

theorem add_zero (a : F) : a +ᶠ fzero = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : F) : a +ᶠ (-ᶠa) = fzero := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem mul_one (a : F) : a *ᶠ fone = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : F) : (a +ᶠ b) *ᶠ c = a *ᶠ c +ᶠ b *ᶠ c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : a +ᶠ b = a +ᶠ c) : b = c := by
  have h1 : (-ᶠa) +ᶠ (a +ᶠ b) = (-ᶠa) +ᶠ (a +ᶠ c) := congrArg (OrderedField.add (-ᶠa)) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add,
      ← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : a *ᶠ fzero = fzero := by
  have h : a *ᶠ fzero +ᶠ a *ᶠ fzero = a *ᶠ fzero +ᶠ fzero := by
    rw [← OrderedField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : fzero *ᶠ a = fzero := by
  rw [OrderedField.mul_comm]; exact mul_zero a

theorem neg_neg (a : F) : -ᶠ(-ᶠa) = a := by
  apply add_left_cancel (a := -ᶠa)
  rw [add_right_neg, OrderedField.add_left_neg]

theorem neg_zero : -ᶠ(fzero : F) = fzero := by
  apply add_left_cancel (a := fzero)
  rw [add_right_neg, add_zero]

theorem neg_add (a b : F) : -ᶠ(a +ᶠ b) = (-ᶠa) +ᶠ (-ᶠb) := by
  apply add_left_cancel (a := a +ᶠ b)
  rw [add_right_neg, OrderedField.add_assoc a b, ← OrderedField.add_assoc b (-ᶠa),
      OrderedField.add_comm b (-ᶠa), OrderedField.add_assoc (-ᶠa) b,
      add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : F) : a *ᶠ (-ᶠb) = -ᶠ(a *ᶠ b) := by
  apply add_left_cancel (a := a *ᶠ b)
  rw [add_right_neg, ← OrderedField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : F) : (-ᶠa) *ᶠ b = -ᶠ(a *ᶠ b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem neg_mul_neg (a b : F) : (-ᶠa) *ᶠ (-ᶠb) = a *ᶠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : a -ᶠ a = fzero := add_right_neg a

theorem sub_eq_zero {a b : F} : a -ᶠ b = fzero ↔ a = b := by
  constructor
  · intro h
    have h1 : (a -ᶠ b) +ᶠ b = fzero +ᶠ b := congrArg (fun x => x +ᶠ b) h
    rw [fsub, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero, OrderedField.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem inv_mul_cancel {a : F} (ha : a ≠ fzero) : finv a *ᶠ a = fone := by
  rw [OrderedField.mul_comm]; exact OrderedField.mul_inv_cancel a ha

theorem mul_eq_zero {a b : F} (h : a *ᶠ b = fzero) : a = fzero ∨ b = fzero := by
  cases Classical.em (a = fzero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 : finv a *ᶠ (a *ᶠ b) = finv a *ᶠ fzero := congrArg (OrderedField.mul (finv a)) h
    rw [mul_zero, ← OrderedField.mul_assoc, inv_mul_cancel ha, OrderedField.one_mul] at h1
    exact h1

-- Order lemmas
theorem lt_asymm {a b : F} (h : a <ᶠ b) : ¬ (b <ᶠ a) :=
  fun hba => OrderedField.lt_irrefl a (OrderedField.lt_trans a b a h hba)

theorem lt_ne {a b : F} (h : a <ᶠ b) : a ≠ b :=
  fun heq => OrderedField.lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : F} (h : b <ᶠ a) : a ≠ b :=
  fun heq => OrderedField.lt_irrefl b (heq ▸ h)

theorem le_refl (a : F) : a ≤ᶠ a := Or.inr rfl

theorem le_trans {a b c : F} (h1 : a ≤ᶠ b) (h2 : b ≤ᶠ c) : a ≤ᶠ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (OrderedField.lt_trans a b c h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lt_of_lt_of_le {a b c : F} (h1 : a <ᶠ b) (h2 : b ≤ᶠ c) : a <ᶠ c := by
  rcases h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ᶠ b) (h2 : b <ᶠ c) : a <ᶠ c := by
  rcases h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right {a b : F} (h : a <ᶠ b) (c : F) : a +ᶠ c <ᶠ b +ᶠ c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_lt_add_left a b c h

theorem add_lt_add {a b c d : F} (h1 : a <ᶠ b) (h2 : c <ᶠ d) : a +ᶠ c <ᶠ b +ᶠ d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right h1 c) (OrderedField.add_lt_add_left c d b h2)

theorem add_le_add {a b c d : F} (h1 : a ≤ᶠ b) (h2 : c ≤ᶠ d) : a +ᶠ c ≤ᶠ b +ᶠ d := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (add_lt_add h1 h2)
    · exact Or.inl (add_lt_add_right h1 c)
  · rcases h2 with h2 | rfl
    · exact Or.inl (OrderedField.add_lt_add_left c d a h2)
    · exact Or.inr rfl

theorem sub_pos {a b : F} : fzero <ᶠ b -ᶠ a ↔ a <ᶠ b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h a
    rw [OrderedField.zero_add, fsub, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-ᶠa)
    rw [add_right_neg] at h1
    exact h1

theorem neg_pos {a : F} : fzero <ᶠ -ᶠa ↔ a <ᶠ fzero := by
  have h : -ᶠa = fzero -ᶠ a := (OrderedField.zero_add (-ᶠa)).symm
  rw [h, sub_pos]

theorem neg_lt_neg {a b : F} (h : a <ᶠ b) : -ᶠb <ᶠ -ᶠa := by
  rw [← sub_pos]
  have h1 : (-ᶠa) -ᶠ (-ᶠb) = b -ᶠ a := by rw [fsub, fsub, neg_neg, OrderedField.add_comm]
  rw [h1, sub_pos]; exact h

theorem neg_le_neg {a b : F} (h : a ≤ᶠ b) : -ᶠb ≤ᶠ -ᶠa := by
  rcases h with h | rfl
  · exact Or.inl (neg_lt_neg h)
  · exact Or.inr rfl

theorem zero_lt_one : (fzero : F) <ᶠ fone := by
  rcases OrderedField.lt_trichotomy (fzero : F) fone with h | h | h
  · exact h
  · exact absurd h OrderedField.zero_ne_one
  · have hneg : fzero <ᶠ (-ᶠfone : F) := neg_pos.mpr h
    have hsq : fzero <ᶠ (-ᶠfone : F) *ᶠ (-ᶠfone) := OrderedField.mul_pos _ _ hneg hneg
    rw [neg_mul_neg, mul_one] at hsq
    exact hsq

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a <ᶠ b) (hc : fzero <ᶠ c) :
    c *ᶠ a <ᶠ c *ᶠ b := by
  rw [← sub_pos]
  have heq : c *ᶠ b -ᶠ c *ᶠ a = c *ᶠ (b -ᶠ a) := by
    rw [fsub, fsub, OrderedField.left_distrib, mul_neg]
  rw [heq]
  exact OrderedField.mul_pos c (b -ᶠ a) hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a <ᶠ b) (hc : fzero <ᶠ c) :
    a *ᶠ c <ᶠ b *ᶠ c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ᶠ b) (hc : fzero ≤ᶠ c) :
    c *ᶠ a ≤ᶠ c *ᶠ b := by
  rcases hc with hc | hc
  · rcases h with h | rfl
    · exact Or.inl (mul_lt_mul_of_pos_left h hc)
    · exact Or.inr rfl
  · rw [← hc, zero_mul, zero_mul]; exact Or.inr rfl

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ᶠ b) (hc : fzero ≤ᶠ c) :
    a *ᶠ c ≤ᶠ b *ᶠ c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_nonneg {a b : F} (ha : fzero ≤ᶠ a) (hb : fzero ≤ᶠ b) : fzero ≤ᶠ a *ᶠ b := by
  have h := mul_le_mul_of_nonneg_right ha hb
  rw [zero_mul] at h; exact h

theorem inv_pos {a : F} (ha : fzero <ᶠ a) : fzero <ᶠ finv a := by
  rcases OrderedField.lt_trichotomy (fzero : F) (finv a) with h | h | h
  · exact h
  · exfalso
    have h1 := OrderedField.mul_inv_cancel a (ne_of_gt ha)
    rw [← h, mul_zero] at h1
    exact OrderedField.zero_ne_one h1
  · exfalso
    have hn : fzero <ᶠ -ᶠ(finv a) := neg_pos.mpr h
    have hp := OrderedField.mul_pos a (-ᶠfinv a) ha hn
    rw [mul_neg, OrderedField.mul_inv_cancel a (ne_of_gt ha)] at hp
    exact lt_asymm zero_lt_one (neg_pos.mp hp)

-- Natural powers
def fpow (a : F) : Nat → F
  | 0 => fone
  | n + 1 => a *ᶠ fpow a n

theorem fpow_pos {a : F} (ha : fzero <ᶠ a) : ∀ n : Nat, fzero <ᶠ fpow a n
  | 0 => zero_lt_one
  | n + 1 => OrderedField.mul_pos a (fpow a n) ha (fpow_pos ha n)

theorem fpow_nonneg {a : F} (ha : fzero ≤ᶠ a) : ∀ n : Nat, fzero ≤ᶠ fpow a n
  | 0 => Or.inl zero_lt_one
  | n + 1 => mul_nonneg ha (fpow_nonneg ha n)

theorem fpow_add (a : F) : ∀ m n : Nat, fpow a (m + n) = fpow a m *ᶠ fpow a n
  | 0, n => by simp [fpow, OrderedField.one_mul]
  | m + 1, n => by
    rw [Nat.succ_add, fpow, fpow, fpow_add a m n, OrderedField.mul_assoc]

theorem fpow_mul (a b : F) : ∀ n : Nat, fpow (a *ᶠ b) n = fpow a n *ᶠ fpow b n
  | 0 => by simp [fpow, OrderedField.one_mul]
  | n + 1 => by
    rw [fpow, fpow, fpow, fpow_mul a b n,
        OrderedField.mul_assoc a b, ← OrderedField.mul_assoc b (fpow a n),
        OrderedField.mul_comm b (fpow a n), OrderedField.mul_assoc (fpow a n) b,
        ← OrderedField.mul_assoc a (fpow a n)]

theorem fpow_lt_fpow_of_lt {a b : F} (ha : fzero <ᶠ a) (hab : a <ᶠ b) :
    ∀ n : Nat, 0 < n → fpow a n <ᶠ fpow b n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [fpow, mul_one]; exact hab
  | n + 2, _ => by
    have hb : fzero <ᶠ b := OrderedField.lt_trans _ _ _ ha hab
    have ih := fpow_lt_fpow_of_lt ha hab (n + 1) (Nat.succ_pos n)
    have h1 := mul_lt_mul_of_pos_right hab (fpow_pos ha (n + 1))
    have h2 := mul_lt_mul_of_pos_left ih hb
    exact OrderedField.lt_trans _ _ _ h1 h2

theorem fpow_le_fpow_of_le {a b : F} (ha : fzero ≤ᶠ a) (hab : a ≤ᶠ b) :
    ∀ n : Nat, fpow a n ≤ᶠ fpow b n
  | 0 => le_refl fone
  | n + 1 => by
    have hb : fzero ≤ᶠ b := le_trans ha hab
    have ih := fpow_le_fpow_of_le ha hab n
    have h1 := mul_le_mul_of_nonneg_right hab (fpow_nonneg ha n)
    have h2 := mul_le_mul_of_nonneg_left ih hb
    exact le_trans h1 h2

-- Embedding Nat, Int, Rat into F
def ofNat : Nat → F
  | 0 => fzero
  | n + 1 => ofNat n +ᶠ fone

def ofInt : Int → F
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -ᶠ(ofNat (n + 1))

def ofRat (p : Int) (q : Nat) : F := ofInt p /ᶠ ofNat q

theorem ofNat_add (m : Nat) : ∀ n : Nat, ofNat (m + n) = (ofNat m : F) +ᶠ ofNat n
  | 0 => by simp [ofNat, add_zero]
  | n + 1 => by rw [Nat.add_succ, ofNat, ofNat_add m n, ofNat, OrderedField.add_assoc]

theorem ofNat_mul (m : Nat) : ∀ n : Nat, ofNat (m * n) = (ofNat m : F) *ᶠ ofNat n
  | 0 => by simp [ofNat, mul_zero]
  | n + 1 => by
    rw [Nat.mul_succ, ofNat_add, ofNat_mul m n, ofNat, OrderedField.left_distrib, mul_one]

theorem ofNat_pos : ∀ n : Nat, 0 < n → (fzero : F) <ᶠ ofNat n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [ofNat, OrderedField.zero_add]; exact zero_lt_one
  | n + 2, _ => by
    rw [ofNat]
    have h1 := ofNat_pos (n + 1) (Nat.succ_pos n)
    have h2 := add_lt_add h1 zero_lt_one
    rw [add_zero] at h2; exact h2

private theorem ofInt_ofNat_add_negSucc (m n : Nat) :
    ofInt (Int.ofNat m + Int.negSucc n) = (ofNat m : F) +ᶠ (-ᶠofNat (n + 1)) := by
  by_cases h : n + 1 ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hi : Int.ofNat (k + (n + 1)) + Int.negSucc n = Int.ofNat k := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    rw [hi, ofInt, ofNat_add, OrderedField.add_assoc, add_right_neg, add_zero]
  · have h2 : m ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    have hi : Int.ofNat m + Int.negSucc (m + k) = Int.negSucc k := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    rw [hi, ofInt]
    have hnat : m + k + 1 = m + (k + 1) := by omega
    rw [hnat, ofNat_add m (k + 1), neg_add, ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]

theorem ofInt_add (a b : Int) : ofInt (a + b) = (ofInt a : F) +ᶠ ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n => exact ofInt_ofNat_add_negSucc m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, OrderedField.add_comm]
      exact ofInt_ofNat_add_negSucc n m
    | negSucc n =>
      have hi : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [hi, ofInt, ofInt, ofInt]
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hnat, ofNat_add, neg_add]

theorem ofInt_neg (a : Int) : ofInt (-a) = -ᶠ(ofInt a : F) := by
  apply add_left_cancel (a := ofInt a)
  rw [← ofInt_add, Int.add_right_neg, add_right_neg]; rfl

theorem ofInt_mul (a b : Int) : ofInt (a * b) = (ofInt a : F) *ᶠ ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have hi : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [hi, ofInt_neg, ofInt, ofNat_mul, ofInt, ofInt, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hi : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [hi, ofInt_neg, ofInt, ofNat_mul, ofInt, ofInt, neg_mul]
    | negSucc n =>
      have hi : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [hi, ofInt, ofNat_mul, ofInt, ofInt, neg_mul_neg]

theorem ofInt_pos {a : Int} (h : 0 < a) : (fzero : F) <ᶠ ofInt a := by
  cases a with
  | ofNat n =>
    have hn : 0 < n := by rw [Int.ofNat_eq_natCast] at h; omega
    exact ofNat_pos n hn
  | negSucc n =>
    rw [Int.negSucc_eq] at h; omega

theorem ofInt_neg_lt {a : Int} (h : a < 0) : (ofInt a : F) <ᶠ fzero := by
  rw [← neg_pos, ← ofInt_neg]; exact ofInt_pos (by omega)

theorem ofInt_nonneg {a : Int} (h : 0 ≤ a) : (fzero : F) ≤ᶠ ofInt a := by
  by_cases h0 : a = 0
  · subst h0; exact Or.inr rfl
  · exact Or.inl (ofInt_pos (by omega))

theorem ofInt_nonpos {a : Int} (h : a ≤ 0) : (ofInt a : F) ≤ᶠ fzero := by
  by_cases h0 : a = 0
  · subst h0; exact Or.inr rfl
  · exact Or.inl (ofInt_neg_lt (by omega))

theorem ofInt_ne_zero {a : Int} (h : a ≠ 0) : (ofInt a : F) ≠ fzero := by
  by_cases hp : 0 < a
  · exact ne_of_gt (ofInt_pos hp)
  · exact lt_ne (ofInt_neg_lt (by omega))

-- Evaluate univariate integer polynomial [c_0, c_1, ..., c_d]
def evalPoly (p : List Int) (x : F) : F :=
  match p with
  | [] => fzero
  | c :: cs => ofInt c +ᶠ x *ᶠ evalPoly cs x

-- Evaluate bivariate integer polynomial as list of (i, j, c)
def evalBivar (p : List (Nat × Nat × Int)) (s t : F) : F :=
  match p with
  | [] => fzero
  | (i, j, c) :: rest => ofInt c *ᶠ fpow s i *ᶠ fpow t j +ᶠ evalBivar rest s t

end BasicField

section Sqrt5Field
variable {F : Type} [OrderedFieldSqrt5 F]

def ofZ5 (c : Int × Int) : F := ofInt c.1 +ᶠ ofInt c.2 *ᶠ OrderedFieldSqrt5.sq5

def evalPoly5 (p : List (Int × Int)) (x : F) : F :=
  match p with
  | [] => fzero
  | c :: cs => ofZ5 c +ᶠ x *ᶠ evalPoly5 cs x

/-- Exact computable sign of a + b*√5 in Z[√5]. -/
def sgnZ5Aux (a b : Int) : Int :=
  if a = 0 ∧ b = 0 then 0
  else if a ≥ 0 ∧ b ≥ 0 then 1
  else if a ≤ 0 ∧ b ≤ 0 then -1
  else if a > 0 then (if a * a - 5 * b * b > 0 then 1 else -1)
  else (if a * a - 5 * b * b > 0 then -1 else 1)

def sgnZ5 (c : Int × Int) : Int := sgnZ5Aux c.1 c.2

theorem sq5_sq_eq : (OrderedFieldSqrt5.sq5 : F) *ᶠ OrderedFieldSqrt5.sq5 = ofInt 5 := by
  have h5 : (ofInt 5 : F) = fone +ᶠ (fone +ᶠ (fone +ᶠ (fone +ᶠ fone))) := by
    simp only [ofInt, ofNat]
    rw [OrderedField.zero_add, OrderedField.add_assoc, OrderedField.add_assoc,
        OrderedField.add_assoc]
  rw [h5]; exact OrderedFieldSqrt5.sq5_sq

private theorem sq5_term_sq (b : Int) :
    (ofInt b *ᶠ OrderedFieldSqrt5.sq5 : F) *ᶠ (ofInt b *ᶠ OrderedFieldSqrt5.sq5) =
      ofInt (5 * b * b) := by
  rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc OrderedFieldSqrt5.sq5,
      OrderedField.mul_comm OrderedFieldSqrt5.sq5 (ofInt b),
      OrderedField.mul_assoc (ofInt b), sq5_sq_eq,
      ← ofInt_mul, ← ofInt_mul]
  congr 1; rw [Int.mul_comm b 5, ← Int.mul_assoc, Int.mul_comm b 5]

private theorem mod5_sq_zero (n : Nat) (h : (n * n) % 5 = 0) : n % 5 = 0 := by
  have h1 : (n % 5) * (n % 5) % 5 = 0 := by rw [← Nat.mul_mod]; exact h
  have hlt : n % 5 < 5 := Nat.mod_lt n (by omega)
  match hr : n % 5 with
  | 0 => rfl
  | 1 => rw [hr] at h1; contradiction
  | 2 => rw [hr] at h1; contradiction
  | 3 => rw [hr] at h1; contradiction
  | 4 => rw [hr] at h1; contradiction
  | k + 5 => omega

private theorem five_mul_sq (k : Nat) : (5 * k) * (5 * k) = 5 * (5 * (k * k)) := by
  rw [Nat.mul_assoc 5 k (5 * k), ← Nat.mul_assoc k 5 k, Nat.mul_comm k 5, Nat.mul_assoc 5 k k]

private theorem nat_sq_ne_five_sq : ∀ n m : Nat, m > 0 → n * n ≠ 5 * (m * m) := by
  intro n m
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    intro hm h
    have h5n : n % 5 = 0 := mod5_sq_zero n (by omega)
    obtain ⟨n', rfl⟩ : ∃ n', n = 5 * n' := ⟨n / 5, by omega⟩
    have hm2 : m * m = 5 * (n' * n') := by
      have h1 : 5 * (5 * (n' * n')) = 5 * (m * m) := (five_mul_sq n').symm.trans h
      omega
    have h5m : m % 5 = 0 := mod5_sq_zero m (by omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = 5 * m' := ⟨m / 5, by omega⟩
    have hm'pos : m' > 0 := by omega
    have hm'lt : m' < 5 * m' := by omega
    have hn'eq : n' * n' = 5 * (m' * m') := by
      have h1 : 5 * (5 * (m' * m')) = 5 * (n' * n') := (five_mul_sq m').symm.trans hm2
      omega
    exact ih m' hm'lt n' hm'pos hn'eq

private theorem int_sq_ne_five_sq (a b : Int) (hb : b ≠ 0) : a * a ≠ 5 * b * b := by
  intro h
  have ha : (a.natAbs : Int) * (a.natAbs : Int) = a * a := Int.natAbs_mul_self
  have hb2 : (b.natAbs : Int) * (b.natAbs : Int) = b * b := Int.natAbs_mul_self
  have hnat : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 : ((a.natAbs * a.natAbs : Nat) : Int) = ((5 * (b.natAbs * b.natAbs) : Nat) : Int) := by
      push_cast
      rw [ha, hb2, ← Int.mul_assoc]
      exact h
    exact Int.ofNat.inj h1
  exact nat_sq_ne_five_sq a.natAbs b.natAbs (Int.natAbs_pos.mpr hb) hnat

theorem ofZ5_pos_of_sgn {c : Int × Int} (h : sgnZ5 c = 1) : (fzero : F) <ᶠ ofZ5 c := by
  rcases c with ⟨a, b⟩
  simp only [ofZ5, sgnZ5] at h ⊢
  have hsq : (fzero : F) <ᶠ OrderedFieldSqrt5.sq5 := OrderedFieldSqrt5.sq5_pos
  unfold sgnZ5Aux at h
  split at h
  · omega
  · rename_i h0
    split at h
    · rename_i hpp
      by_cases ha0 : a = 0
      · subst ha0
        have hbpos : 0 < b := by omega
        rw [show (ofInt 0 : F) = fzero from rfl, OrderedField.zero_add]
        exact OrderedField.mul_pos _ _ (ofInt_pos hbpos) hsq
      · have h1 : (fzero : F) <ᶠ ofInt a := ofInt_pos (by omega : 0 < a)
        have h2 := mul_nonneg (ofInt_nonneg hpp.2) (Or.inl hsq)
        have hzero : (fzero : F) +ᶠ (ofInt b *ᶠ OrderedFieldSqrt5.sq5) = ofInt b *ᶠ OrderedFieldSqrt5.sq5 := OrderedField.zero_add (ofInt b *ᶠ OrderedFieldSqrt5.sq5)
        exact lt_of_le_of_lt (hzero.symm ▸ h2) (add_lt_add_right h1 (ofInt b *ᶠ OrderedFieldSqrt5.sq5))
    · rename_i hpp
      split at h
      · omega
      · rename_i hnn
        split at h
        · rename_i ha
          have hd : a * a - 5 * b * b > 0 := by
            split at h <;> omega
          have hb : b < 0 := by omega
          have hpos_sum : (fzero : F) <ᶠ ofInt a +ᶠ ofInt (-b) *ᶠ OrderedFieldSqrt5.sq5 := by
            have h1 : (fzero : F) <ᶠ ofInt a := ofInt_pos ha
            have h2 := OrderedField.mul_pos _ _ (ofInt_pos (by omega : 0 < -b)) hsq
            have h3 := add_lt_add h1 h2
            rw [add_zero] at h3; exact h3
          have hprod : ((ofInt a : F) +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) *ᶠ
              (ofInt a +ᶠ ofInt (-b) *ᶠ OrderedFieldSqrt5.sq5) = ofInt (a * a - 5 * b * b) := by
            rw [ofInt_neg, neg_mul]
            have hstep : ∀ u v : F, (u +ᶠ v) *ᶠ (u +ᶠ (-ᶠv)) = u *ᶠ u +ᶠ (-ᶠ(v *ᶠ v)) := by
              intro u v
              rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
                  mul_neg, mul_neg, OrderedField.add_assoc (u *ᶠ u),
                  ← OrderedField.add_assoc (-ᶠ(u *ᶠ v)), OrderedField.mul_comm v u,
                  OrderedField.add_left_neg, OrderedField.zero_add]
            rw [hstep, sq5_term_sq, ← ofInt_mul, ← ofInt_neg, ← ofInt_add]
            rw [← Int.sub_eq_add_neg]
          have hprod_pos : (fzero : F) <ᶠ (ofInt a +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) *ᶠ
              (ofInt a +ᶠ ofInt (-b) *ᶠ OrderedFieldSqrt5.sq5) := by
            rw [hprod]; exact ofInt_pos hd
          rcases OrderedField.lt_trichotomy (fzero : F) (ofInt a +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) with
            hres | heq | hneg
          · exact hres
          · rw [← heq, zero_mul] at hprod_pos; exact absurd hprod_pos (OrderedField.lt_irrefl _)
          · exfalso
            have hn := OrderedField.mul_pos _ _ (neg_pos.mpr hneg) hpos_sum
            rw [neg_mul] at hn
            exact lt_asymm hprod_pos (neg_pos.mp hn)
        · rename_i ha
          have hne : a * a ≠ 5 * b * b := int_sq_ne_five_sq a b (by omega)
          have hd : 5 * b * b - a * a > 0 := by
            split at h <;> omega
          have ha_lt : a < 0 := by omega
          have hb_gt : b > 0 := by omega
          have hpos_sum : (fzero : F) <ᶠ ofInt (-a) +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5 := by
            have h1 : (fzero : F) <ᶠ ofInt (-a) := ofInt_pos (by omega : 0 < -a)
            have h2 := OrderedField.mul_pos _ _ (ofInt_pos hb_gt) hsq
            have h3 := add_lt_add h1 h2
            rw [add_zero] at h3; exact h3
          have hprod : ((ofInt a : F) +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) *ᶠ
              (ofInt (-a) +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) = ofInt (5 * b * b - a * a) := by
            rw [ofInt_neg]
            have hstep : ∀ u v : F, (u +ᶠ v) *ᶠ ((-ᶠu) +ᶠ v) = v *ᶠ v +ᶠ (-ᶠ(u *ᶠ u)) := by
              intro u v
              rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
                  mul_neg, mul_neg, OrderedField.mul_comm v u,
                  OrderedField.add_comm (-ᶠ(u *ᶠ u)) (u *ᶠ v),
                  OrderedField.add_assoc (u *ᶠ v),
                  ← OrderedField.add_assoc (-ᶠ(u *ᶠ u)) (-ᶠ(u *ᶠ v)),
                  OrderedField.add_comm (-ᶠ(u *ᶠ u)) (-ᶠ(u *ᶠ v)),
                  OrderedField.add_assoc (-ᶠ(u *ᶠ v)) (-ᶠ(u *ᶠ u)) (v *ᶠ v),
                  ← OrderedField.add_assoc (u *ᶠ v) (-ᶠ(u *ᶠ v)),
                  add_right_neg, OrderedField.zero_add,
                  OrderedField.add_comm (-ᶠ(u *ᶠ u))]
            rw [hstep, sq5_term_sq, ← ofInt_mul, ← ofInt_neg, ← ofInt_add]
            rw [← Int.sub_eq_add_neg]
          have hprod_pos : (fzero : F) <ᶠ (ofInt a +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) *ᶠ
              (ofInt (-a) +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) := by
            rw [hprod]; exact ofInt_pos hd
          rcases OrderedField.lt_trichotomy (fzero : F) (ofInt a +ᶠ ofInt b *ᶠ OrderedFieldSqrt5.sq5) with
            hres | heq | hneg
          · exact hres
          · rw [← heq, zero_mul] at hprod_pos; exact absurd hprod_pos (OrderedField.lt_irrefl _)
          · exfalso
            have hn := OrderedField.mul_pos _ _ (neg_pos.mpr hneg) hpos_sum
            rw [neg_mul] at hn
            exact lt_asymm hprod_pos (neg_pos.mp hn)

private theorem sgnZ5Aux_neg (a b : Int) (h : sgnZ5Aux a b = -1) : sgnZ5Aux (-a) (-b) = 1 := by
  unfold sgnZ5Aux at h ⊢
  have hsq : (-a) * (-a) - 5 * (-b) * (-b) = a * a - 5 * b * b := by
    rw [Int.neg_mul_neg, Int.mul_assoc 5 (-b) (-b), Int.neg_mul_neg, ← Int.mul_assoc]
  rw [hsq]
  by_cases h0 : a = 0 ∧ b = 0
  · simp [h0] at h
  · have h0' : ¬(-a = 0 ∧ -b = 0) := by omega
    simp only [h0, h0', ↓reduceIte] at h ⊢
    by_cases hpp : a ≥ 0 ∧ b ≥ 0
    · simp only [hpp, and_self, ↓reduceIte] at h; omega
    · by_cases hnn : a ≤ 0 ∧ b ≤ 0
      · have hpp' : -a ≥ 0 ∧ -b ≥ 0 := by omega
        simp only [hpp', and_self, ↓reduceIte]
      · have hpp' : ¬(-a ≥ 0 ∧ -b ≥ 0) := by omega
        have hnn' : ¬(-a ≤ 0 ∧ -b ≤ 0) := by omega
        simp only [hpp, hnn, hpp', hnn', ↓reduceIte] at h ⊢
        by_cases ha : a > 0
        · have ha' : ¬(-a > 0) := by omega
          simp only [ha, ha', ↓reduceIte] at h ⊢
          by_cases hd : a * a - 5 * b * b > 0
          · simp only [hd, ↓reduceIte] at h; omega
          · simp only [hd, ↓reduceIte]
        · have ha' : -a > 0 := by omega
          simp only [ha, ha', ↓reduceIte] at h ⊢
          by_cases hd : a * a - 5 * b * b > 0
          · simp only [hd, ↓reduceIte]
          · simp only [hd, ↓reduceIte] at h; omega

theorem ofZ5_neg_of_sgn {c : Int × Int} (h : sgnZ5 c = -1) : (ofZ5 c : F) <ᶠ fzero := by
  have hp : (fzero : F) <ᶠ ofZ5 (-c.1, -c.2) := ofZ5_pos_of_sgn (sgnZ5Aux_neg c.1 c.2 h)
  have heq : (ofZ5 (-c.1, -c.2) : F) = -ᶠofZ5 c := by
    simp only [ofZ5, ofInt_neg, neg_mul, neg_add]
  rw [heq] at hp
  exact neg_pos.mp hp

theorem ofZ5_zero_of_sgn {c : Int × Int} (h : sgnZ5 c = 0) : (ofZ5 c : F) = fzero := by
  rcases c with ⟨a, b⟩
  simp only [ofZ5, sgnZ5] at h ⊢
  unfold sgnZ5Aux at h
  split at h
  · rename_i h0
    rcases h0 with ⟨rfl, rfl⟩
    rw [show (ofInt 0 : F) = fzero from rfl, zero_mul, add_zero]
  · split at h
    · omega
    · split at h
      · omega
      · split at h
        · split at h <;> omega
        · split at h <;> omega

end Sqrt5Field
end FiveVortex
