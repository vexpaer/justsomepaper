/-
  VLBMConjecture/FieldOps.lean
  Pure Init-only ordered field abstraction, 2x2/3x3/4x4 matrix operations,
  Sylvester leading principal minors, and square/quadratic positivity lemmas.
-/
namespace VLBMConjecture
/-- Minimal ordered field axioms for exact algebraic and positivity proofs. -/
class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  lt : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
section FieldOps
variable {K : Type} [F : OrderedField K]
def fzero : K := OrderedField.zero
def fone : K := OrderedField.one
def fadd (a b : K) : K := OrderedField.add a b
def fmul (a b : K) : K := OrderedField.mul a b
def fneg (a : K) : K := OrderedField.neg a
def fsub (a b : K) : K := fadd a (fneg b)
def finv (a : K) : K := OrderedField.inv a
def fdiv (a b : K) : K := fmul a (finv b)
def flt (a b : K) : Prop := OrderedField.lt a b
def fle (a b : K) : Prop := flt a b ∨ a = b
infixl:65 " +f " => fadd
infixl:65 " -f " => fsub
infixl:70 " *f " => fmul
infixl:70 " /f " => fdiv
prefix:75 "-f " => fneg
infix:50 " <f " => flt
infix:50 " <=f " => fle
def natToF : Nat → K
  | 0 => fzero
  | n + 1 => natToF n +f fone
def intToF : Int → K
  | Int.ofNat n => natToF n
  | Int.negSucc n => -f natToF (n + 1)
theorem add_assoc_f (a b c : K) : (a +f b) +f c = a +f (b +f c) := OrderedField.add_assoc a b c
theorem add_comm_f (a b : K) : a +f b = b +f a := OrderedField.add_comm a b
theorem zero_add_f (a : K) : fzero +f a = a := OrderedField.zero_add a
theorem add_neg_cancel_f (a : K) : a +f (-f a) = fzero := OrderedField.add_neg_cancel a
theorem mul_assoc_f (a b c : K) : (a *f b) *f c = a *f (b *f c) := OrderedField.mul_assoc a b c
theorem mul_comm_f (a b : K) : a *f b = b *f a := OrderedField.mul_comm a b
theorem one_mul_f (a : K) : fone *f a = a := OrderedField.one_mul a
theorem left_distrib_f (a b c : K) : a *f (b +f c) = a *f b +f a *f c := OrderedField.left_distrib a b c
theorem mul_inv_cancel_f {a : K} (ha : a ≠ fzero) : a *f finv a = fone := OrderedField.mul_inv_cancel a ha
theorem zero_ne_one_f : (fzero : K) ≠ fone := OrderedField.zero_ne_one
theorem lt_irrefl_f (a : K) : ¬ (a <f a) := OrderedField.lt_irrefl a
theorem lt_trans_f {a b c : K} : a <f b → b <f c → a <f c := OrderedField.lt_trans a b c
theorem lt_total_f (a b : K) : a <f b ∨ a = b ∨ b <f a := OrderedField.lt_total a b
theorem add_lt_add_left_f {a b : K} (c : K) : a <f b → c +f a <f c +f b := OrderedField.add_lt_add_left a b c
theorem mul_pos_f {a b : K} : fzero <f a → fzero <f b → fzero <f (a *f b) := OrderedField.mul_pos a b
theorem add_zero_f (a : K) : a +f fzero = a := by
  rw [add_comm_f, zero_add_f]
theorem mul_one_f (a : K) : a *f fone = a := by
  rw [mul_comm_f, one_mul_f]
theorem right_distrib_f (a b c : K) : (a +f b) *f c = a *f c +f b *f c := by
  rw [mul_comm_f, left_distrib_f, mul_comm_f c a, mul_comm_f c b]
theorem mul_zero_f (a : K) : a *f fzero = fzero := by
  have h1 : a *f fzero +f a *f fzero = a *f fzero +f fzero := by
    rw [← left_distrib_f, zero_add_f, add_zero_f]
  have h2 := congrArg (fun x => x +f (-f (a *f fzero))) h1
  rw [add_assoc_f, add_neg_cancel_f, add_zero_f] at h2
  rw [add_neg_cancel_f] at h2
  exact h2
theorem zero_mul_f (a : K) : fzero *f a = fzero := by
  rw [mul_comm_f]; exact mul_zero_f a
theorem neg_mul_f (a b : K) : (-f a) *f b = -f (a *f b) := by
  have h : a *f b +f (-f a) *f b = fzero := by
    rw [← right_distrib_f, add_neg_cancel_f, zero_mul_f]
  have h2 := congrArg (fun x => (-f (a *f b)) +f x) h
  rw [← add_assoc_f, add_comm_f (-f (a *f b)) (a *f b),
      add_neg_cancel_f, zero_add_f, add_zero_f] at h2
  exact h2
theorem mul_neg_f (a b : K) : a *f (-f b) = -f (a *f b) := by
  rw [mul_comm_f, neg_mul_f, mul_comm_f]
theorem neg_neg_f (a : K) : -f (-f a) = a := by
  have h : (-f a) +f (-f (-f a)) = (-f a) +f a := by
    rw [add_neg_cancel_f, add_comm_f, add_neg_cancel_f]
  have h2 := congrArg (fun x => a +f x) h
  rw [← add_assoc_f, add_neg_cancel_f, zero_add_f,
      ← add_assoc_f, add_neg_cancel_f, zero_add_f] at h2
  exact h2
theorem neg_add_f (a b : K) : -f (a +f b) = (-f a) +f (-f b) := by
  have h : (a +f b) +f ((-f a) +f (-f b)) = fzero := by
    rw [add_assoc_f, ← add_assoc_f b (-f a) (-f b), add_comm_f b (-f a),
        ← add_assoc_f a (-f a +f b) (-f b), ← add_assoc_f a (-f a) b,
        add_neg_cancel_f, zero_add_f, add_neg_cancel_f]
  have h2 := congrArg (fun x => (-f (a +f b)) +f x) h
  rw [← add_assoc_f, add_comm_f (-f (a +f b)) (a +f b),
      add_neg_cancel_f, zero_add_f, add_zero_f] at h2
  exact h2.symm
theorem neg_zero_f : -f (fzero : K) = fzero := by
  have h := add_neg_cancel_f (fzero : K)
  rw [zero_add_f] at h
  exact h
theorem sub_eq_add_neg_f (a b : K) : a -f b = a +f (-f b) := rfl
theorem sub_self_f (a : K) : a -f a = fzero := add_neg_cancel_f a
theorem inv_mul_cancel_f {a : K} (ha : a ≠ fzero) : finv a *f a = fone := by
  rw [mul_comm_f]; exact mul_inv_cancel_f ha
theorem sq_nonneg_f (a : K) : fzero <=f (a *f a) := by
  rcases lt_total_f fzero a with hpos | heq | hneg
  · exact Or.inl (mul_pos_f hpos hpos)
  · rw [← heq, zero_mul_f]; exact Or.inr rfl
  · have hpos : fzero <f (-f a) := by
      have h1 := add_lt_add_left_f (-f a) hneg
      rw [add_comm_f (-f a) a, add_neg_cancel_f, add_zero_f] at h1
      exact h1
    have hsq := mul_pos_f hpos hpos
    rw [neg_mul_f, mul_neg_f, neg_neg_f] at hsq
    exact Or.inl hsq
theorem zero_lt_one_f : (fzero : K) <f fone := by
  rcases lt_total_f (fzero : K) fone with h | h | h
  · exact h
  · exact absurd h zero_ne_one_f
  · have h1 : (fzero : K) <f (-f (fone : K)) := by
      have h2 := add_lt_add_left_f (-f (fone : K)) h
      rw [add_comm_f (-f fone) fone, add_neg_cancel_f, add_zero_f] at h2
      exact h2
    have hsq := mul_pos_f h1 h1
    rw [neg_mul_f, mul_neg_f, neg_neg_f, one_mul_f] at hsq
    exact absurd (lt_trans_f hsq h) (lt_irrefl_f fzero)
theorem two_pos_f : (fzero : K) <f (fone +f fone) := by
  have h1 : (fone : K) <f (fone +f fone) := by
    have h2 := add_lt_add_left_f (fone : K) zero_lt_one_f
    rw [add_zero_f] at h2
    exact h2
  exact lt_trans_f zero_lt_one_f h1
theorem add_pos_f {a b : K} (ha : fzero <f a) (hb : fzero <f b) : fzero <f (a +f b) := by
  have h1 := add_lt_add_left_f a hb
  rw [add_zero_f] at h1
  exact lt_trans_f ha h1
theorem add_nonneg_pos_f {a b : K} (ha : fzero <=f a) (hb : fzero <f b) : fzero <f (a +f b) := by
  rcases ha with h | h
  · exact add_pos_f h hb
  · rw [← h, zero_add_f]; exact hb
theorem add_pos_nonneg_f {a b : K} (ha : fzero <f a) (hb : fzero <=f b) : fzero <f (a +f b) := by
  rcases hb with h | h
  · exact add_pos_f ha h
  · rw [← h, add_zero_f]; exact ha
theorem mul_nonneg_f {a b : K} (ha : fzero <=f a) (hb : fzero <=f b) : fzero <=f (a *f b) := by
  rcases ha with ha_lt | ha_eq
  · rcases hb with hb_lt | hb_eq
    · exact Or.inl (mul_pos_f ha_lt hb_lt)
    · rw [← hb_eq, mul_zero_f]; exact Or.inr rfl
  · rw [← ha_eq, zero_mul_f]; exact Or.inr rfl
theorem inv_pos_f {a : K} (ha : fzero <f a) : fzero <f finv a := by
  have hne : a ≠ fzero := fun h => by rw [h] at ha; exact lt_irrefl_f fzero ha
  rcases lt_total_f fzero (finv a) with h | h | h
  · exact h
  · have hm := mul_inv_cancel_f hne
    rw [← h, mul_zero_f] at hm
    exact absurd hm zero_ne_one_f
  · have hneg : fzero <f (-f finv a) := by
      have h1 := add_lt_add_left_f (-f finv a) h
      rw [add_comm_f (-f finv a) (finv a), add_neg_cancel_f, add_zero_f] at h1
      exact h1
    have hprod := mul_pos_f ha hneg
    rw [mul_neg_f, mul_inv_cancel_f hne] at hprod
    have hbot := add_pos_f hprod zero_lt_one_f
    rw [add_comm_f (-f fone) fone, add_neg_cancel_f] at hbot
    exact absurd hbot (lt_irrefl_f fzero)
theorem div_pos_f {a b : K} (ha : fzero <f a) (hb : fzero <f b) : fzero <f (a /f b) :=
  mul_pos_f ha (inv_pos_f hb)
theorem pos_ne_zero_f {a : K} (ha : fzero <f a) : a ≠ fzero :=
  fun h => by rw [h] at ha; exact lt_irrefl_f fzero ha
theorem lt_of_sub_pos_f {a b : K} (h : fzero <f (b -f a)) : a <f b := by
  have h1 := add_lt_add_left_f a h
  rw [add_zero_f, sub_eq_add_neg_f, add_comm_f b (-f a), ← add_assoc_f,
      add_neg_cancel_f, zero_add_f] at h1
  exact h1
theorem sub_pos_of_lt_f {a b : K} (h : a <f b) : fzero <f (b -f a) := by
  have h1 := add_lt_add_left_f (-f a) h
  rw [add_comm_f (-f a) a, add_neg_cancel_f, add_comm_f (-f a) b] at h1
  exact h1
theorem natToF_pos {n : Nat} (hn : 0 < n) : (fzero : K) <f natToF n := by
  match n with
  | 0 => contradiction
  | 1 =>
    show (fzero : K) <f ((fzero : K) +f fone)
    rw [zero_add_f]
    exact zero_lt_one_f
  | k + 2 =>
    have hk := natToF_pos (Nat.succ_pos k)
    exact add_pos_f hk zero_lt_one_f
end FieldOps
/-- 2x2 matrices over K. -/
structure Mat2 (K : Type) where
  m00 : K
  m01 : K
  m10 : K
  m11 : K
/-- 3x3 matrices over K. -/
structure Mat3 (K : Type) where
  m00 : K
  m01 : K
  m02 : K
  m10 : K
  m11 : K
  m12 : K
  m20 : K
  m21 : K
  m22 : K
/-- 4x4 matrices over K. -/
structure Mat4 (K : Type) where
  m00 : K
  m01 : K
  m02 : K
  m03 : K
  m10 : K
  m11 : K
  m12 : K
  m13 : K
  m20 : K
  m21 : K
  m22 : K
  m23 : K
  m30 : K
  m31 : K
  m32 : K
  m33 : K
section Matrices
variable {K : Type} [OrderedField K]
def Mat2.mul (A B : Mat2 K) : Mat2 K where
  m00 := A.m00 *f B.m00 +f A.m01 *f B.m10
  m01 := A.m00 *f B.m01 +f A.m01 *f B.m11
  m10 := A.m10 *f B.m00 +f A.m11 *f B.m10
  m11 := A.m10 *f B.m01 +f A.m11 *f B.m11
def Mat2.IsSym (A : Mat2 K) : Prop := A.m01 = A.m10
def Mat2.det (A : Mat2 K) : K := A.m00 *f A.m11 -f A.m01 *f A.m10
def Mat2.tr (A : Mat2 K) : K := A.m00 +f A.m11
def Mat2.disc (A : Mat2 K) : K := A.tr *f A.tr -f (natToF 4) *f A.det
def Mat2.IsSPD (P : Mat2 K) : Prop :=
  P.IsSym ∧ fzero <f P.m00 ∧ fzero <f P.det
def Mat3.mul (A B : Mat3 K) : Mat3 K where
  m00 := A.m00 *f B.m00 +f A.m01 *f B.m10 +f A.m02 *f B.m20
  m01 := A.m00 *f B.m01 +f A.m01 *f B.m11 +f A.m02 *f B.m21
  m02 := A.m00 *f B.m02 +f A.m01 *f B.m12 +f A.m02 *f B.m22
  m10 := A.m10 *f B.m00 +f A.m11 *f B.m10 +f A.m12 *f B.m20
  m11 := A.m10 *f B.m01 +f A.m11 *f B.m11 +f A.m12 *f B.m21
  m12 := A.m10 *f B.m02 +f A.m11 *f B.m12 +f A.m12 *f B.m22
  m20 := A.m20 *f B.m00 +f A.m21 *f B.m10 +f A.m22 *f B.m20
  m21 := A.m20 *f B.m01 +f A.m21 *f B.m11 +f A.m22 *f B.m21
  m22 := A.m20 *f B.m02 +f A.m21 *f B.m12 +f A.m22 *f B.m22
def Mat3.IsSym (A : Mat3 K) : Prop :=
  A.m01 = A.m10 ∧ A.m02 = A.m20 ∧ A.m12 = A.m21
def Mat3.minor1 (A : Mat3 K) : K := A.m00
def Mat3.minor2 (A : Mat3 K) : K := A.m00 *f A.m11 -f A.m01 *f A.m10
def Mat3.det (A : Mat3 K) : K :=
  A.m00 *f (A.m11 *f A.m22 -f A.m12 *f A.m21)
  -f A.m01 *f (A.m10 *f A.m22 -f A.m12 *f A.m20)
  +f A.m02 *f (A.m10 *f A.m21 -f A.m11 *f A.m20)
def Mat3.IsSPD (P : Mat3 K) : Prop :=
  P.IsSym ∧ fzero <f P.minor1 ∧ fzero <f P.minor2 ∧ fzero <f P.det
def Mat4.mul (A B : Mat4 K) : Mat4 K where
  m00 := A.m00 *f B.m00 +f A.m01 *f B.m10 +f A.m02 *f B.m20 +f A.m03 *f B.m30
  m01 := A.m00 *f B.m01 +f A.m01 *f B.m11 +f A.m02 *f B.m21 +f A.m03 *f B.m31
  m02 := A.m00 *f B.m02 +f A.m01 *f B.m12 +f A.m02 *f B.m22 +f A.m03 *f B.m32
  m03 := A.m00 *f B.m03 +f A.m01 *f B.m13 +f A.m02 *f B.m23 +f A.m03 *f B.m33
  m10 := A.m10 *f B.m00 +f A.m11 *f B.m10 +f A.m12 *f B.m20 +f A.m13 *f B.m30
  m11 := A.m10 *f B.m01 +f A.m11 *f B.m11 +f A.m12 *f B.m21 +f A.m13 *f B.m31
  m12 := A.m10 *f B.m02 +f A.m11 *f B.m12 +f A.m12 *f B.m22 +f A.m13 *f B.m32
  m13 := A.m10 *f B.m03 +f A.m11 *f B.m13 +f A.m12 *f B.m23 +f A.m13 *f B.m33
  m20 := A.m20 *f B.m00 +f A.m21 *f B.m10 +f A.m22 *f B.m20 +f A.m23 *f B.m30
  m21 := A.m20 *f B.m01 +f A.m21 *f B.m11 +f A.m22 *f B.m21 +f A.m23 *f B.m31
  m22 := A.m20 *f B.m02 +f A.m21 *f B.m12 +f A.m22 *f B.m22 +f A.m23 *f B.m32
  m23 := A.m20 *f B.m03 +f A.m21 *f B.m13 +f A.m22 *f B.m23 +f A.m23 *f B.m33
  m30 := A.m30 *f B.m00 +f A.m31 *f B.m10 +f A.m32 *f B.m20 +f A.m33 *f B.m30
  m31 := A.m30 *f B.m01 +f A.m31 *f B.m11 +f A.m32 *f B.m21 +f A.m33 *f B.m31
  m32 := A.m30 *f B.m02 +f A.m31 *f B.m12 +f A.m32 *f B.m22 +f A.m33 *f B.m32
  m33 := A.m30 *f B.m03 +f A.m31 *f B.m13 +f A.m32 *f B.m23 +f A.m33 *f B.m33
def Mat4.IsSym (A : Mat4 K) : Prop :=
  A.m01 = A.m10 ∧ A.m02 = A.m20 ∧ A.m03 = A.m30 ∧
  A.m12 = A.m21 ∧ A.m13 = A.m31 ∧ A.m23 = A.m32
def Mat4.minor1 (A : Mat4 K) : K := A.m00
def Mat4.minor2 (A : Mat4 K) : K := A.m00 *f A.m11 -f A.m01 *f A.m10
def Mat4.minor3 (A : Mat4 K) : K :=
  (Mat3.mk A.m00 A.m01 A.m02 A.m10 A.m11 A.m12 A.m20 A.m21 A.m22).det
def Mat4.det (A : Mat4 K) : K :=
  A.m00 *f (Mat3.mk A.m11 A.m12 A.m13 A.m21 A.m22 A.m23 A.m31 A.m32 A.m33).det
  -f A.m01 *f (Mat3.mk A.m10 A.m12 A.m13 A.m20 A.m22 A.m23 A.m30 A.m32 A.m33).det
  +f A.m02 *f (Mat3.mk A.m10 A.m11 A.m13 A.m20 A.m21 A.m23 A.m30 A.m31 A.m33).det
  -f A.m03 *f (Mat3.mk A.m10 A.m11 A.m12 A.m20 A.m21 A.m22 A.m30 A.m31 A.m32).det
def Mat4.IsSPD (P : Mat4 K) : Prop :=
  P.IsSym ∧ fzero <f P.minor1 ∧ fzero <f P.minor2 ∧ fzero <f P.minor3 ∧ fzero <f P.det
end Matrices
section FieldExtra
variable {K : Type} [OrderedField K]
theorem sq_pos_of_ne_zero {a : K} (ha : a ≠ fzero) : fzero <f (a *f a) := by
  rcases sq_nonneg_f a with h | h
  · exact h
  · exfalso
    rcases lt_total_f fzero a with hlt | heq | hgt
    · have hpos := mul_pos_f hlt hlt
      rw [← h] at hpos
      exact lt_irrefl_f fzero hpos
    · exact ha heq.symm
    · have hpos : fzero <f (-f a) := by
        have h1 := add_lt_add_left_f (-f a) hgt
        rw [add_comm_f (-f a) a, add_neg_cancel_f, add_zero_f] at h1
        exact h1
      have hsq := mul_pos_f hpos hpos
      rw [neg_mul_f, mul_neg_f, neg_neg_f, ← h] at hsq
      exact lt_irrefl_f fzero hsq
theorem div_eq_div_of_mul_eq {a b c d : K} (hb : b ≠ fzero) (hd : d ≠ fzero)
    (h : a *f d = c *f b) : a /f b = c /f d := by
  have h1 : (a *f finv b) *f (b *f d) = (c *f finv d) *f (b *f d) := by
    calc (a *f finv b) *f (b *f d)
        = a *f ((finv b *f b) *f d) := by rw [mul_assoc_f, ← mul_assoc_f (finv b) b d]
      _ = a *f (fone *f d) := by rw [inv_mul_cancel_f hb]
      _ = a *f d := by rw [one_mul_f]
      _ = c *f b := h
      _ = c *f (fone *f b) := by rw [one_mul_f]
      _ = c *f ((finv d *f d) *f b) := by rw [inv_mul_cancel_f hd]
      _ = (c *f finv d) *f (b *f d) := by
        rw [mul_assoc_f (finv d) d b, mul_comm_f d b, ← mul_assoc_f c (finv d) (b *f d)]
  have hbd : b *f d ≠ fzero := by
    intro h0
    have hinv := congrArg (fun x => x *f finv d) h0
    rw [mul_assoc_f, mul_inv_cancel_f hd, mul_one_f, zero_mul_f] at hinv
    exact hb hinv
  have h2 := congrArg (fun x => x *f finv (b *f d)) h1
  rw [mul_assoc_f, mul_inv_cancel_f hbd, mul_one_f, mul_assoc_f, mul_inv_cancel_f hbd, mul_one_f] at h2
  exact h2
theorem mul_left_cancel_of_ne_zero {c a b : K} (hc : c ≠ fzero) (h : c *f a = c *f b) : a = b := by
  have h1 := congrArg (fun x => finv c *f x) h
  rw [← mul_assoc_f, ← mul_assoc_f, inv_mul_cancel_f hc, one_mul_f, one_mul_f] at h1
  exact h1
end FieldExtra
end VLBMConjecture