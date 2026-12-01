/-
  RiveraConjecture/RatQ.lean
  Self-contained exact rational field Q, prime divisibility, p-adic integrality
  (IsPInt), congruence mod p (ModP), and p-integrality of generalized binomial
  coefficients binomQ c n. Pure Lean 4.36.0 (zero Mathlib).
-/

namespace RiveraConjecture

/-! ### 1. Basic Number Theory: Primes, Factorials, and Bézout -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, fact n > 0
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem dvd_fact_of_le {d n : Nat} (hd : d > 0) (hle : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [fact]
    by_cases h : d = m + 1
    · subst h; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem nat_gcd_bezout (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, ?_⟩
      simp
    · have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      obtain ⟨x', y', hxy⟩ := ih (b % a) hlt a
      have hgcd : Nat.gcd (b % a) a = Nat.gcd a b := by
        rw [Nat.gcd_rec a b]
      have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by
        have h := Nat.div_add_mod b a
        omega
      refine ⟨y' - ((b / a : Nat) : Int) * x', x', ?_⟩
      rw [← hgcd, ← hxy]
      have h1 : (a : Int) * (y' - ((b / a : Nat) : Int) * x') + (b : Int) * x' =
                ((b : Int) - (a : Int) * ((b / a : Nat) : Int)) * x' + (a : Int) * y' := by
        rw [Int.mul_sub, Int.sub_mul]
        have h2 : (a : Int) * (((b / a : Nat) : Int) * x') = (a : Int) * ((b / a : Nat) : Int) * x' :=
          (Int.mul_assoc _ _ _).symm
        omega
      rw [h1, ← hmod]

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdvd with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := hp.coprime_of_not_dvd ha
    obtain ⟨x, y, hxy⟩ := nat_gcd_bezout p a
    rw [hcop] at hxy
    obtain ⟨k, hk⟩ := h
    have hEq : (b : Int) = (p : Int) * ((b : Int) * x + (k : Int) * y) := by
      have h1 : (p : Int) * x * (b : Int) + (a : Int) * y * (b : Int) = (b : Int) := by
        have h2 : ((p : Int) * x + (a : Int) * y) * (b : Int) = (1 : Int) * (b : Int) :=
          congrArg (· * (b : Int)) hxy
        rw [Int.add_mul, Int.one_mul] at h2
        exact h2
      have h3 : (a : Int) * y * (b : Int) = (p : Int) * ((k : Int) * y) := by
        have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
        calc (a : Int) * y * (b : Int)
            = ((a : Int) * (b : Int)) * y := by rw [Int.mul_right_comm]
          _ = ((p : Int) * (k : Int)) * y := by rw [hab]
          _ = (p : Int) * ((k : Int) * y) := by rw [Int.mul_assoc]
      have h4 : (p : Int) * x * (b : Int) = (p : Int) * ((b : Int) * x) := by
        rw [Int.mul_assoc, Int.mul_comm x (b : Int)]
      rw [h4, h3, ← Int.mul_add] at h1
      exact h1.symm
    have hzdvd : (p : Int) ∣ (b : Int) := ⟨(b : Int) * x + (k : Int) * y, hEq⟩
    exact Int.ofNat_dvd.mp hzdvd

theorem IsPrime.not_dvd_mul {p a b : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a)) (hb : ¬ (p ∣ b)) :
    ¬ (p ∣ a * b) := fun h =>
  match hp.dvd_mul h with
  | Or.inl h1 => ha h1
  | Or.inr h2 => hb h2

theorem IsPrime.not_dvd_pow {p a : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a)) :
    ∀ n : Nat, ¬ (p ∣ a ^ n)
  | 0 => by
    simp only [Nat.pow_zero]
    intro h
    have h1 := Nat.le_of_dvd (by decide) h
    have h2 := hp.1
    omega
  | n + 1 => by
    rw [Nat.pow_succ]
    exact hp.not_dvd_mul (IsPrime.not_dvd_pow hp ha n) ha

theorem IsPrime.coprime_pow_right {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    ∀ e : Nat, Nat.gcd a (p ^ e) = 1
  | 0 => by simp
  | e + 1 => by
    have h1 : Nat.gcd a (p ^ e) = 1 := hp.coprime_pow_right hnd e
    have h2 : Nat.gcd a p = 1 := by rw [Nat.gcd_comm]; exact hp.coprime_of_not_dvd hnd
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right h1 h2

theorem IsPrime.int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrime p)
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hab : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hab
  rcases hp.dvd_mul hab with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

theorem IsPrime.not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ (p ∣ 1) := by
  intro h
  have hle := Nat.le_of_dvd (by decide) h
  have := hp.1
  omega

/-! ### 2. Exact Rational Field Q -/

structure RatRaw where
  num : Int
  den : Nat
  den_pos : den > 0

def ratEquiv (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ratEquiv_refl (a : RatRaw) : ratEquiv a a := rfl

theorem ratEquiv_symm {a b : RatRaw} (h : ratEquiv a b) : ratEquiv b a := h.symm

theorem ratEquiv_trans {a b c : RatRaw} (hab : ratEquiv a b) (hbc : ratEquiv b c) :
    ratEquiv a c := by
  unfold ratEquiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  apply Int.eq_of_mul_eq_mul_right hb
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]

instance ratSetoid : Setoid RatRaw where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

def Q : Type := Quotient ratSetoid

namespace Q

def mk (a : Int) (b : Nat) (hb : b > 0) : Q :=
  Quotient.mk ratSetoid ⟨a, b, hb⟩

def ofInt (a : Int) : Q := mk a 1 (by decide)
def ofNat (n : Nat) : Q := ofInt (n : Int)

theorem mk_eq {a₁ a₂ : Int} {b₁ b₂ : Nat} {hb₁ : b₁ > 0} {hb₂ : b₂ > 0}
    (h : a₁ * (b₂ : Int) = a₂ * (b₁ : Int)) : mk a₁ b₁ hb₁ = mk a₂ b₂ hb₂ :=
  Quotient.sound h

theorem eq_of_mk_eq {a₁ a₂ : Int} {b₁ b₂ : Nat} {hb₁ : b₁ > 0} {hb₂ : b₂ > 0}
    (h : mk a₁ b₁ hb₁ = mk a₂ b₂ hb₂) : a₁ * (b₂ : Int) = a₂ * (b₁ : Int) :=
  Quotient.exact h

def addRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem addRaw_resp {a₁ a₂ b₁ b₂ : RatRaw}
    (ha : ratEquiv a₁ a₂) (hb : ratEquiv b₁ b₂) :
    ratEquiv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold ratEquiv addRaw at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
            a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b₁.den : Int), ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
                Int.mul_left_comm (a₁.den : Int), ← Int.mul_assoc]
  have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
            b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
            rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
                Int.mul_left_comm (a₁.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
                Int.mul_left_comm (b₁.den : Int), ← Int.mul_assoc,
                Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
  rw [h1, h2]

private theorem negRaw_resp {a₁ a₂ : RatRaw} (ha : ratEquiv a₁ a₂) :
    ratEquiv (negRaw a₁) (negRaw a₂) := by
  unfold ratEquiv negRaw at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem mulRaw_resp {a₁ a₂ b₁ b₂ : RatRaw}
    (ha : ratEquiv a₁ a₂) (hb : ratEquiv b₁ b₂) :
    ratEquiv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold ratEquiv mulRaw at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm b₁.num, ← Int.mul_assoc]
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a₁.den : Int), ← Int.mul_assoc]

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRaw_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negRaw a))
    (fun _ _ ha => Quotient.sound (negRaw_resp ha))

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRaw_resp ha hb))

def sub (x y : Q) : Q := add x (neg y)

instance : Zero Q := ⟨ofNat 0⟩
instance : One Q := ⟨ofNat 1⟩
instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : OfNat Q n := ⟨ofNat n⟩

def pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow Q Nat Q := ⟨pow⟩

theorem mk_add (a₁ a₂ : Int) (b₁ b₂ : Nat) (hb₁ : b₁ > 0) (hb₂ : b₂ > 0) :
    mk a₁ b₁ hb₁ + mk a₂ b₂ hb₂ =
      mk (a₁ * (b₂ : Int) + a₂ * (b₁ : Int)) (b₁ * b₂) (Nat.mul_pos hb₁ hb₂) := rfl

theorem mk_neg (a : Int) (b : Nat) (hb : b > 0) :
    -(mk a b hb) = mk (-a) b hb := rfl

theorem mk_sub (a₁ a₂ : Int) (b₁ b₂ : Nat) (hb₁ : b₁ > 0) (hb₂ : b₂ > 0) :
    mk a₁ b₁ hb₁ - mk a₂ b₂ hb₂ =
      mk (a₁ * (b₂ : Int) - a₂ * (b₁ : Int)) (b₁ * b₂) (Nat.mul_pos hb₁ hb₂) := by
  change mk (a₁ * (b₂ : Int) + (-a₂) * (b₁ : Int)) (b₁ * b₂) (Nat.mul_pos hb₁ hb₂) = _
  apply mk_eq
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]

theorem mk_mul (a₁ a₂ : Int) (b₁ b₂ : Nat) (hb₁ : b₁ > 0) (hb₂ : b₂ > 0) :
    mk a₁ b₁ hb₁ * mk a₂ b₂ hb₂ = mk (a₁ * a₂) (b₁ * b₂) (Nat.mul_pos hb₁ hb₂) := rfl

theorem add_comm (x y : Q) : x + y = y + x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change ratEquiv (addRaw a b) (addRaw b a)
      unfold ratEquiv addRaw
      simp only [Int.natCast_mul]
      rw [Int.add_comm, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (x y z : Q) : x + y + z = x + (y + z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        change ratEquiv (addRaw (addRaw a b) c) (addRaw a (addRaw b c))
        unfold ratEquiv addRaw
        simp only [Int.natCast_mul, Int.add_mul]
        have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
                  a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]
        have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
                  b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int), Int.mul_assoc (a.den : Int)]
        have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
                  c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          rw [← Int.mul_assoc c.num, Int.mul_right_comm c.num (a.den : Int) (b.den : Int), Int.mul_assoc (a.den : Int)]
        rw [h1, h2, h3, Int.add_assoc]

theorem zero_add (x : Q) : 0 + x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    change ratEquiv (addRaw ⟨0, 1, by decide⟩ a) a
    unfold ratEquiv addRaw
    simp

theorem add_zero (x : Q) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + (-x) = 0 := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    change ratEquiv (addRaw a (negRaw a)) ⟨0, 1, by decide⟩
    unfold ratEquiv addRaw negRaw
    simp [Int.neg_mul, Int.add_right_neg]

theorem sub_self (x : Q) : x - x = 0 := add_neg_cancel x

theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem neg_zero : -(0 : Q) = 0 := by
  apply mk_eq; simp

theorem neg_neg (x : Q) : -(-x) = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    change ratEquiv (negRaw (negRaw a)) a
    unfold ratEquiv negRaw
    simp

theorem neg_add (x y : Q) : -(x + y) = -x + -y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change ratEquiv (negRaw (addRaw a b)) (addRaw (negRaw a) (negRaw b))
      unfold ratEquiv addRaw negRaw
      simp [Int.neg_add, Int.neg_mul]

theorem mul_comm (x y : Q) : x * y = y * x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change ratEquiv (mulRaw a b) (mulRaw b a)
      unfold ratEquiv mulRaw
      simp only [Int.natCast_mul]
      rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (x y z : Q) : x * y * z = x * (y * z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        change ratEquiv (mulRaw (mulRaw a b) c) (mulRaw a (mulRaw b c))
        unfold ratEquiv mulRaw
        simp only [Int.natCast_mul]
        rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]

theorem one_mul (x : Q) : 1 * x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    change ratEquiv (mulRaw ⟨1, 1, by decide⟩ a) a
    unfold ratEquiv mulRaw
    simp

theorem mul_one (x : Q) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : 0 * x = 0 := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    change ratEquiv (mulRaw ⟨0, 1, by decide⟩ a) ⟨0, 1, by decide⟩
    unfold ratEquiv mulRaw
    simp

theorem mul_zero (x : Q) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        change ratEquiv (mulRaw a (addRaw b c)) (addRaw (mulRaw a b) (mulRaw a c))
        unfold ratEquiv addRaw mulRaw
        simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
        have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
                  a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          have hl : a.num * (b.num * (c.den : Int)) = (a.num * b.num) * (c.den : Int) := (Int.mul_assoc _ _ _).symm
          rw [hl]
          calc a.num * b.num * (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
              = a.num * b.num * ((c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))) := by
                  rw [Int.mul_assoc]
            _ = a.num * b.num * (((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
                  congr 1
                  calc (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                      = ((a.den : Int) * (c.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
                          rw [Int.mul_comm ((a.den : Int) * (b.den : Int)), Int.mul_left_comm]
                    _ = ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                          congr 1
                          rw [Int.mul_comm (c.den : Int), Int.mul_assoc]
            _ = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                  rw [← Int.mul_assoc]
        have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
                  a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          have hl : a.num * (c.num * (b.den : Int)) = (a.num * c.num) * (b.den : Int) := (Int.mul_assoc _ _ _).symm
          rw [hl]
          calc a.num * c.num * (b.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
              = a.num * c.num * ((b.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))) := by
                  rw [Int.mul_assoc]
            _ = a.num * c.num * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
                  congr 1
                  calc (b.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                      = ((a.den : Int) * (b.den : Int)) * ((b.den : Int) * ((a.den : Int) * (c.den : Int))) := by
                          rw [Int.mul_left_comm]
                    _ = ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                          congr 1
                          rw [Int.mul_left_comm]
            _ = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                  rw [← Int.mul_assoc]
        rw [h1, h2]

theorem add_mul (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change ratEquiv (mulRaw (negRaw a) b) (negRaw (mulRaw a b))
      unfold ratEquiv mulRaw negRaw
      simp [Int.neg_mul]

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply mk_eq; simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply mk_eq; simp

theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) := by
  apply mk_eq; simp

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, ← sub_eq_add_neg]

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  unfold ofNat
  rw [Int.natCast_add, ofInt_add]

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  unfold ofNat
  rw [Int.natCast_mul, ofInt_mul]

theorem ofNat_pow (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, ofNat_mul, ih]
    rfl

theorem pow_zero (x : Q) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : Q) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem pow_add (x : Q) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem mul_pow (x y : Q) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    calc x ^ k * y ^ k * (x * y)
        = x ^ k * (y ^ k * (x * y)) := by rw [mul_assoc]
      _ = x ^ k * (x * (y ^ k * y)) := by rw [mul_comm (y ^ k), mul_assoc, mul_comm y (y ^ k)]
      _ = x ^ k * x * (y ^ k * y) := by rw [← mul_assoc]

theorem ofNat_ne_zero {n : Nat} (hn : n > 0) : ofNat n ≠ 0 := by
  intro h
  have h1 := eq_of_mk_eq h
  simp at h1
  omega

theorem ofInt_ne_zero {a : Int} (ha : a ≠ 0) : ofInt a ≠ 0 := by
  intro h
  have h1 := eq_of_mk_eq h
  simp at h1
  exact ha h1

theorem mul_left_cancel_ofNat {n : Nat} (hn : n > 0) {x y : Q}
    (h : ofNat n * x = ofNat n * y) : x = y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      have h1 : ratEquiv (mulRaw ⟨(n : Int), 1, by decide⟩ a) (mulRaw ⟨(n : Int), 1, by decide⟩ b) :=
        Quotient.exact h
      unfold ratEquiv mulRaw at h1
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul] at h1
      apply Quotient.sound
      change ratEquiv a b
      unfold ratEquiv
      have hn0 : (n : Int) ≠ 0 := by omega
      apply Int.eq_of_mul_eq_mul_left hn0
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      exact h1

def divNat (x : Q) (n : Nat) (hn : n > 0) : Q :=
  x * mk 1 n hn

theorem mul_divNat_cancel (x : Q) (n : Nat) (hn : n > 0) :
    ofNat n * divNat x n hn = x := by
  unfold divNat
  have h1 : ofNat n * mk 1 n hn = 1 := by
    apply mk_eq; simp
  calc ofNat n * (x * mk 1 n hn)
      = x * (ofNat n * mk 1 n hn) := by rw [← mul_assoc, mul_comm (ofNat n) x, mul_assoc]
    _ = x * 1 := by rw [h1]
    _ = x := mul_one x

theorem divNat_mul_cancel (x : Q) (n : Nat) (hn : n > 0) :
    divNat (ofNat n * x) n hn = x := by
  apply mul_left_cancel_ofNat hn
  rw [mul_divNat_cancel]

theorem mk_eq_ofInt_divNat (a : Int) (b : Nat) (hb : b > 0) :
    mk a b hb = divNat (ofInt a) b hb := by
  unfold divNat ofInt
  apply mk_eq; simp

theorem mk_mul_ofNat_cancel (a : Int) (b : Nat) (hb : b > 0) :
    ofNat b * mk a b hb = ofInt a := by
  rw [mk_eq_ofInt_divNat, mul_divNat_cancel]

theorem eq_zero_of_mul_ofNat_eq_zero {n : Nat} (hn : n > 0) {x : Q}
    (h : ofNat n * x = 0) : x = 0 := by
  apply mul_left_cancel_ofNat hn
  rw [h, mul_zero]

/-! ### 3. p-adic Integrality (IsPInt) and Congruence mod p (ModP) -/

def IsPInt (p : Nat) (q : Q) : Prop :=
  ∃ (a : Int) (b : Nat) (hb : b > 0), ¬ (p ∣ b) ∧ q = mk a b hb

def ModP (p : Nat) (q₁ q₂ : Q) : Prop :=
  ∃ (a : Int) (b : Nat) (hb : b > 0), ¬ (p ∣ b) ∧ q₁ - q₂ = mk ((p : Int) * a) b hb

theorem IsPInt.ofInt {p : Nat} (hp : IsPrime p) (a : Int) : IsPInt p (ofInt a) :=
  ⟨a, 1, by decide, hp.not_dvd_one, rfl⟩

theorem IsPInt.ofNat {p : Nat} (hp : IsPrime p) (n : Nat) : IsPInt p (ofNat n) :=
  IsPInt.ofInt hp (n : Int)

theorem IsPInt.zero {p : Nat} (hp : IsPrime p) : IsPInt p 0 :=
  IsPInt.ofNat hp 0

theorem IsPInt.one {p : Nat} (hp : IsPrime p) : IsPInt p 1 :=
  IsPInt.ofNat hp 1

theorem IsPInt.neg {p : Nat} {x : Q} (hx : IsPInt p x) : IsPInt p (-x) := by
  rcases hx with ⟨a, b, hb, hnd, rfl⟩
  exact ⟨-a, b, hb, hnd, rfl⟩

theorem IsPInt.add {p : Nat} (hp : IsPrime p) {x y : Q}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x + y) := by
  rcases hx with ⟨a₁, b₁, hb₁, hnd₁, rfl⟩
  rcases hy with ⟨a₂, b₂, hb₂, hnd₂, rfl⟩
  exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, Nat.mul_pos hb₁ hb₂,
         hp.not_dvd_mul hnd₁ hnd₂, rfl⟩

theorem IsPInt.sub {p : Nat} (hp : IsPrime p) {x y : Q}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x - y) :=
  hx.add hp hy.neg

theorem IsPInt.mul {p : Nat} (hp : IsPrime p) {x y : Q}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x * y) := by
  rcases hx with ⟨a₁, b₁, hb₁, hnd₁, rfl⟩
  rcases hy with ⟨a₂, b₂, hb₂, hnd₂, rfl⟩
  exact ⟨a₁ * a₂, b₁ * b₂, Nat.mul_pos hb₁ hb₂,
         hp.not_dvd_mul hnd₁ hnd₂, rfl⟩

theorem IsPInt.pow {p : Nat} (hp : IsPrime p) {x : Q} (hx : IsPInt p x) :
    ∀ n : Nat, IsPInt p (x ^ n)
  | 0 => IsPInt.one hp
  | n + 1 => (IsPInt.pow hp hx n).mul hp hx

theorem IsPInt.divNat_of_not_dvd {p : Nat} (hp : IsPrime p) {x : Q} (hx : IsPInt p x)
    {n : Nat} (hn : n > 0) (hnd : ¬ (p ∣ n)) : IsPInt p (divNat x n hn) := by
  exact hx.mul hp ⟨1, n, hn, hnd, rfl⟩

theorem ModP.refl {p : Nat} (hp : IsPrime p) (x : Q) : ModP p x x :=
  ⟨0, 1, by decide, hp.not_dvd_one, by rw [sub_self]; apply mk_eq; simp⟩

theorem ModP.symm {p : Nat} {x y : Q} (h : ModP p x y) : ModP p y x := by
  rcases h with ⟨a, b, hb, hnd, heq⟩
  refine ⟨-a, b, hb, hnd, ?_⟩
  have hsub : y - x = -(x - y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [hsub, heq, mk_neg]
  apply mk_eq
  rw [Int.mul_neg]

theorem ModP.trans {p : Nat} (hp : IsPrime p) {x y z : Q}
    (h₁ : ModP p x y) (h₂ : ModP p y z) : ModP p x z := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hnd₁, heq₁⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hnd₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, Nat.mul_pos hb₁ hb₂, hp.not_dvd_mul hnd₁ hnd₂, ?_⟩
  have hsub : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y),
        add_comm (-y) y, add_neg_cancel, zero_add]
  rw [hsub, heq₁, heq₂, mk_add]
  apply mk_eq
  rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem ModP.zero_iff {p : Nat} (hp : IsPrime p) (x : Q) :
    ModP p x 0 ↔ IsPInt p (divNat x p (by have := hp.1; omega)) := by
  have hp0 : p > 0 := by have := hp.1; omega
  constructor
  · rintro ⟨a, b, hb, hnd, heq⟩
    rw [sub_eq_add_neg, neg_zero, add_zero] at heq
    refine ⟨a, b, hb, hnd, ?_⟩
    apply mul_left_cancel_ofNat hp0
    rw [mul_divNat_cancel, heq]
    apply mk_eq; simp
  · rintro ⟨a, b, hb, hnd, heq⟩
    refine ⟨a, b, hb, hnd, ?_⟩
    rw [sub_eq_add_neg, neg_zero, add_zero]
    have h1 := congrArg (ofNat p * ·) heq
    rw [mul_divNat_cancel] at h1
    rw [h1]
    apply mk_eq; simp

theorem ModP.add {p : Nat} (hp : IsPrime p) {x₁ x₂ y₁ y₂ : Q}
    (hx : ModP p x₁ x₂) (hy : ModP p y₁ y₂) : ModP p (x₁ + y₁) (x₂ + y₂) := by
  rcases hx with ⟨a₁, b₁, hb₁, hnd₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hb₂, hnd₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, Nat.mul_pos hb₁ hb₂, hp.not_dvd_mul hnd₁ hnd₂, ?_⟩
  have hsub : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    calc x₁ + y₁ + (-x₂ + -y₂)
        = x₁ + (y₁ + (-x₂ + -y₂)) := add_assoc _ _ _
      _ = x₁ + (-x₂ + (y₁ + -y₂)) := by rw [← add_assoc y₁, add_comm y₁ (-x₂), add_assoc]
      _ = x₁ + -x₂ + (y₁ + -y₂) := (add_assoc _ _ _).symm
  rw [hsub, heq₁, heq₂, mk_add]
  apply mk_eq
  rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]

theorem ModP.mul_left_of_isPInt {p : Nat} (hp : IsPrime p) {c x y : Q}
    (hc : IsPInt p c) (hxy : ModP p x y) : ModP p (c * x) (c * y) := by
  rcases hc with ⟨a₁, b₁, hb₁, hnd₁, rfl⟩
  rcases hxy with ⟨a₂, b₂, hb₂, hnd₂, heq⟩
  refine ⟨a₁ * a₂, b₁ * b₂, Nat.mul_pos hb₁ hb₂, hp.not_dvd_mul hnd₁ hnd₂, ?_⟩
  rw [← mul_sub, heq, mk_mul]
  apply mk_eq
  rw [Int.mul_left_comm]

theorem ModP.mul_right_of_isPInt {p : Nat} (hp : IsPrime p) {c x y : Q}
    (hc : IsPInt p c) (hxy : ModP p x y) : ModP p (x * c) (y * c) := by
  rw [mul_comm x c, mul_comm y c]
  exact hxy.mul_left_of_isPInt hp hc

theorem ModP.isPInt_of_modP {p : Nat} (hp : IsPrime p) {x y : Q}
    (hxy : ModP p x y) (hy : IsPInt p y) : IsPInt p x := by
  rcases hxy with ⟨a, b, hb, hnd, heq⟩
  have h1 : x = (x - y) + y := by
    rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg_cancel, add_zero]
  rw [h1, heq]
  exact IsPInt.add hp ⟨(p : Int) * a, b, hb, hnd, rfl⟩ hy

theorem ModP.mul_zero_of_isPInt {p : Nat} (hp : IsPrime p) {x y : Q}
    (hx : IsPInt p x) (hy : ModP p y 0) : ModP p (x * y) 0 := by
  have h := hy.mul_left_of_isPInt hp hx
  rw [mul_zero] at h
  exact h

theorem ModP.ne_zero_of_modP_int_not_dvd {p : Nat} (hp : IsPrime p) {x : Q} {c : Int}
    (hnd : ¬ ((p : Int) ∣ c)) (h : ModP p x (ofInt c)) : x ≠ 0 := by
  intro hx0
  subst hx0
  rcases h with ⟨a, b, hb, hndb, heq⟩
  rw [sub_eq_add_neg, zero_add] at heq
  have h1 := eq_of_mk_eq heq
  simp only [Int.natCast_one, Int.mul_one] at h1
  have hdvd : (p : Int) ∣ (-c) * (b : Int) := ⟨a, h1⟩
  rcases hp.int_dvd_mul hdvd with hpc | hpb
  · apply hnd
    rcases hpc with ⟨k, hk⟩
    exact ⟨-k, by rw [Int.mul_neg, ← hk, Int.neg_neg]⟩
  · exact hndb (Int.ofNat_dvd.mp hpb)

theorem ModP.ne_zero_of_modP_pm_one {p : Nat} (hp : IsPrime p) {x : Q}
    (h : ModP p x 1 ∨ ModP p x (-1)) : x ≠ 0 := by
  rcases h with h1 | h2
  · apply ModP.ne_zero_of_modP_int_not_dvd hp _ h1
    intro hd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hd)
  · apply ModP.ne_zero_of_modP_int_not_dvd hp (c := -1) _ h2
    intro hd
    have h1 : (p : Int) ∣ (1 : Int) := by
      rcases hd with ⟨k, hk⟩
      exact ⟨-k, by rw [Int.mul_neg, ← hk]; decide⟩
    exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)

/-! ### 4. Generalized Binomial Coefficients and Their p-Integrality -/

def binomQ (c : Q) : Nat → Q
  | 0 => 1
  | n + 1 => divNat (binomQ c n * (c - ofNat n)) (n + 1) (Nat.succ_pos n)

/-- Integer falling factorial: ∏_{i=0}^{n-1} (u - i). -/
def ffInt (u : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ffInt u n * (u - (n : Int))

theorem ffInt_zero_succ (n : Nat) : ffInt 0 (n + 1) = 0 := by
  induction n with
  | zero => simp [ffInt]
  | succ m ih =>
    simp only [ffInt] at ih ⊢
    rw [ih, Int.zero_mul]

/-- Pascal-type finite difference: ffInt (u+1) (n+1) - ffInt u (n+1) = (n+1) * ffInt u n. -/
theorem ffInt_diff (u : Int) : ∀ n : Nat,
    ffInt (u + 1) (n + 1) - ffInt u (n + 1) = ((n + 1 : Nat) : Int) * ffInt u n
  | 0 => by simp [ffInt]; omega
  | n + 1 => by
    have ih := ffInt_diff u n
    have hstep1 : ffInt (u + 1) (n + 2) = ffInt (u + 1) (n + 1) * (u + 1 - ((n + 1 : Nat) : Int)) := rfl
    have hstep2 : ffInt u (n + 2) = ffInt u (n + 1) * (u - ((n + 1 : Nat) : Int)) := rfl
    rw [hstep1, hstep2]
    have h1 : u + 1 - ((n + 1 : Nat) : Int) = u - (n : Int) := by omega
    rw [h1]
    have h2 : ffInt (u + 1) (n + 1) = ffInt u (n + 1) + ((n + 1 : Nat) : Int) * ffInt u n := by
      omega
    rw [h2, Int.add_mul]
    have h3 : ffInt u (n + 1) * (u - (n : Int)) - ffInt u (n + 1) * (u - ((n + 1 : Nat) : Int)) =
              ffInt u (n + 1) := by
      rw [← Int.mul_sub]
      have h4 : (u - (n : Int)) - (u - ((n + 1 : Nat) : Int)) = 1 := by omega
      rw [h4, Int.mul_one]
    have h5 : ((n + 1 : Nat) : Int) * ffInt u n * (u - (n : Int)) =
              ((n + 1 : Nat) : Int) * ffInt u (n + 1) := by
      have : ffInt u (n + 1) = ffInt u n * (u - (n : Int)) := rfl
      rw [this, Int.mul_assoc]
    have h6 : ((n + 1 + 1 : Nat) : Int) * ffInt u (n + 1) =
              ffInt u (n + 1) + ((n + 1 : Nat) : Int) * ffInt u (n + 1) := by
      have : ((n + 1 + 1 : Nat) : Int) = 1 + ((n + 1 : Nat) : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega

theorem fact_dvd_ffInt : ∀ (n : Nat) (u : Int), (fact n : Int) ∣ ffInt u n
  | 0, _ => by simp [fact, ffInt]
  | n + 1, u => by
    have ih := fact_dvd_ffInt n
    have hstep : ∀ v : Int, ((fact (n + 1) : Int) ∣ ffInt v (n + 1)) ↔
                            ((fact (n + 1) : Int) ∣ ffInt (v + 1) (n + 1)) := by
      intro v
      have hd : (fact (n + 1) : Int) ∣ ffInt (v + 1) (n + 1) - ffInt v (n + 1) := by
        rw [ffInt_diff]
        simp only [fact, Int.natCast_mul]
        exact Int.mul_dvd_mul_left ((n + 1 : Nat) : Int) (ih v)
      constructor
      · intro hv
        have hsum : ffInt (v + 1) (n + 1) = (ffInt (v + 1) (n + 1) - ffInt v (n + 1)) + ffInt v (n + 1) := by
          omega
        rw [hsum]
        exact Int.dvd_add hd hv
      · intro hv1
        have hsub : ffInt v (n + 1) = ffInt (v + 1) (n + 1) - (ffInt (v + 1) (n + 1) - ffInt v (n + 1)) := by
          omega
        rw [hsub]
        exact Int.dvd_sub hv1 hd
    have h0 : (fact (n + 1) : Int) ∣ ffInt 0 (n + 1) := by
      rw [ffInt_zero_succ]; exact Int.dvd_zero _
    cases u with
    | ofNat k =>
      induction k with
      | zero => exact h0
      | succ m ihm =>
        have hcast : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
        rw [hcast]
        exact (hstep (Int.ofNat m)).mp ihm
    | negSucc k =>
      induction k with
      | zero =>
        have h1 : Int.negSucc 0 + 1 = 0 := by omega
        exact (hstep (Int.negSucc 0)).mpr (by rw [h1]; exact h0)
      | succ m ihm =>
        have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
        exact (hstep (Int.negSucc (m + 1))).mpr (by rw [h1]; exact ihm)

/-- Weighted falling factorial: ∏_{i=0}^{n-1} (a - i * b). -/
def ffWeighted (a : Int) (b : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => ffWeighted a b n * (a - (n : Int) * (b : Int))

theorem binomQ_mk (a : Int) (b : Nat) (hb : b > 0) :
    ∀ n : Nat, binomQ (mk a b hb) n =
      mk (ffWeighted a b n) (b ^ n * fact n) (Nat.mul_pos (Nat.pow_pos hb) (fact_pos n))
  | 0 => by
    simp only [binomQ, ffWeighted, Nat.pow_zero, fact, Nat.mul_one]
    apply mk_eq; simp
  | n + 1 => by
    simp only [binomQ, ffWeighted]
    rw [binomQ_mk a b hb n]
    unfold divNat ofNat ofInt
    rw [mk_sub, mk_mul, mk_mul]
    apply mk_eq
    simp only [Nat.pow_succ, fact, Int.natCast_mul, Int.natCast_one, Int.mul_one]
    congr 1
    calc (b : Int) ^ n * (b : Int) * (((n : Int) + 1) * (fact n : Int))
        = (b : Int) ^ n * ((b : Int) * ((fact n : Int) * ((n : Int) + 1))) := by
            rw [Int.mul_assoc ((b : Int) ^ n), Int.mul_comm ((n : Int) + 1) (fact n : Int)]
      _ = (b : Int) ^ n * ((fact n : Int) * ((b : Int) * ((n : Int) + 1))) := by
            rw [Int.mul_left_comm (b : Int) (fact n : Int)]
      _ = (b : Int) ^ n * (fact n : Int) * (b : Int) * ((n : Int) + 1) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc]

/-- Factor out all powers of p from a positive natural number. -/
def stripP (p : Nat) (hp : p ≥ 2) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if h : p ∣ (n + 1) then
      have hlt : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      let res := stripP p hp ((n + 1) / p)
      (res.1 + 1, res.2)
    else
      (0, n + 1)
termination_by n => n

theorem stripP_spec (p : Nat) (hp : p ≥ 2) :
    ∀ n : Nat, n > 0 →
      let res := stripP p hp n
      n = p ^ res.1 * res.2 ∧ res.2 > 0 ∧ ¬ (p ∣ res.2) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ m =>
      unfold stripP
      split
      · next hdvd =>
        have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        have hpos : (m + 1) / p > 0 := by
          rcases hdvd with ⟨k, hk⟩
          have hkpos : k > 0 := by
            cases k with
            | zero => simp at hk
            | succ _ => exact Nat.succ_pos _
          have hp0 : p > 0 := by omega
          rw [hk, Nat.mul_div_cancel_left k hp0]
          exact hkpos
        have hrec := ih ((m + 1) / p) hlt hpos
        rcases hrec with ⟨heq, hu_pos, hu_nd⟩
        refine ⟨?_, hu_pos, hu_nd⟩
        have hdiv : p * ((m + 1) / p) = m + 1 := Nat.mul_div_cancel' hdvd
        dsimp only
        rw [Nat.pow_succ]
        calc m + 1
            = p * ((m + 1) / p) := hdiv.symm
          _ = p * (p ^ (stripP p hp ((m + 1) / p)).1 * (stripP p hp ((m + 1) / p)).2) := by rw [← heq]
          _ = p ^ (stripP p hp ((m + 1) / p)).1 * p * (stripP p hp ((m + 1) / p)).2 := by
                rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ _)]
      · next hnd =>
        exact ⟨by simp, Nat.succ_pos m, hnd⟩

theorem ffWeighted_mod_pow {m : Int} {a u : Int} {b : Nat}
    (hcong : m ∣ (a - (b : Int) * u)) :
    ∀ n : Nat, m ∣ (ffWeighted a b n - ((b : Int) ^ n) * ffInt u n)
  | 0 => by simp [ffWeighted, ffInt]
  | n + 1 => by
    have ih := ffWeighted_mod_pow hcong n
    simp only [ffWeighted, ffInt, Int.pow_succ]
    have hfac : m ∣ ((a - (n : Int) * (b : Int)) - (b : Int) * (u - (n : Int))) := by
      have h : (a - (n : Int) * (b : Int)) - (b : Int) * (u - (n : Int)) = a - (b : Int) * u := by
        rw [Int.mul_sub, Int.mul_comm (b : Int) (n : Int)]
        omega
      rw [h]
      exact hcong
    have h1 : (b : Int) ^ n * (b : Int) * (ffInt u n * (u - (n : Int))) =
              (b : Int) ^ n * ffInt u n * ((b : Int) * (u - (n : Int))) := by
      calc (b : Int) ^ n * (b : Int) * (ffInt u n * (u - (n : Int)))
          = (b : Int) ^ n * ((b : Int) * (ffInt u n * (u - (n : Int)))) := Int.mul_assoc _ _ _
        _ = (b : Int) ^ n * (ffInt u n * ((b : Int) * (u - (n : Int)))) := by
              rw [Int.mul_left_comm (b : Int) (ffInt u n)]
        _ = (b : Int) ^ n * ffInt u n * ((b : Int) * (u - (n : Int))) := (Int.mul_assoc _ _ _).symm
    have hdiff : ffWeighted a b n * (a - (n : Int) * (b : Int)) -
                 (b : Int) ^ n * (b : Int) * (ffInt u n * (u - (n : Int))) =
                 (ffWeighted a b n - (b : Int) ^ n * ffInt u n) * (a - (n : Int) * (b : Int)) +
                 ((b : Int) ^ n * ffInt u n) * ((a - (n : Int) * (b : Int)) - (b : Int) * (u - (n : Int))) := by
      rw [h1, Int.sub_mul, Int.mul_sub]
      have h2 := Int.mul_sub ((b : Int) ^ n * ffInt u n) (a - (n : Int) * (b : Int)) ((b : Int) * (u - (n : Int)))
      omega
    rw [hdiff]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) (Int.dvd_mul_of_dvd_right hfac)

/-- Key lemma: generalized binomial coefficients binomQ c n are p-integral whenever c is p-integral. -/
theorem binomQ_isPInt {p : Nat} (hp : IsPrime p) {c : Q} (hc : IsPInt p c) (n : Nat) :
    IsPInt p (binomQ c n) := by
  rcases hc with ⟨a, b, hb, hndb, rfl⟩
  rw [binomQ_mk a b hb n]
  have hspec := stripP_spec p hp.1 (fact n) (fact_pos n)
  let res := stripP p hp.1 (fact n)
  have hfact_eq : fact n = p ^ res.1 * res.2 := hspec.1
  have hu_pos : res.2 > 0 := hspec.2.1
  have hndu : ¬ (p ∣ res.2) := hspec.2.2
  have hcop : Nat.gcd b (p ^ res.1) = 1 := hp.coprime_pow_right hndb res.1
  obtain ⟨x, y, hxy⟩ := nat_gcd_bezout b (p ^ res.1)
  rw [hcop] at hxy
  have hcong : ((p ^ res.1 : Nat) : Int) ∣ (a - (b : Int) * (x * a)) := by
    refine ⟨y * a, ?_⟩
    have h1 : ((b : Int) * x + ((p ^ res.1 : Nat) : Int) * y) * a = 1 * a :=
      congrArg (· * a) hxy
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_assoc] at h1
    omega
  have hmod := ffWeighted_mod_pow hcong n
  have hpe_dvd_ff : ((p ^ res.1 : Nat) : Int) ∣ ffInt (x * a) n := by
    have h1 : ((p ^ res.1 : Nat) : Int) ∣ (fact n : Int) := ⟨(res.2 : Int), by exact_mod_cast hfact_eq⟩
    exact Int.dvd_trans h1 (fact_dvd_ffInt n (x * a))
  have hpe_dvd_w : ((p ^ res.1 : Nat) : Int) ∣ ffWeighted a b n := by
    have h2 : ((p ^ res.1 : Nat) : Int) ∣ (b : Int) ^ n * ffInt (x * a) n :=
      Int.dvd_mul_of_dvd_right hpe_dvd_ff
    have hsum : ffWeighted a b n =
        (ffWeighted a b n - (b : Int) ^ n * ffInt (x * a) n) + (b : Int) ^ n * ffInt (x * a) n := by
      omega
    rw [hsum]
    exact Int.dvd_add hmod h2
  rcases hpe_dvd_w with ⟨A, hA⟩
  refine ⟨A, b ^ n * res.2, Nat.mul_pos (Nat.pow_pos hb) hu_pos,
          hp.not_dvd_mul (hp.not_dvd_pow hndb n) hndu, ?_⟩
  apply mk_eq
  rw [hA, hfact_eq]
  simp only [Int.natCast_mul, Int.natCast_pow]
  calc (p : Int) ^ res.1 * A * ((b : Int) ^ n * (res.2 : Int))
      = A * ((b : Int) ^ n * ((p : Int) ^ res.1 * (res.2 : Int))) := by
          rw [Int.mul_comm ((p : Int) ^ res.1) A, Int.mul_assoc A,
              Int.mul_left_comm ((p : Int) ^ res.1) ((b : Int) ^ n)]

end Q
end RiveraConjecture
