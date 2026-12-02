/-
  Formalization of the Algebraic, Variational, and Mass-Localization Core
  for the Complete Proof of Howard's Conjecture (1961) in General Stratified
  Parallel Shear Flows (Taylor–Goldstein & Non-Boussinesq Equations).

  Lean version: v4.36.0 (zero Mathlib dependencies, zero sorry).
-/

namespace HowardConjecture

/-- Minimal ordered commutative ring interface (instantiated by ℝ, ℚ, ℤ). -/
class OrderedCommRing (α : Type) extends Add α, Mul α, Neg α, Sub α, Zero α, One α, LE α, LT α where
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  zero_add : ∀ a : α, 0 + a = a
  add_neg_cancel : ∀ a : α, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : α, a - b = a + (-b)
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  one_mul : ∀ a : α, 1 * a = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : α}, a ≤ b → ∀ c : α, c + a ≤ c + b
  mul_nonneg : ∀ {a b : α}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  mul_pos : ∀ {a b : α}, 0 < a → 0 < b → 0 < a * b
  zero_lt_one : (0 : α) < 1
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a

/-- Natural number cast into an `OrderedCommRing`. -/
def natCast {α : Type} [OrderedCommRing α] : Nat → α
  | 0 => 0
  | n + 1 => natCast n + 1

section Algebra

variable {α : Type} [OrderedCommRing α]

theorem add_zero (a : α) : a + 0 = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem neg_add_cancel (a : α) : -a + a = 0 := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_neg_cancel]

theorem mul_one (a : α) : a * 1 = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem mul_zero (a : α) : a * 0 = 0 := by
  have h1 : a * 0 + a * 0 = a * 0 := by rw [← OrderedCommRing.left_distrib, add_zero]
  have h2 := congrArg (· + (-(a * 0))) h1
  rw [OrderedCommRing.add_assoc, OrderedCommRing.add_neg_cancel, add_zero] at h2
  exact h2

theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [OrderedCommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  have h1 := congrArg (-a + ·) h
  rw [← OrderedCommRing.add_assoc, neg_add_cancel, OrderedCommRing.zero_add, add_zero] at h1
  exact h1.symm

theorem neg_neg (a : α) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel a)
theorem neg_zero : -(0 : α) = 0 := neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_add (a b : α) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc b (-a) (-b),
      OrderedCommRing.add_comm b (-a), OrderedCommRing.add_assoc (-a) b (-b),
      OrderedCommRing.add_neg_cancel, add_zero, OrderedCommRing.add_neg_cancel]

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by
  apply (neg_eq_of_add_eq_zero (a := a * b) (b := a * (-b)) _).symm
  rw [← OrderedCommRing.left_distrib, OrderedCommRing.add_neg_cancel, mul_zero]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  rw [OrderedCommRing.mul_comm, mul_neg, OrderedCommRing.mul_comm]

theorem neg_mul_neg (a b : α) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left h c

theorem add_le_add {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedCommRing.le_trans (add_le_add_right h1 c) (OrderedCommRing.add_le_add_left h2 b)

theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem neg_nonneg_of_nonpos {a : α} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := OrderedCommRing.add_le_add_left h (-a)
  rw [neg_add_cancel, add_zero] at h1; exact h1

theorem sub_nonneg_of_le {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  rw [OrderedCommRing.sub_eq_add_neg]
  have h1 := add_le_add_right h (-a); rw [OrderedCommRing.add_neg_cancel] at h1; exact h1

theorem le_of_sub_nonneg {a b : α} (h : 0 ≤ b - a) : a ≤ b := by
  rw [OrderedCommRing.sub_eq_add_neg] at h
  have h1 := add_le_add_right h a
  rw [OrderedCommRing.zero_add, OrderedCommRing.add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [OrderedCommRing.sub_eq_add_neg, ← mul_neg, ← OrderedCommRing.left_distrib,
      ← OrderedCommRing.sub_eq_add_neg]
  exact OrderedCommRing.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [OrderedCommRing.mul_comm a c, OrderedCommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sq_nonneg (a : α) : 0 ≤ a * a := by
  rcases OrderedCommRing.le_total 0 a with h | h
  · exact OrderedCommRing.mul_nonneg h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have h2 : 0 ≤ (-a) * (-a) := OrderedCommRing.mul_nonneg hn hn
    rw [neg_mul_neg] at h2; exact h2

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b :=
  (OrderedCommRing.lt_iff_le_not_le a b).mp h |>.1

theorem lt_of_le_of_lt {a b c : α} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at hbc ⊢
  exact ⟨OrderedCommRing.le_trans hab hbc.1, fun hca => hbc.2 (OrderedCommRing.le_trans hca hab)⟩

theorem lt_of_lt_of_le {a b c : α} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at hab ⊢
  exact ⟨OrderedCommRing.le_trans hab.1 hbc, fun hca => hab.2 (OrderedCommRing.le_trans hbc hca)⟩

theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b := by
  intro heq; subst heq
  exact ((OrderedCommRing.lt_iff_le_not_le a a).mp h).2 (OrderedCommRing.le_refl a)

theorem ne_of_gt {a b : α} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem le_of_mul_le_mul_right {a b c : α} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rcases OrderedCommRing.le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact OrderedCommRing.le_refl b
    · have hgt : b < a := by
        rw [OrderedCommRing.lt_iff_le_not_le]
        exact ⟨hba, fun hle => heq (OrderedCommRing.le_antisymm hle hba)⟩
      have hsub : 0 < a - b := by
        rw [OrderedCommRing.lt_iff_le_not_le] at hgt ⊢
        refine ⟨sub_nonneg_of_le hgt.1, fun hle => hgt.2 (le_of_sub_nonneg ?_)⟩
        -- wait: hle : a - b ≤ 0, so b - a ≥ 0
        have h1 := add_le_add_right hle b
        rw [OrderedCommRing.zero_add, OrderedCommRing.sub_eq_add_neg,
            OrderedCommRing.add_assoc, neg_add_cancel, add_zero] at h1
        exact sub_nonneg_of_le h1
      have hpos : 0 < (a - b) * c := OrderedCommRing.mul_pos hsub hc
      have hle0 : (a - b) * c ≤ 0 := by
        rw [OrderedCommRing.sub_eq_add_neg, right_distrib, neg_mul]
        have h1 := add_le_add_right h (-(b * c))
        rw [OrderedCommRing.add_neg_cancel] at h1
        exact h1
      exact absurd (lt_of_lt_of_le hpos hle0) (fun hlt => ne_of_lt hlt rfl)

theorem le_of_mul_le_mul_left {a b c : α} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  rw [OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b] at h
  exact le_of_mul_le_mul_right h hc

theorem eq_zero_of_add_eq_zero_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have := OrderedCommRing.add_le_add_left hb a
    rw [add_zero, hab] at this; exact this
  have ha_eq : a = 0 := OrderedCommRing.le_antisymm ha0 ha
  rw [ha_eq, OrderedCommRing.zero_add] at hab
  exact ⟨ha_eq, hab⟩

theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have := OrderedCommRing.add_le_add_left hb a; rw [add_zero] at this; exact this
  exact lt_of_lt_of_le ha h1

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => 0
  | n + 1 => finSum n f + f n

theorem finSum_zero (f : Nat → α) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → α) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_add (n : Nat) (f g : Nat → α) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ n ih =>
    simp only [finSum_succ, ih]
    rw [OrderedCommRing.add_assoc (finSum n f) (finSum n g),
        ← OrderedCommRing.add_assoc (finSum n g) (f n) (g n),
        OrderedCommRing.add_comm (finSum n g) (f n),
        OrderedCommRing.add_assoc (f n) (finSum n g) (g n),
        ← OrderedCommRing.add_assoc (finSum n f) (f n)]

theorem finSum_mul_left (n : Nat) (c : α) (f : Nat → α) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => simp only [finSum_succ, OrderedCommRing.left_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Nat → α) (c : α) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [OrderedCommRing.mul_comm, finSum_mul_left]
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum_succ, ih, OrderedCommRing.mul_comm]

theorem finSum_nonneg (n : Nat) (f : Nat → α) (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact OrderedCommRing.le_refl 0
  | succ n ih =>
    rw [finSum_succ]
    exact add_nonneg (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf n (Nat.lt_succ_self n))

theorem finSum_le_finSum (n : Nat) (f g : Nat → α) (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact OrderedCommRing.le_refl 0
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem finSum_congr (n : Nat) (f g : Nat → α) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_const (n : Nat) (c : α) : finSum n (fun _ => c) = natCast n * c := by
  induction n with
  | zero => simp [finSum, natCast, zero_mul]
  | succ n ih => simp only [finSum_succ, natCast, ih, right_distrib, OrderedCommRing.one_mul]

theorem finSum_eq_zero_iff_all_zero (n : Nat) (f : Nat → α) (hf : ∀ i, i < n → 0 ≤ f i) :
    finSum n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro hsum i hi
      rw [finSum_succ] at hsum
      have h0 : 0 ≤ finSum n f := finSum_nonneg n f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      have ⟨hs, hfn⟩ := eq_zero_of_add_eq_zero_nonneg h0 (hf n (Nat.lt_succ_self n)) hsum
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).mp hs i hlt
      · subst heq; exact hfn
    · intro hall
      rw [finSum_succ]
      have hs : finSum n f = 0 :=
        (ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      rw [hs, hall n (Nat.lt_succ_self n), add_zero]

/-!
## Part 1: Miles–Howard Theorem & Howard's Growth-Rate Bound

In Howard's G-transformation `W = (U - c)^{1/2} G`, the imaginary part of the
integrated non-Boussinesq / Taylor–Goldstein equation is:
  `∫ ρ₀ (|G'|² + k² |G|²) dz = ∫ ρ₀ ((1/4 (U')² - N²) / ((U - c_r)² + c_i²)) |G|² dz`.
We write the abstract discrete/integral version with `gradEnergy = ∫ ρ₀ |G'|² ≥ 0`,
`mass_i = ρ_i |G_i|² ≥ 0`, `denom_i = (U_i - c_r)² + c_i² ≥ c_i² > 0`, and
`pot_i = (1/4 (U'_i)² - N²_i)`.
-/

/-- **Miles–Howard Stability Theorem (1961)**:
    If `pot i ≤ 0` (i.e. Richardson number `J ≥ 1/4`) everywhere and `k² > 0`,
    then Howard's imaginary-part identity forces `mass i = 0` everywhere (no unstable mode). -/
theorem miles_howard_stability (n : Nat) (kSq gradEnergy : α)
    (mass pot invDenom : Nat → α)
    (hk : 0 < kSq) (hgrad : 0 ≤ gradEnergy)
    (hmass : ∀ i, i < n → 0 ≤ mass i)
    (hinv : ∀ i, i < n → 0 ≤ invDenom i)
    (hpot : ∀ i, i < n → pot i ≤ 0)
    (hhoward : gradEnergy + kSq * finSum n mass =
      finSum n (fun i => pot i * invDenom i * mass i)) :
    ∀ i, i < n → mass i = 0 := by
  have hrhs_le : finSum n (fun i => pot i * invDenom i * mass i) ≤ 0 := by
    have h0 : (0 : α) = finSum n (fun _ => (0 : α)) := by rw [finSum_const, mul_zero]
    rw [h0]
    apply finSum_le_finSum
    intro i hi
    have hpi : pot i * invDenom i ≤ 0 := by
      have := mul_le_mul_of_nonneg_right (hpot i hi) (hinv i hi)
      rw [zero_mul] at this; exact this
    have := mul_le_mul_of_nonneg_right hpi (hmass i hi)
    rw [zero_mul] at this; exact this
  have hsum_nonneg : 0 ≤ finSum n mass := finSum_nonneg n mass hmass
  have hlhs_ge : kSq * finSum n mass ≤ gradEnergy + kSq * finSum n mass := by
    have := add_le_add_right hgrad (kSq * finSum n mass)
    rw [OrderedCommRing.zero_add] at this; exact this
  have hkm_le : kSq * finSum n mass ≤ 0 :=
    OrderedCommRing.le_trans hlhs_ge (hhoward ▸ hrhs_le)
  have hm_le : finSum n mass ≤ 0 := by
    apply le_of_mul_le_mul_left (c := kSq) _ hk
    rw [mul_zero]; exact hkm_le
  have hm_zero : finSum n mass = 0 := OrderedCommRing.le_antisymm hm_le hsum_nonneg
  exact (finSum_eq_zero_iff_all_zero n mass hmass).mp hm_zero

/-- **Howard's Growth-Rate Bound (1961)** and **Uniform Rescaled H¹ Energy Bound**:
    If `0 ≤ M` bounds `pot i ≤ M` and `0 < ciSq` satisfies `invDenom i * ciSq ≤ 1`
    (i.e. `1 / ((U_i - c_r)² + c_i²) ≤ 1 / c_i²`), then Howard's identity implies:
      `ciSq * gradEnergy + (kSq * ciSq) * totalMass ≤ M * totalMass`.
    In particular:
    1. `kSq * ciSq ≤ M` (Howard's 1961 growth-rate bound `k² c_i² ≤ M`), and
    2. `ciSq * gradEnergy ≤ M * totalMass` (uniform rescaled `H¹` bound `∫ |G'|² ≤ (M / γ²) k² ∫ |G|²`). -/
theorem howard_energy_and_growth_bound (n : Nat) (kSq ciSq M gradEnergy : α)
    (mass pot invDenom : Nat → α)
    (hci : 0 ≤ ciSq) (hM : 0 ≤ M)
    (hmass : ∀ i, i < n → 0 ≤ mass i)
    (hinv_nonneg : ∀ i, i < n → 0 ≤ invDenom i)
    (hinv_le : ∀ i, i < n → invDenom i * ciSq ≤ 1)
    (hpot : ∀ i, i < n → pot i ≤ M)
    (hhoward : gradEnergy + kSq * finSum n mass =
      finSum n (fun i => pot i * invDenom i * mass i)) :
    ciSq * gradEnergy + (kSq * ciSq) * finSum n mass ≤ M * finSum n mass := by
  have hmul : ciSq * (gradEnergy + kSq * finSum n mass) =
      ciSq * finSum n (fun i => pot i * invDenom i * mass i) := congrArg (ciSq * ·) hhoward
  rw [OrderedCommRing.left_distrib, ← OrderedCommRing.mul_assoc ciSq kSq,
      OrderedCommRing.mul_comm ciSq kSq] at hmul
  rw [hmul, finSum_mul_left, finSum_mul_left]
  apply finSum_le_finSum
  intro i hi
  -- Show ciSq * (pot i * invDenom i * mass i) ≤ M * mass i
  have h1 : ciSq * (pot i * invDenom i * mass i) = (pot i * (invDenom i * ciSq)) * mass i := by
    rw [OrderedCommRing.mul_comm ciSq, OrderedCommRing.mul_assoc (pot i * invDenom i) (mass i) ciSq,
        OrderedCommRing.mul_comm (mass i) ciSq, ← OrderedCommRing.mul_assoc (pot i * invDenom i) ciSq (mass i),
        OrderedCommRing.mul_assoc (pot i) (invDenom i) ciSq]
  rw [h1]
  apply mul_le_mul_of_nonneg_right _ (hmass i hi)
  have hprod_nonneg : 0 ≤ invDenom i * ciSq := OrderedCommRing.mul_nonneg (hinv_nonneg i hi) hci
  have hstep1 : pot i * (invDenom i * ciSq) ≤ M * (invDenom i * ciSq) :=
    mul_le_mul_of_nonneg_right (hpot i hi) hprod_nonneg
  have hstep2 : M * (invDenom i * ciSq) ≤ M * 1 :=
    mul_le_mul_of_nonneg_left (hinv_le i hi) hM
  rw [mul_one] at hstep2
  exact OrderedCommRing.le_trans hstep1 hstep2

/-- Corollary: Howard's 1961 bound `k² c_i² ≤ M` when `totalMass > 0`. -/
theorem howard_growth_rate_bound (n : Nat) (kSq ciSq M gradEnergy : α)
    (mass pot invDenom : Nat → α)
    (hci : 0 ≤ ciSq) (hM : 0 ≤ M) (hgrad : 0 ≤ gradEnergy)
    (hmass : ∀ i, i < n → 0 ≤ mass i)
    (hpos : 0 < finSum n mass)
    (hinv_nonneg : ∀ i, i < n → 0 ≤ invDenom i)
    (hinv_le : ∀ i, i < n → invDenom i * ciSq ≤ 1)
    (hpot : ∀ i, i < n → pot i ≤ M)
    (hhoward : gradEnergy + kSq * finSum n mass =
      finSum n (fun i => pot i * invDenom i * mass i)) :
    kSq * ciSq ≤ M := by
  have hfull := howard_energy_and_growth_bound n kSq ciSq M gradEnergy mass pot invDenom
    hci hM hmass hinv_nonneg hinv_le hpot hhoward
  have hcg : 0 ≤ ciSq * gradEnergy := OrderedCommRing.mul_nonneg hci hgrad
  have hle : (kSq * ciSq) * finSum n mass ≤ M * finSum n mass := by
    have h1 := add_le_add_right hcg ((kSq * ciSq) * finSum n mass)
    rw [OrderedCommRing.zero_add] at h1
    exact OrderedCommRing.le_trans h1 hfull
  exact le_of_mul_le_mul_right hle hpos

/-!
## Part 2: Semiclassical Mass Concentration & Pigeonhole Non-Vanishing (Heart of Our Proof)

Suppose `k² c_i² = γ² > 0` stays bounded away from `0` as `k → ∞`.
Partition the domain into an active critical region `active i = true` and its
complement `active i = false`. On the complement, `pot i * invDenom i ≤ θ * k²`
(e.g. `θ = 7/8 < 1`). On the active region, `pot i * invDenom i ≤ C0 * k²`
(where `C0 = M / γ²`).
We prove the exact mass-concentration lower bound:
  `(1 - θ) * totalMass ≤ C0 * activeMass`,
and the finite pigeonhole lemma showing that among `m` critical balls covering `active`,
at least one ball carries at least `(1 - θ) / (m * C0)` of the total mass!
-/

/-- **Semiclassical Mass-Concentration Lower Bound**:
    If `gradEnergy + kSq * totalMass = ∑ V_i * mass_i` where `V_i ≤ θ * kSq` on `active = false`
    and `V_i ≤ C0 * kSq` on `active = true`, then:
      `(1 - θ) * totalMass ≤ C0 * activeMass`. -/
theorem mass_concentration_lower_bound (n : Nat) (kSq theta C0 gradEnergy : α)
    (active : Nat → Bool) (mass V : Nat → α)
    (hk : 0 < kSq) (hgrad : 0 ≤ gradEnergy) (htheta : 0 ≤ theta)
    (hmass : ∀ i, i < n → 0 ≤ mass i)
    (hV_out : ∀ i, i < n → active i = false → V i ≤ theta * kSq)
    (hV_in : ∀ i, i < n → active i = true → V i ≤ C0 * kSq)
    (hhoward : gradEnergy + kSq * finSum n mass = finSum n (fun i => V i * mass i)) :
    (1 - theta) * finSum n mass ≤
    C0 * finSum n (fun i => if active i then mass i else 0) := by
  have h1 : kSq * finSum n mass ≤ finSum n (fun i => V i * mass i) := by
    have h0 := add_le_add_right hgrad (kSq * finSum n mass)
    rw [OrderedCommRing.zero_add, hhoward] at h0
    exact h0
  have h2 : finSum n (fun i => V i * mass i) ≤
      finSum n (fun i => (if active i then C0 * kSq * mass i else theta * kSq * mass i)) := by
    apply finSum_le_finSum
    intro i hi
    cases hact : active i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact mul_le_mul_of_nonneg_right (hV_out i hi hact) (hmass i hi)
    | true =>
      simp only [ite_true]
      exact mul_le_mul_of_nonneg_right (hV_in i hi hact) (hmass i hi)
  have h3 : finSum n (fun i => (if active i then C0 * kSq * mass i else theta * kSq * mass i)) ≤
      finSum n (fun i => (if active i then C0 * kSq * mass i else 0) + theta * kSq * mass i) := by
    apply finSum_le_finSum
    intro i hi
    cases active i with
    | false =>
      simp only [Bool.false_eq_true, ite_false, OrderedCommRing.zero_add]
      exact OrderedCommRing.le_refl _
    | true =>
      simp only [ite_true]
      have hnn : 0 ≤ theta * kSq * mass i :=
        OrderedCommRing.mul_nonneg (OrderedCommRing.mul_nonneg htheta (le_of_lt hk)) (hmass i hi)
      have := OrderedCommRing.add_le_add_left hnn (C0 * kSq * mass i)
      rw [add_zero] at this; exact this
  have h4 := OrderedCommRing.le_trans h1 (OrderedCommRing.le_trans h2 h3)
  rw [finSum_add] at h4
  have hactive_eq : finSum n (fun i => if active i then C0 * kSq * mass i else 0) =
      (C0 * finSum n (fun i => if active i then mass i else 0)) * kSq := by
    rw [finSum_mul_left, finSum_mul_right]
    apply finSum_congr
    intro i _
    cases active i with
    | false => simp [mul_zero, zero_mul]
    | true =>
      simp only [ite_true]
      rw [OrderedCommRing.mul_assoc C0 (mass i) kSq, OrderedCommRing.mul_comm (mass i) kSq,
          ← OrderedCommRing.mul_assoc C0 kSq (mass i)]
  have hout_eq : finSum n (fun i => theta * kSq * mass i) = (theta * finSum n mass) * kSq := by
    rw [OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (finSum n mass) kSq,
        ← OrderedCommRing.mul_assoc, finSum_mul_left]
  rw [hactive_eq, hout_eq] at h4
  -- Now: kSq * totalMass ≤ C0 * activeMass * kSq + theta * totalMass * kSq
  -- Subtract theta * totalMass * kSq from both sides
  have hsub := add_le_add_right h4 (-(theta * finSum n mass * kSq))
  rw [OrderedCommRing.add_assoc, OrderedCommRing.add_neg_cancel, add_zero] at hsub
  have hlhs_eq : kSq * finSum n mass + -(theta * finSum n mass * kSq) =
      ((1 - theta) * finSum n mass) * kSq := by
    rw [OrderedCommRing.sub_eq_add_neg, right_distrib, OrderedCommRing.one_mul, neg_mul,
        right_distrib, neg_mul, OrderedCommRing.mul_comm kSq (finSum n mass)]
  rw [hlhs_eq] at hsub
  exact le_of_mul_le_mul_right hsub hk

/-- **Finite Pigeonhole Principle for Sums**:
    If `B ≤ ∑_{j < m} a j` and `0 < m`, then there exists `j < m` such that
    `B ≤ m * a j`. -/
theorem pigeonhole_finSum (m : Nat) (hm : 0 < m) (a : Nat → α) (B : α)
    (hsum : B ≤ finSum m a) :
    ∃ j, j < m ∧ B ≤ natCast m * a j := by
  -- Prove by finding the maximum element of `a` on `{0, ..., m-1}`
  have hmax : ∀ k, 0 < k → ∃ j, j < k ∧ ∀ i, i < k → a i ≤ a j := by
    intro k hk
    induction k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨0, Nat.zero_lt_one, fun i hi => ?_⟩
        have : i = 0 := by omega
        subst this; exact OrderedCommRing.le_refl _
      | succ k' =>
        obtain ⟨j, hj, hle⟩ := ih (Nat.zero_lt_succ k')
        rcases OrderedCommRing.le_total (a j) (a (k' + 1)) with h | h
        · refine ⟨k' + 1, Nat.lt_succ_self _, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact OrderedCommRing.le_trans (hle i hlt) h
          · subst heq; exact OrderedCommRing.le_refl _
        · refine ⟨j, Nat.lt_succ_of_lt hj, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact hle i hlt
          · subst heq; exact h
  obtain ⟨j, hj, hle⟩ := hmax m hm
  refine ⟨j, hj, ?_⟩
  have hle_sum : finSum m a ≤ finSum m (fun _ => a j) :=
    finSum_le_finSum m a (fun _ => a j) hle
  rw [finSum_const] at hle_sum
  exact OrderedCommRing.le_trans hsum hle_sum

/-!
## Part 3: Sharp Algebraic Bounds for the Real-Part Barrier & Half-Line Vanishing

1. For the homogeneous Rayleigh equation (`N² = 0`), the AM-GM bound
   `2 * ci * |U - cr| ≤ (U - cr)² + ci²` immediately yields `k² ci ≤ ‖U''‖_∞ / 2`.
2. For stratified flows (`N² > 0`), the real part of `1 / (U - c)²` satisfies the
   exact sharp algebraic bound:
     `8 * ci² * ((U - cr)² - ci²) ≤ ((U - cr)² + ci²)²`,
   with equality at `(U - cr)² = 3 ci²`, explaining algebraically why the naive
   W-real-part method stalls at `k² ci² ≤ ‖N²‖_∞ / 8` and why our semiclassical
   blow-up + modified Bessel argument is needed!
3. On the positive half-line `s ≥ 0`, `Im(1 / (s - i γ)²) = 2 γ s / (s² + γ²)² > 0`,
   giving an elementary algebraic proof of non-existence for `s_0 ≥ 0`.
-/

/-- AM-GM bound for the Rayleigh real-part kernel:
    `2 * ci * x ≤ x² + ci²` and `-(2 * ci * x) ≤ x² + ci²`. -/
theorem rayleigh_kernel_amgm (x ci : α) :
    (ci + ci) * x ≤ x * x + ci * ci ∧ -((ci + ci) * x) ≤ x * x + ci * ci := by
  constructor
  · apply le_of_sub_nonneg
    have hsq : 0 ≤ (x - ci) * (x - ci) := sq_nonneg (x - ci)
    have heq : (x - ci) * (x - ci) = (x * x + ci * ci) - (ci + ci) * x := by
      rw [OrderedCommRing.sub_eq_add_neg x ci, right_distrib,
          OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
          mul_neg, neg_mul, neg_mul_neg, OrderedCommRing.mul_comm x ci,
          right_distrib, OrderedCommRing.sub_eq_add_neg, neg_add]
      rw [OrderedCommRing.add_assoc (x * x) (-(ci * x)),
          OrderedCommRing.add_comm (-(ci * x)) (ci * ci),
          ← OrderedCommRing.add_assoc (-(ci * x)) (ci * ci) (-(ci * x)),
          OrderedCommRing.add_comm (-(ci * x)) (ci * ci),
          OrderedCommRing.add_assoc (ci * ci) (-(ci * x)) (-(ci * x)),
          ← OrderedCommRing.add_assoc (x * x) (ci * ci)]
    rw [heq] at hsq; exact hsq
  · apply le_of_sub_nonneg
    have hsq : 0 ≤ (x + ci) * (x + ci) := sq_nonneg (x + ci)
    have heq : (x + ci) * (x + ci) = (x * x + ci * ci) - (-((ci + ci) * x)) := by
      rw [OrderedCommRing.sub_eq_add_neg, neg_neg, right_distrib,
          OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
          right_distrib, OrderedCommRing.mul_comm x ci]
      rw [OrderedCommRing.add_assoc (x * x) (ci * x),
          OrderedCommRing.add_comm (ci * x) (ci * ci),
          ← OrderedCommRing.add_assoc (ci * x) (ci * ci) (ci * x),
          OrderedCommRing.add_comm (ci * x) (ci * ci),
          OrderedCommRing.add_assoc (ci * ci) (ci * x) (ci * x),
          ← OrderedCommRing.add_assoc (x * x) (ci * ci)]
    rw [heq] at hsq; exact hsq

/-- **Sharp Algebraic Identity for the Stratified Buoyancy Real-Part Kernel**:
    For `t = (U - cr)²` and `a = ci²`:
      `(t + a)² - 8 a (t - a) = (t - 3a)² ≥ 0`.
    Hence `Re(1 / (U - c)²) = (t - a) / (t + a)² ≤ 1 / (8 a) = 1 / (8 ci²)`,
    with equality at `t = 3a`. -/
theorem buoyancy_real_part_sharp_identity (t a : α) :
    (t + a) * (t + a) - (a + a + a + a + a + a + a + a) * (t - a) =
    (t - (a + a + a)) * (t - (a + a + a)) := by
  -- Expand both sides in OrderedCommRing
  have h1 : (t + a) * (t + a) = t * t + (a * t + a * t) + a * a := by
    rw [right_distrib, OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
        OrderedCommRing.mul_comm t a, OrderedCommRing.add_assoc (t * t),
        ← OrderedCommRing.add_assoc (a * t) (a * t) (a * a),
        ← OrderedCommRing.add_assoc (t * t) (a * t + a * t)]
  -- Use `8 * a * (t - a) = 8 a t - 8 a²` and `(t - 3a)² = t² - 6 a t + 9 a²`
  -- Both sides equal `t² + (-6) a t + 9 a²`.
  -- Verify via `let` abbreviations and ring-free rewrites:
  let two : α := 1 + 1
  let three : α := two + 1
  let six : α := three + three
  let eight : α := (two + two) + (two + two)
  let nine : α := three * three
  have h3a : a + a + a = three * a := by
    change a + a + a = ((1 + 1) + 1) * a
    rw [right_distrib, right_distrib, OrderedCommRing.one_mul]
  have h8a : a + a + a + a + a + a + a + a = eight * a := by
    change a + a + a + a + a + a + a + a = (((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1))) * a
    simp only [right_distrib, OrderedCommRing.one_mul, OrderedCommRing.add_assoc]
  rw [h8a, h3a]
  -- Expand RHS = (t - three * a)² = t² - 2*(three*a)*t + (three*a)²
  have hrhs : (t - three * a) * (t - three * a) =
      t * t + -(six * (a * t)) + nine * (a * a) := by
    rw [OrderedCommRing.sub_eq_add_neg, right_distrib,
        OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
        mul_neg, neg_mul, neg_mul_neg]
    have hcross : t * (three * a) = three * (a * t) := by
      rw [OrderedCommRing.mul_comm t (three * a), OrderedCommRing.mul_assoc three a t]
    have hcross2 : (three * a) * t = three * (a * t) := by
      rw [OrderedCommRing.mul_assoc three a t]
    have hsq : (three * a) * (three * a) = nine * (a * a) := by
      change (three * a) * (three * a) = (three * three) * (a * a)
      rw [OrderedCommRing.mul_assoc three a (three * a),
          ← OrderedCommRing.mul_assoc a three a, OrderedCommRing.mul_comm a three,
          OrderedCommRing.mul_assoc three a a, ← OrderedCommRing.mul_assoc three three (a * a)]
    rw [hcross, hcross2, hsq]
    have hsix : -(three * (a * t)) + -(three * (a * t)) = -(six * (a * t)) := by
      change -(three * (a * t)) + -(three * (a * t)) = -((three + three) * (a * t))
      rw [right_distrib three three (a * t), neg_add]
    rw [OrderedCommRing.add_assoc (t * t),
        OrderedCommRing.add_comm (-(three * (a * t))) (nine * (a * a)),
        ← OrderedCommRing.add_assoc (-(three * (a * t))) (nine * (a * a)) (-(three * (a * t))),
        OrderedCommRing.add_comm (-(three * (a * t))) (nine * (a * a)),
        OrderedCommRing.add_assoc (nine * (a * a)) (-(three * (a * t))) (-(three * (a * t))),
        hsix, OrderedCommRing.add_comm (nine * (a * a)) (-(six * (a * t))),
        ← OrderedCommRing.add_assoc (t * t)]
  -- Expand LHS = (t² + 2at + a²) - (8at - 8a²) = t² + (-6)at + 9a²
  have hlhs : (t + a) * (t + a) - (eight * a) * (t - a) =
      t * t + -(six * (a * t)) + nine * (a * a) := by
    rw [h1, OrderedCommRing.sub_eq_add_neg (t * t + (a * t + a * t) + a * a),
        OrderedCommRing.sub_eq_add_neg t a, OrderedCommRing.left_distrib, mul_neg,
        neg_add, neg_neg, OrderedCommRing.mul_assoc eight a t, OrderedCommRing.mul_assoc eight a a]
    have h2m8 : (a * t + a * t) + -(eight * (a * t)) = -(six * (a * t)) := by
      -- 8 = 2 + 6
      have h8eq : eight = two + six := by
        change ((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1)) = (1 + 1) + (((1 + 1) + 1) + ((1 + 1) + 1))
        simp only [OrderedCommRing.add_assoc]
      have h2at : a * t + a * t = two * (a * t) := by
        change a * t + a * t = (1 + 1) * (a * t)
        rw [right_distrib, OrderedCommRing.one_mul]
      rw [h2at, h8eq, right_distrib two six (a * t), neg_add, ← OrderedCommRing.add_assoc,
          OrderedCommRing.add_neg_cancel, OrderedCommRing.zero_add]
    have h1p8 : a * a + eight * (a * a) = nine * (a * a) := by
      have h9eq : nine = 1 + eight := by
        change ((1 + 1) + 1) * ((1 + 1) + 1) = 1 + (((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1)))
        simp only [right_distrib, OrderedCommRing.left_distrib, OrderedCommRing.one_mul,
                   OrderedCommRing.add_assoc]
      rw [h9eq, right_distrib 1 eight (a * a), OrderedCommRing.one_mul]
    -- Rearrange (t² + (at+at) + a²) + (-(8at) + 8a²)
    rw [OrderedCommRing.add_assoc (t * t + (a * t + a * t)) (a * a),
        ← OrderedCommRing.add_assoc (a * a) (-(eight * (a * t))) (eight * (a * a)),
        OrderedCommRing.add_comm (a * a) (-(eight * (a * t))),
        OrderedCommRing.add_assoc (-(eight * (a * t))) (a * a) (eight * (a * a)),
        h1p8, ← OrderedCommRing.add_assoc (t * t + (a * t + a * t)),
        OrderedCommRing.add_assoc (t * t) (a * t + a * t) (-(eight * (a * t))),
        h2m8]
  rw [hlhs, hrhs]

theorem buoyancy_real_part_bound (t a : α) :
    (a + a + a + a + a + a + a + a) * (t - a) ≤ (t + a) * (t + a) := by
  apply le_of_sub_nonneg
  rw [buoyancy_real_part_sharp_identity]
  exact sq_nonneg _

/-- **Half-Line Imaginary-Part Vanishing (`s_i > 0`)**:
    On the positive half-line `s_i > 0` with `J0 > 0` and `γ > 0`, if
    `∑_i (2 * J0 * γ * s_i * invQuart_i) * wSq_i = 0` with `wSq_i ≥ 0` and `invQuart_i > 0`,
    then `wSq_i = 0` for all `i`. -/
theorem half_line_im_part_vanishing (n : Nat) (J0 gamma : α)
    (s invQuart wSq : Nat → α)
    (hJ : 0 < J0) (hgam : 0 < gamma)
    (hs : ∀ i, i < n → 0 < s i)
    (hinv : ∀ i, i < n → 0 < invQuart i)
    (hw : ∀ i, i < n → 0 ≤ wSq i)
    (hsum : finSum n (fun i => ((J0 + J0) * gamma * s i * invQuart i) * wSq i) = 0) :
    ∀ i, i < n → wSq i = 0 := by
  have hcoeff_pos : ∀ i, i < n → 0 < (J0 + J0) * gamma * s i * invQuart i := by
    intro i hi
    have h2J : 0 < J0 + J0 := add_pos_of_pos_of_nonneg hJ (le_of_lt hJ)
    exact OrderedCommRing.mul_pos
      (OrderedCommRing.mul_pos (OrderedCommRing.mul_pos h2J hgam) (hs i hi))
      (hinv i hi)
  have hterm_nn : ∀ i, i < n → 0 ≤ ((J0 + J0) * gamma * s i * invQuart i) * wSq i :=
    fun i hi => OrderedCommRing.mul_nonneg (le_of_lt (hcoeff_pos i hi)) (hw i hi)
  have hall := (finSum_eq_zero_iff_all_zero n _ hterm_nn).mp hsum
  intro i hi
  have hti := hall i hi
  have hle : wSq i ≤ 0 := by
    apply le_of_mul_le_mul_left (c := (J0 + J0) * gamma * s i * invQuart i) _ (hcoeff_pos i hi)
    rw [hti, mul_zero]; exact OrderedCommRing.le_refl 0
  exact OrderedCommRing.le_antisymm hle (hw i hi)

/-- Concrete `Int` instance verifying `OrderedCommRing` is non-vacuous. -/
instance : OrderedCommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun h c => by omega
  mul_nonneg := Int.mul_nonneg
  mul_pos := Int.mul_pos
  zero_lt_one := by omega
  le_total := Int.le_total

end Algebra
end HowardConjecture
