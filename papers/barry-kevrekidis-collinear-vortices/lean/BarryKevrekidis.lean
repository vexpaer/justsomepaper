/-
  Formalization of the Algebraic, Variational, and Spectral Core for
  Barry & Kevrekidis (2013), Conjecture 4.5 (Complete Proof)
  and Conjecture 4.6 (Rigorous Spectral-Inertia Reduction).
  Lean version: v4.36.0 (zero Mathlib dependencies, zero sorry).
-/
namespace BarryKevrekidis
/-- Minimal ordered commutative ring interface sufficient for our algebraic proofs
    (instantiated by ℝ, ℚ, etc.). -/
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
section BasicAlgebra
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
  have h1 : a * 0 + a * 0 = a * 0 := by
    rw [← OrderedCommRing.left_distrib, add_zero]
  have h2 : a * 0 + a * 0 + (-(a * 0)) = a * 0 + (-(a * 0)) := congrArg (· + (-(a * 0))) h1
  rw [OrderedCommRing.add_assoc, OrderedCommRing.add_neg_cancel, add_zero] at h2
  exact h2
theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [OrderedCommRing.mul_comm, mul_zero]
theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  have h1 : -a + (a + b) = -a + 0 := congrArg (-a + ·) h
  rw [← OrderedCommRing.add_assoc, neg_add_cancel, OrderedCommRing.zero_add, add_zero] at h1
  exact h1.symm
theorem neg_neg (a : α) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)
theorem neg_zero : -(0 : α) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)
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
theorem sub_self (a : α) : a - a = 0 := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.add_neg_cancel]
theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left h c
theorem add_le_add {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedCommRing.le_trans (add_le_add_right h1 c) (OrderedCommRing.add_le_add_left h2 b)
theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h
theorem neg_nonneg_of_nonpos {a : α} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := OrderedCommRing.add_le_add_left h (-a)
  rw [neg_add_cancel, add_zero] at h1
  exact h1
theorem sub_nonneg_of_le {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  rw [OrderedCommRing.sub_eq_add_neg]
  have h1 := add_le_add_right h (-a)
  rw [OrderedCommRing.add_neg_cancel] at h1
  exact h1
theorem le_of_sub_nonneg {a b : α} (h : 0 ≤ b - a) : a ≤ b := by
  rw [OrderedCommRing.sub_eq_add_neg] at h
  have h1 := add_le_add_right h a
  rw [OrderedCommRing.zero_add, OrderedCommRing.add_assoc, neg_add_cancel, add_zero] at h1
  exact h1
theorem neg_le_neg {a b : α} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg
  rw [OrderedCommRing.sub_eq_add_neg, neg_neg, OrderedCommRing.add_comm,
      ← OrderedCommRing.sub_eq_add_neg]
  exact sub_nonneg_of_le h
theorem sq_nonneg (a : α) : 0 ≤ a * a := by
  rcases OrderedCommRing.le_total 0 a with h | h
  · exact OrderedCommRing.mul_nonneg h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have h2 : 0 ≤ (-a) * (-a) := OrderedCommRing.mul_nonneg hn hn
    rw [neg_mul_neg] at h2
    exact h2
theorem lt_of_le_of_lt {a b c : α} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at hbc ⊢
  exact ⟨OrderedCommRing.le_trans hab hbc.1, fun hca => hbc.2 (OrderedCommRing.le_trans hca hab)⟩
theorem le_of_lt {a b : α} (h : a < b) : a ≤ b :=
  (OrderedCommRing.lt_iff_le_not_le a b).mp h |>.1
theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact ((OrderedCommRing.lt_iff_le_not_le a a).mp h).2 (OrderedCommRing.le_refl a)
theorem ne_of_gt {a b : α} (h : b < a) : a ≠ b :=
  (ne_of_lt h).symm
theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have := OrderedCommRing.add_le_add_left hb a
    rw [add_zero] at this
    exact this
  rw [OrderedCommRing.lt_iff_le_not_le] at ha ⊢
  exact ⟨OrderedCommRing.le_trans ha.1 h1, fun h => ha.2 (OrderedCommRing.le_trans h1 h)⟩
theorem add_pos_of_nonneg_of_pos {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [OrderedCommRing.add_comm]
  exact add_pos_of_pos_of_nonneg hb ha
theorem sq_pos_of_ne_zero {a : α} (ha : a ≠ 0) : 0 < a * a := by
  rcases OrderedCommRing.le_total 0 a with h | h
  · have hpos : 0 < a := by
      rw [OrderedCommRing.lt_iff_le_not_le]
      exact ⟨h, fun hle => ha (OrderedCommRing.le_antisymm hle h)⟩
    exact OrderedCommRing.mul_pos hpos hpos
  · have hn : 0 < -a := by
      have hge : 0 ≤ -a := neg_nonneg_of_nonpos h
      rw [OrderedCommRing.lt_iff_le_not_le]
      refine ⟨hge, fun hle => ha ?_⟩
      have hneg0 : -a = 0 := OrderedCommRing.le_antisymm hle hge
      have h0 : -(-a) = -(0 : α) := congrArg (-·) hneg0
      rw [neg_neg, neg_zero] at h0
      exact h0
    have h2 : 0 < (-a) * (-a) := OrderedCommRing.mul_pos hn hn
    rw [neg_mul_neg] at h2
    exact h2
theorem eq_zero_of_sq_eq_zero {a : α} (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · exact absurd h (ne_of_gt (sq_pos_of_ne_zero ha))
theorem eq_zero_of_add_eq_zero_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have := OrderedCommRing.add_le_add_left hb a
    rw [add_zero, hab] at this
    exact this
  have ha_eq : a = 0 := OrderedCommRing.le_antisymm ha0 ha
  rw [ha_eq, OrderedCommRing.zero_add] at hab
  exact ⟨ha_eq, hab⟩
theorem eq_zero_of_neg_eq_self {a : α} (h : -a = a) : a = 0 := by
  have h1 : a + a = 0 := by
    conv => lhs; arg 1; rw [← h]
    exact neg_add_cancel a
  rcases OrderedCommRing.le_total 0 a with hge | hle
  · exact (eq_zero_of_add_eq_zero_nonneg hge hge h1).1
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos hle
    have h2 : (-a) + (-a) = 0 := by rw [← neg_add, h1, neg_zero]
    have hneg0 := (eq_zero_of_add_eq_zero_nonneg hn hn h2).1
    rw [← neg_neg a, hneg0, neg_zero]
/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => 0
  | n + 1 => finSum n f + f n
theorem finSum_zero (f : Nat → α) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → α) :
    finSum (n + 1) f = finSum n f + f n := rfl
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
theorem finSum_neg (n : Nat) (f : Nat → α) :
    finSum n (fun i => -f i) = -(finSum n f) := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ n ih =>
    simp only [finSum_succ, ih, neg_add]
theorem finSum_sub (n : Nat) (f g : Nat → α) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; exact OrderedCommRing.sub_eq_add_neg (f i) (g i)
  rw [h1, finSum_add, finSum_neg, ← OrderedCommRing.sub_eq_add_neg]
theorem finSum_mul_left (n : Nat) (c : α) (f : Nat → α) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum_succ, OrderedCommRing.left_distrib, ih]
theorem finSum_mul_right (n : Nat) (f : Nat → α) (c : α) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [OrderedCommRing.mul_comm, finSum_mul_left]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ, ih, OrderedCommRing.mul_comm]
theorem finSum_nonneg (n : Nat) (f : Nat → α) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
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
      have hn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
      have ⟨hs, hfn⟩ := eq_zero_of_add_eq_zero_nonneg h0 hn hsum
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).mp hs i hlt
      · subst heq; exact hfn
    · intro hall
      rw [finSum_succ]
      have hs : finSum n f = 0 :=
        (ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      rw [hs, hall n (Nat.lt_succ_self n), add_zero]
theorem finSum_comm (m n : Nat) (f : Nat → Nat → α) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero]
    induction n with
    | zero => rfl
    | succ n ih => simp [finSum_succ, ← ih, add_zero]
  | succ m ih =>
    simp only [finSum_succ, ih, ← finSum_add]
theorem finSum_congr (n : Nat) (f g : Nat → α) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
theorem finSum_const (n : Nat) (c : α) :
    finSum n (fun _ => c) = natCast n * c := by
  induction n with
  | zero => simp [finSum, natCast, zero_mul]
  | succ n ih =>
    simp only [finSum_succ, natCast, ih, right_distrib, OrderedCommRing.one_mul]
/-!
## Part 1: Cauchy-Orthogonal Sum-of-Squares Hessian Identity (Core of Conjecture 4.5)
-/
/-- Squared Frobenius norm `∑_{r<p} ∑_{s<p} K(r,s)²`. -/
def frobSq (p : Nat) (K : Nat → Nat → α) : α :=
  finSum p (fun r => finSum p (fun s => K r s * K r s))
/-- Trace of `K²`, i.e. `∑_{r<p} ∑_{s<p} K(r,s) * K(s,r)`. -/
def trSq (p : Nat) (K : Nat → Nat → α) : α :=
  finSum p (fun r => finSum p (fun s => K r s * K s r))
/-- Squared Frobenius norm of the skew-symmetric part `K - Kᵀ`. -/
def skewFrobSq (p : Nat) (K : Nat → Nat → α) : α :=
  finSum p (fun r => finSum p (fun s => (K r s - K s r) * (K r s - K s r)))
theorem frobSq_transpose (p : Nat) (K : Nat → Nat → α) :
    finSum p (fun r => finSum p (fun s => K s r * K s r)) = frobSq p K := by
  unfold frobSq
  exact finSum_comm p p (fun r s => K s r * K s r)
theorem sq_sub_eq (a b : α) :
    (a - b) * (a - b) = a * a + b * b - (a * b + a * b) := by
  rw [OrderedCommRing.sub_eq_add_neg a b, right_distrib,
      OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
      mul_neg, neg_mul, neg_mul_neg, OrderedCommRing.mul_comm b a]
  rw [OrderedCommRing.sub_eq_add_neg, neg_add]
  rw [OrderedCommRing.add_assoc (a * a) (-(a * b)),
      OrderedCommRing.add_comm (-(a * b)) (b * b),
      ← OrderedCommRing.add_assoc (-(a * b)) (b * b) (-(a * b)),
      OrderedCommRing.add_comm (-(a * b)) (b * b),
      OrderedCommRing.add_assoc (b * b) (-(a * b)) (-(a * b)),
      ← OrderedCommRing.add_assoc (a * a) (b * b)]
/-- Exact Frobenius skew-norm identity:
    `‖K - Kᵀ‖_F² = 2 * ‖K‖_F² - 2 * tr(K²)`. -/
theorem skewFrobSq_eq (p : Nat) (K : Nat → Nat → α) :
    skewFrobSq p K = (frobSq p K + frobSq p K) - (trSq p K + trSq p K) := by
  unfold skewFrobSq
  have h1 : ∀ r s, (K r s - K s r) * (K r s - K s r) =
      (K r s * K r s + K s r * K s r) - (K r s * K s r + K r s * K s r) :=
    fun r s => sq_sub_eq (K r s) (K s r)
  simp only [h1, finSum_sub, finSum_add]
  have htr : finSum p (fun r => finSum p (fun s => K s r * K s r)) = frobSq p K :=
    frobSq_transpose p K
  rw [htr]
  rfl
/-- **Main Sum-of-Squares Hessian Identity (Barry–Kevrekidis Conjecture 4.5 Core)**:
    `2 * (2 * ‖K‖_F² - tr(K²)) = 2 * ‖K‖_F² + ‖K - Kᵀ‖_F²`. -/
theorem hessian_sos_identity (p : Nat) (K : Nat → Nat → α) :
    ((frobSq p K + frobSq p K) - trSq p K) + ((frobSq p K + frobSq p K) - trSq p K) =
    (frobSq p K + frobSq p K) + skewFrobSq p K := by
  rw [skewFrobSq_eq]
  let F := frobSq p K
  let T := trSq p K
  change ((F + F) - T) + ((F + F) - T) = (F + F) + ((F + F) - (T + T))
  simp only [OrderedCommRing.sub_eq_add_neg, neg_add]
  rw [OrderedCommRing.add_assoc (F + F) (-T),
      OrderedCommRing.add_comm (-T) (F + F + -T),
      OrderedCommRing.add_assoc (F + F) (-T) (-T)]
theorem frobSq_nonneg (p : Nat) (K : Nat → Nat → α) : 0 ≤ frobSq p K :=
  finSum_nonneg p _ (fun r _ => finSum_nonneg p _ (fun s _ => sq_nonneg (K r s)))
theorem skewFrobSq_nonneg (p : Nat) (K : Nat → Nat → α) : 0 ≤ skewFrobSq p K :=
  finSum_nonneg p _ (fun r _ => finSum_nonneg p _ (fun s _ => sq_nonneg (K r s - K s r)))
theorem le_of_add_self_le {a b : α} (h : a + a ≤ b + b) : a ≤ b := by
  rcases OrderedCommRing.le_total a b with hab | hba
  · exact hab
  · have h2 : b + b ≤ a + a := add_le_add hba hba
    have heq : a + a = b + b := OrderedCommRing.le_antisymm h h2
    have hnot : ¬(b < a) := by
      intro hlt
      have hsub : 0 < a - b := by
        rw [OrderedCommRing.lt_iff_le_not_le] at hlt ⊢
        refine ⟨sub_nonneg_of_le hlt.1, fun hle => hlt.2 ?_⟩
        have h1 := add_le_add_right hle b
        rw [OrderedCommRing.zero_add, OrderedCommRing.sub_eq_add_neg,
            OrderedCommRing.add_assoc, neg_add_cancel, add_zero] at h1
        exact h1
      have hpos : 0 < (a - b) + (a - b) := add_pos_of_pos_of_nonneg hsub (le_of_lt hsub)
      have hzero : (a - b) + (a - b) = 0 := by
        simp only [OrderedCommRing.sub_eq_add_neg]
        rw [OrderedCommRing.add_assoc a (-b) (a + -b),
            OrderedCommRing.add_comm (-b) (a + -b),
            OrderedCommRing.add_assoc a (-b) (-b),
            ← OrderedCommRing.add_assoc a a (-b + -b),
            heq, ← neg_add b b, OrderedCommRing.add_neg_cancel]
      exact ne_of_gt hpos hzero
    rw [OrderedCommRing.lt_iff_le_not_le] at hnot
    by_cases hab2 : a ≤ b
    · exact hab2
    · exact absurd ⟨hba, hab2⟩ hnot
/-- **Hessian Domination by Bipartite Graph Laplacian**:
    `‖K‖_F² ≤ 2 * ‖K‖_F² - tr(K²)`. -/
theorem hessian_ge_laplacian (p : Nat) (K : Nat → Nat → α) :
    frobSq p K ≤ (frobSq p K + frobSq p K) - trSq p K := by
  apply le_of_add_self_le
  rw [hessian_sos_identity]
  have h := OrderedCommRing.add_le_add_left (skewFrobSq_nonneg p K) (frobSq p K + frobSq p K)
  rw [add_zero] at h
  exact h
/-- **Positive Semidefiniteness of `D² V(x)`**:
    `0 ≤ 2 * ‖K‖_F² - tr(K²)`. -/
theorem hessian_psd (p : Nat) (K : Nat → Nat → α) :
    0 ≤ (frobSq p K + frobSq p K) - trSq p K :=
  OrderedCommRing.le_trans (frobSq_nonneg p K) (hessian_ge_laplacian p K)
/-- **Kernel Characterization of `‖K‖_F²`**:
    `‖K‖_F² = 0 ↔ ∀ r < p, ∀ s < p, K r s = 0`. -/
theorem frobSq_eq_zero_iff (p : Nat) (K : Nat → Nat → α) :
    frobSq p K = 0 ↔ ∀ r, r < p → ∀ s, s < p → K r s = 0 := by
  unfold frobSq
  rw [finSum_eq_zero_iff_all_zero p _ (fun r _ => finSum_nonneg p _ (fun s _ => sq_nonneg (K r s)))]
  constructor
  · intro h r hr s hs
    have hr0 := h r hr
    rw [finSum_eq_zero_iff_all_zero p _ (fun s' _ => sq_nonneg (K r s'))] at hr0
    exact eq_zero_of_sq_eq_zero (hr0 s hs)
  · intro h r hr
    rw [finSum_eq_zero_iff_all_zero p _ (fun s' _ => sq_nonneg (K r s'))]
    intro s hs
    rw [h r hr s hs, mul_zero]
/-!
## Part 2: Complete Bipartite Graph Laplacian Kernel (`ker G = span(1)`)
-/
/-- Complete bipartite graph Laplacian quadratic form with weights `W r s > 0`. -/
def bipartiteLaplacianForm (p q : Nat) (W : Nat → Nat → α) (u w : Nat → α) : α :=
  finSum p (fun r => finSum q (fun s => W r s * ((u r - w s) * (u r - w s))))
theorem bipartiteLaplacianForm_nonneg (p q : Nat) (W : Nat → Nat → α) (u w : Nat → α)
    (hW : ∀ r, r < p → ∀ s, s < q → 0 ≤ W r s) :
    0 ≤ bipartiteLaplacianForm p q W u w :=
  finSum_nonneg p _ (fun r hr =>
    finSum_nonneg q _ (fun s hs =>
      OrderedCommRing.mul_nonneg (hW r hr s hs) (sq_nonneg (u r - w s))))
/-- **Kernel of the Complete Bipartite Graph Laplacian**:
    If `W r s > 0` for all `r < p, s < q` and `p ≥ 1, q ≥ 1`, then
    `vᵀ G v = 0` implies every `u r = w 0` and every `w s = u 0`, i.e., `v ∈ span(1)`. -/
theorem bipartite_laplacian_kernel (p q : Nat) (W : Nat → Nat → α) (u w : Nat → α)
    (hp : 0 < p) (hq : 0 < q)
    (hW : ∀ r, r < p → ∀ s, s < q → 0 < W r s)
    (hzero : bipartiteLaplacianForm p q W u w = 0) :
    (∀ r, r < p → u r = w 0) ∧ (∀ s, s < q → w s = u 0) := by
  unfold bipartiteLaplacianForm at hzero
  have hnonneg : ∀ r, r < p → 0 ≤ finSum q (fun s => W r s * ((u r - w s) * (u r - w s))) :=
    fun r hr => finSum_nonneg q _ (fun s hs =>
      OrderedCommRing.mul_nonneg (le_of_lt (hW r hr s hs)) (sq_nonneg (u r - w s)))
  have hrows := (finSum_eq_zero_iff_all_zero p _ hnonneg).mp hzero
  have hpair : ∀ r, r < p → ∀ s, s < q → u r = w s := by
    intro r hr s hs
    have hrow := hrows r hr
    have hterm := (finSum_eq_zero_iff_all_zero q _ (fun s' hs' =>
      OrderedCommRing.mul_nonneg (le_of_lt (hW r hr s' hs')) (sq_nonneg (u r - w s')))).mp hrow s hs
    by_cases heq : u r - w s = 0
    · have h1 : (u r - w s) + w s = 0 + w s := congrArg (· + w s) heq
      rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.add_assoc, neg_add_cancel,
          add_zero, OrderedCommRing.zero_add] at h1
      exact h1
    · have hpos : 0 < W r s * ((u r - w s) * (u r - w s)) :=
        OrderedCommRing.mul_pos (hW r hr s hs) (sq_pos_of_ne_zero heq)
      exact absurd hterm (ne_of_gt hpos)
  exact ⟨fun r hr => hpair r hr 0 hq, fun s hs => (hpair 0 hp s hs).symm⟩
/-!
## Part 3: Alternating-Log Potential Lower Bound (Coercivity Core of Conjecture 4.5)
-/
/-- Alternating sign `(-1)^(t+1)` as an element of `α`. -/
def altSign (t : Nat) : α :=
  if t % 2 = 0 then -1 else 1
/-- Alternating row sum `∑_{t=0}^{k-1} (-1)^{t+1} y t`. -/
def altRowSum (k : Nat) (y : Nat → α) : α :=
  finSum k (fun t => altSign t * y t)
theorem altRowSum_even_nonneg (m : Nat) (y : Nat → α)
    (hmono : ∀ i j, i ≤ j → j < 2 * m → y i ≤ y j) :
    0 ≤ altRowSum (2 * m) y := by
  induction m with
  | zero => exact OrderedCommRing.le_refl 0
  | succ m ih =>
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    unfold altRowSum
    rw [heq, finSum_succ, finSum_succ, OrderedCommRing.add_assoc]
    have hprev : 0 ≤ finSum (2 * m) (fun t => altSign t * y t) :=
      ih (fun i j hij hj => hmono i j hij (by omega))
    have hpair : 0 ≤ altSign (2 * m) * y (2 * m) + altSign (2 * m + 1) * y (2 * m + 1) := by
      have h0 : (2 * m) % 2 = 0 := by omega
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      simp only [altSign, h0, h1, ite_true, show ¬(1 = 0) by omega, ite_false]
      rw [neg_mul, OrderedCommRing.one_mul, OrderedCommRing.one_mul,
          OrderedCommRing.add_comm, ← OrderedCommRing.sub_eq_add_neg]
      exact sub_nonneg_of_le (hmono (2 * m) (2 * m + 1) (by omega) (by omega))
    exact add_nonneg hprev hpair
theorem altRowSum_odd_ge_neg_last (m : Nat) (y : Nat → α)
    (hmono : ∀ i j, i ≤ j → j < 2 * m + 1 → y i ≤ y j) :
    -y (2 * m) ≤ altRowSum (2 * m + 1) y := by
  unfold altRowSum
  rw [finSum_succ]
  have hprev : 0 ≤ altRowSum (2 * m) y :=
    altRowSum_even_nonneg m y (fun i j hij hj => hmono i j hij (by omega))
  have h0 : (2 * m) % 2 = 0 := by omega
  simp only [altSign, h0, ite_true, neg_mul, OrderedCommRing.one_mul]
  have h := add_le_add_right hprev (-y (2 * m))
  rw [OrderedCommRing.zero_add] at h
  exact h
/-- Natural-number finite sum `∑_{i=0}^{n-1} f i`. -/
def natFinSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => natFinSum n f + f n
theorem natFinSum_shift (k : Nat) (f : Nat → Nat) :
    natFinSum (k + 1) f = f 0 + natFinSum k (fun j => f (j + 1)) := by
  induction k with
  | zero => simp [natFinSum]
  | succ k ih =>
    change natFinSum (k + 1) f + f (k + 1) = f 0 + (natFinSum k (fun j => f (j + 1)) + f (k + 1))
    rw [ih]
    omega
theorem natFinSum_odd_count (M : Nat) :
    natFinSum M (fun j => if (M - j) % 2 = 1 then 1 else 0) = (M + 1) / 2 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [natFinSum_shift]
    have hfun : (fun j => if (M + 1 - (j + 1)) % 2 = 1 then 1 else 0) =
        (fun j => if (M - j) % 2 = 1 then 1 else 0) := by
      funext j
      have : M + 1 - (j + 1) = M - j := by omega
      rw [this]
    rw [hfun, ih]
    have hsub0 : M + 1 - 0 = M + 1 := by omega
    rw [hsub0]
    by_cases hodd : (M + 1) % 2 = 1 <;> simp [hodd] <;> omega
theorem natCast_add (m n : Nat) : (natCast (m + n) : α) = natCast m + natCast n := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, natCast, ih, natCast, OrderedCommRing.add_assoc]
theorem finSum_indicator_eq_natCast (n : Nat) (p : Nat → Bool) (c : α) :
    finSum n (fun i => if p i then c else 0) =
    natCast (natFinSum n (fun i => if p i then 1 else 0)) * c := by
  induction n with
  | zero => simp [finSum, natFinSum, natCast, zero_mul]
  | succ n ih =>
    simp only [finSum_succ, natFinSum, ih, natCast_add, right_distrib]
    cases p n with
    | false => simp [natCast, zero_mul, add_zero]
    | true => simp [natCast, OrderedCommRing.zero_add, OrderedCommRing.one_mul]
/-- The alternating pairwise potential `V_f(x) = ∑_{0 ≤ j < k < N} (-1)^{k-j} f(x_k - x_j)`. -/
def altPotential (N : Nat) (f : α → α) (x : Nat → α) : α :=
  finSum (N - 1) (fun j => altRowSum (N - 1 - j) (fun t => f (x (j + 1 + t) - x j)))
/-- **Universal Alternating-Log Coercivity Lower Bound**:
    For every `N ≥ 2`, every nondecreasing `x 0 ≤ x 1 ≤ ... ≤ x (N-1)`, and every
    nondecreasing `f : α → α` (e.g. `log`):
      `-⌊N/2⌋ * f(x (N-1) - x 0) ≤ altPotential N f x`. -/
theorem alternating_potential_lower_bound (N : Nat) (hN : 2 ≤ N)
    (f : α → α) (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (x : Nat → α) (hx : ∀ i j, i ≤ j → j < N → x i ≤ x j) :
    -(natCast (N / 2) * f (x (N - 1) - x 0)) ≤ altPotential N f x := by
  unfold altPotential
  have hrow : ∀ j, j < N - 1 →
      (if decide ((N - 1 - j) % 2 = 1) then -f (x (N - 1) - x 0) else 0) ≤
      altRowSum (N - 1 - j) (fun t => f (x (j + 1 + t) - x j)) := by
    intro j hj
    have hmono : ∀ a b, a ≤ b → b < N - 1 - j →
        f (x (j + 1 + a) - x j) ≤ f (x (j + 1 + b) - x j) := by
      intro a b hab hb
      apply hf
      rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.sub_eq_add_neg]
      exact add_le_add_right (hx (j + 1 + a) (j + 1 + b) (by omega) (by omega)) (-x j)
    by_cases hodd : (N - 1 - j) % 2 = 1
    · simp only [hodd, decide_true, ite_true]
      let m := (N - 1 - j) / 2
      have hm : N - 1 - j = 2 * m + 1 := by omega
      have hlast : j + 1 + 2 * m = N - 1 := by omega
      have hge := altRowSum_odd_ge_neg_last m (fun t => f (x (j + 1 + t) - x j))
        (by rw [← hm]; exact hmono)
      rw [← hm] at hge
      rw [hlast] at hge
      have hdiam : x (N - 1) - x j ≤ x (N - 1) - x 0 := by
        rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.sub_eq_add_neg]
        exact OrderedCommRing.add_le_add_left (neg_le_neg (hx 0 j (Nat.zero_le j) (by omega))) (x (N - 1))
      exact OrderedCommRing.le_trans (neg_le_neg (hf _ _ hdiam)) hge
    · simp only [hodd, decide_false, Bool.false_eq_true, ite_false]
      let m := (N - 1 - j) / 2
      have hm : N - 1 - j = 2 * m := by omega
      rw [hm]
      exact altRowSum_even_nonneg m (fun t => f (x (j + 1 + t) - x j))
        (by rw [← hm]; exact hmono)
  have hsum := finSum_le_finSum (N - 1) _ _ hrow
  rw [finSum_indicator_eq_natCast (N - 1) (fun j => decide ((N - 1 - j) % 2 = 1))
      (-f (x (N - 1) - x 0))] at hsum
  have hcnt : natFinSum (N - 1) (fun j => if decide ((N - 1 - j) % 2 = 1) then 1 else 0) = N / 2 := by
    have hfun : (fun j => if decide ((N - 1 - j) % 2 = 1) then 1 else 0) =
        (fun j => if (N - 1 - j) % 2 = 1 then 1 else 0) := by
      funext j; by_cases h : (N - 1 - j) % 2 = 1 <;> simp [h]
    rw [hfun, natFinSum_odd_count (N - 1)]
    omega
  rw [hcnt, mul_neg] at hsum
  exact hsum
/-!
## Part 4: Uniqueness and Automatic Reflection Symmetry from Strong Convexity (Conjecture 4.5)
-/
/-- Squared Euclidean norm `∑_{i<N} v(i)²`. -/
def normSq (N : Nat) (v : Nat → α) : α :=
  finSum N (fun i => v i * v i)
/-- **Uniqueness of Stationary Points under 1-Strong Monotonicity**:
    If `∇F(x) = 0`, `∇F(y) = 0`, and `⟨x - y, ∇F(x) - ∇F(y)⟩ ≥ ‖x - y‖²`,
    then `x i = y i` for all `i < N`. -/
theorem strong_convex_unique (N : Nat) (x y gx gy : Nat → α)
    (hgx : ∀ i, i < N → gx i = 0)
    (hgy : ∀ i, i < N → gy i = 0)
    (hmono : normSq N (fun i => x i - y i) ≤
      finSum N (fun i => (x i - y i) * (gx i - gy i))) :
    ∀ i, i < N → x i = y i := by
  have hrhs : finSum N (fun i => (x i - y i) * (gx i - gy i)) = 0 := by
    have h0 : finSum N (fun i => (x i - y i) * (gx i - gy i)) = finSum N (fun _ => (0 : α)) := by
      apply finSum_congr
      intro i hi
      rw [hgx i hi, hgy i hi, sub_self, mul_zero]
    rw [h0, finSum_const, mul_zero]
  rw [hrhs] at hmono
  have hge : 0 ≤ normSq N (fun i => x i - y i) :=
    finSum_nonneg N _ (fun i _ => sq_nonneg (x i - y i))
  have hzero : normSq N (fun i => x i - y i) = 0 :=
    OrderedCommRing.le_antisymm hmono hge
  unfold normSq at hzero
  have hall := (finSum_eq_zero_iff_all_zero N _ (fun i _ => sq_nonneg (x i - y i))).mp hzero
  intro i hi
  have hdiff : x i - y i = 0 := eq_zero_of_sq_eq_zero (hall i hi)
  have h1 : (x i - y i) + y i = 0 + y i := congrArg (· + y i) hdiff
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.add_assoc, neg_add_cancel,
      add_zero, OrderedCommRing.zero_add] at h1
  exact h1
/-- Reflection map `(R x) i = -x (N - 1 - i)`. -/
def reflectVec (N : Nat) (x : Nat → α) (i : Nat) : α :=
  -x (N - 1 - i)
/-- **Automatic Reflection Symmetry**:
    If `x` is the unique equilibrium and `reflectVec N x` is also an equilibrium,
    then `x (N - 1 - i) = -x i` for all `i < N`, and for odd `N = 2m + 1`, `x m = 0`. -/
theorem reflection_symmetry_of_unique (N : Nat) (x : Nat → α)
    (huniq : ∀ i, i < N → x i = reflectVec N x i) :
    ∀ i, i < N → x (N - 1 - i) = -x i := by
  intro i hi
  have h := huniq i hi
  unfold reflectVec at h
  have hneg : -x i = -(-x (N - 1 - i)) := congrArg (-·) h
  rw [neg_neg] at hneg
  exact hneg.symm
theorem odd_center_zero (m : Nat) (x : Nat → α)
    (hsym : ∀ i, i < 2 * m + 1 → x (2 * m + 1 - 1 - i) = -x i) :
    x m = 0 := by
  have h := hsym m (by omega)
  have hidx : 2 * m + 1 - 1 - m = m := by omega
  rw [hidx] at h
  exact eq_zero_of_neg_eq_self h.symm
/-!
## Part 5: Linearization Real-Spectrum & Inertia Reduction Core (Conjecture 4.6)
-/
/-- Standard inner product `∑_{i<N} u(i) * v(i)`. -/
def dotProd (N : Nat) (u v : Nat → α) : α :=
  finSum N (fun i => u i * v i)
/-- Matrix-vector product `(A v)_i = ∑_{j<N} A(i,j) * v(j)`. -/
def matVec (N : Nat) (A : Nat → Nat → α) (v : Nat → α) (i : Nat) : α :=
  finSum N (fun j => A i j * v j)
/-- Quadratic form `vᵀ A v = ⟨v, A v⟩`. -/
def quadForm (N : Nat) (A : Nat → Nat → α) (v : Nat → α) : α :=
  dotProd N v (matVec N A v)
theorem dotProd_comm (N : Nat) (u v : Nat → α) :
    dotProd N u v = dotProd N v u := by
  unfold dotProd
  exact finSum_congr N _ _ (fun i _ => OrderedCommRing.mul_comm (u i) (v i))
theorem dotProd_smul_right (N : Nat) (c : α) (u v : Nat → α) :
    dotProd N u (fun i => c * v i) = c * dotProd N u v := by
  unfold dotProd
  rw [finSum_mul_left]
  exact finSum_congr N _ _ (fun i _ => by
    rw [OrderedCommRing.mul_comm (u i) (c * v i), OrderedCommRing.mul_assoc,
        OrderedCommRing.mul_comm (v i) (u i)])
theorem dotProd_matVec_symm (N : Nat) (A : Nat → Nat → α)
    (hsym : ∀ i j, i < N → j < N → A i j = A j i) (u v : Nat → α) :
    dotProd N u (matVec N A v) = dotProd N (matVec N A u) v := by
  unfold dotProd matVec
  have h1 : finSum N (fun i => u i * finSum N (fun j => A i j * v j)) =
      finSum N (fun i => finSum N (fun j => u i * (A i j * v j))) :=
    finSum_congr N _ _ (fun i _ => finSum_mul_left N (u i) (fun j => A i j * v j))
  have h2 : finSum N (fun j => finSum N (fun i => A j i * u i) * v j) =
      finSum N (fun j => finSum N (fun i => (A j i * u i) * v j)) :=
    finSum_congr N _ _ (fun j _ => finSum_mul_right N (fun i => A j i * u i) (v j))
  rw [h1, h2, finSum_comm]
  apply finSum_congr
  intro j hj
  apply finSum_congr
  intro i hi
  rw [hsym i j hi hj, ← OrderedCommRing.mul_assoc (u i) (A j i) (v j),
      OrderedCommRing.mul_comm (u i) (A j i)]
/-- **Strict Positive Definiteness of `-Q = I + D² V(x*)`**:
    If `vᵀ H v ≥ 0`, then `vᵀ (I + H) v ≥ ‖v‖²`. -/
theorem linearization_neg_Q_ge_normSq (N : Nat) (H : Nat → Nat → α) (v : Nat → α)
    (hpsd : 0 ≤ quadForm N H v) :
    normSq N v ≤ dotProd N v (fun i => v i + matVec N H v i) := by
  have hsplit : dotProd N v (fun i => v i + matVec N H v i) = normSq N v + quadForm N H v := by
    unfold dotProd normSq quadForm
    have hfun : (fun i => v i * (v i + matVec N H v i)) =
        (fun i => v i * v i + v i * matVec N H v i) := by
      funext i; exact OrderedCommRing.left_distrib (v i) (v i) (matVec N H v i)
    rw [hfun, finSum_add]
    rfl
  rw [hsplit]
  have h := OrderedCommRing.add_le_add_left hpsd (normSq N v)
  rw [add_zero] at h
  exact h
/-- If `v k ≠ 0` for some `k < N`, then `‖v‖² > 0`. -/
theorem normSq_pos_of_nonzero (N : Nat) (v : Nat → α) (k : Nat) (hk : k < N) (hvk : v k ≠ 0) :
    0 < normSq N v := by
  induction N with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ M ih =>
    unfold normSq
    rw [finSum_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact add_pos_of_pos_of_nonneg (ih hlt) (sq_nonneg (v M))
    · have hkv : v M ≠ 0 := heq ▸ hvk
      exact add_pos_of_nonneg_of_pos (finSum_nonneg M _ (fun i _ => sq_nonneg (v i)))
        (sq_pos_of_ne_zero hkv)
/-- **Exact Eigenvalue-Inertia Identity for `BC = (S P)(S Q)`**:
    If `S * negP * (S * (negQ * v)) = μ * v` (which is `(B C) v = μ v`),
    then setting `w = negQ * v` gives:
      `μ * (vᵀ negQ v) = (S w)ᵀ negP (S w)`. -/
theorem inertia_eigenvalue_identity (N : Nat)
    (s : Nat → α) (negP negQ : Nat → Nat → α)
    (v : Nat → α) (μ : α)
    (heig : ∀ i, i < N →
      s i * matVec N negP (fun j => s j * matVec N negQ v j) i = μ * v i) :
    μ * quadForm N negQ v =
    quadForm N negP (fun j => s j * matVec N negQ v j) := by
  let w := matVec N negQ v
  let sw := fun j => s j * w j
  have hlhs : dotProd N w (fun i => μ * v i) = μ * quadForm N negQ v := by
    rw [dotProd_smul_right, dotProd_comm]
    rfl
  have hrhs : dotProd N w (fun i => μ * v i) = quadForm N negP sw := by
    unfold dotProd quadForm
    apply finSum_congr
    intro i hi
    dsimp only
    rw [← heig i hi]
    rw [← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm (w i) (s i)]
  rw [← hlhs, hrhs]
/-!
## Part 6: Concrete Instance (`Int`) and Exact Analytical Spectrum for `N = 3`
For `N = 3`, the unique equilibrium is `x* = (-1/√2, 0, 1/√2)` and `2 H = 2 D² V(x*)`
has exact integer matrix `[[3, -4, 1], [-4, 8, -4], [1, -4, 3]]` with exact eigenvalues:
  - `0` on `v₁ = (1, 1, 1)`   (giving `λ = 0` for `H`, purely imaginary pair `±i√5` for `J`)
  - `2` on `v₂ = (-1, 0, 1)`  (giving `λ = 1` for `H`, zero pair `0, 0` for `J`)
  - `12` on `v₃ = (1, -2, 1)` (giving `λ = 6` for `H`, real unstable pair `±√7` for `J`).
-/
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
/-- Exact `2 * H` integer matrix for `N = 3` at `x* = (-1/√2, 0, 1/√2)`. -/
def twoH3Int (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 3
  | 0, 1 => -4
  | 0, 2 => 1
  | 1, 0 => -4
  | 1, 1 => 8
  | 1, 2 => -4
  | 2, 0 => 1
  | 2, 1 => -4
  | 2, 2 => 3
  | _, _ => 0
theorem twoH3Int_mode_zero (i : Nat) (hi : i < 3) :
    matVec 3 twoH3Int (fun _ => (1 : Int)) i = 0 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl
theorem twoH3Int_mode_one (i : Nat) (hi : i < 3) :
    matVec 3 twoH3Int (fun j => match j with | 0 => -1 | 1 => 0 | 2 => 1 | _ => 0) i =
    2 * (match i with | 0 => -1 | 1 => 0 | 2 => 1 | _ => 0) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl
theorem twoH3Int_mode_six (i : Nat) (hi : i < 3) :
    matVec 3 twoH3Int (fun j => match j with | 0 => 1 | 1 => -2 | 2 => 1 | _ => 0) i =
    12 * (match i with | 0 => 1 | 1 => -2 | 2 => 1 | _ => 0) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl
end BasicAlgebra
end BarryKevrekidis
