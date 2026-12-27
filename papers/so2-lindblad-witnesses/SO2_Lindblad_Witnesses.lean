/-
  SO2_Lindblad_Witnesses.lean

  Standalone, Init-only Lean 4.36.0 formalization for Open Quantum Problem SO2:
  "Analytic infeasibility witnesses for two-bath Lindblad steady states"
  (extending O2; Sarma, Kulkarni, Purkayastha, Tupkary, arXiv:2602.01794v2).

  Zero external dependencies (Init only), zero sorry, zero warnings,
  zero custom axioms, zero native_decide. All theorems are proved over an
  arbitrary linearly ordered field K (holding in particular over Q and R).
-/

namespace SO2Lindblad

/-- Minimal linearly ordered field interface (pure Init, no Mathlib). -/
class LinOrdField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section FieldBasics

variable {K : Type} [F : LinOrdField K]

local instance : Zero K := ⟨F.zero⟩
local instance : One K := ⟨F.one⟩
local instance : Add K := ⟨F.add⟩
local instance : Neg K := ⟨F.neg⟩
local instance : Mul K := ⟨F.mul⟩
local instance : Sub K := ⟨fun a b => F.add a (F.neg b)⟩
local instance : Div K := ⟨fun a b => F.mul a (F.inv b)⟩
local instance : LE K := ⟨F.le⟩
local instance : LT K := ⟨F.lt⟩

def kinv (a : K) : K := F.inv a
def two : K := (1 : K) + (1 : K)

theorem k_add_assoc (a b c : K) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem k_add_comm (a b : K) : a + b = b + a := F.add_comm a b
theorem k_zero_add (a : K) : (0 : K) + a = a := F.zero_add a
theorem k_add_neg_cancel (a : K) : a + (-a) = (0 : K) := F.add_neg_cancel a
theorem k_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem k_mul_comm (a b : K) : a * b = b * a := F.mul_comm a b
theorem k_one_mul (a : K) : (1 : K) * a = a := F.one_mul a
theorem k_left_distrib (a b c : K) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem k_mul_inv_cancel (a : K) (h : a ≠ (0 : K)) : a * kinv a = (1 : K) := F.mul_inv_cancel a h
theorem k_zero_lt_one : (0 : K) < (1 : K) := F.zero_lt_one
theorem k_le_refl (a : K) : a ≤ a := F.le_refl a
theorem k_le_trans (a b c : K) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := F.le_trans a b c h1 h2
theorem k_le_antisymm (a b : K) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2
theorem k_le_total (a b : K) : a ≤ b ∨ b ≤ a := F.le_total a b
theorem k_lt_iff_le_not_le (a b : K) : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := F.lt_iff_le_not_le a b
theorem k_add_le_add_left (a b c : K) (h : a ≤ b) : c + a ≤ c + b := F.add_le_add_left a b c h
theorem k_mul_nonneg (a b : K) (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b := F.mul_nonneg a b ha hb
theorem k_mul_pos (a b : K) (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b := F.mul_pos a b ha hb


theorem add_zero (a : K) : a + 0 = a := by
  rw [k_add_comm, k_zero_add]

theorem mul_one (a : K) : a * 1 = a := by
  rw [k_mul_comm, k_one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [k_mul_comm, k_left_distrib, k_mul_comm c a, k_mul_comm c b]

theorem neg_add_cancel (a : K) : -a + a = 0 := by
  rw [k_add_comm, k_add_neg_cancel]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun x => (-c) + x) h
  rw [← k_add_assoc, ← k_add_assoc, neg_add_cancel, k_zero_add, k_zero_add] at h1
  exact h1

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← k_left_distrib, k_zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [k_mul_comm, mul_zero]

theorem neg_eq_iff {a b : K} : -a = b ↔ a + b = 0 := by
  constructor
  · intro h; rw [← h, k_add_neg_cancel]
  · intro h; apply add_left_cancel (c := a); rw [k_add_neg_cancel, h]

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_iff.mpr (k_zero_add F.zero)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_iff.mpr (neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_iff.mpr
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := k_add_assoc _ _ _
    _ = a + (-a + (b + -b)) := by rw [← k_add_assoc b, k_add_comm b (-a), k_add_assoc]
    _ = (a + -a) + (b + -b) := (k_add_assoc _ _ _).symm
    _ = 0 + 0 := by rw [k_add_neg_cancel, k_add_neg_cancel]
    _ = 0 := k_zero_add 0

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_iff.mpr; rw [← k_left_distrib, k_add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [k_mul_comm, mul_neg, k_mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_def (a b : K) : a - b = a + -b := rfl

theorem div_def (a b : K) : a / b = a * kinv b := rfl

theorem sub_self (a : K) : a - a = 0 := k_add_neg_cancel a

theorem sub_eq_zero {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a + -b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [k_add_assoc, neg_add_cancel, add_zero, k_zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_def, neg_add, neg_neg, k_add_comm]; rfl

theorem left_distrib_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_def, k_left_distrib, mul_neg]; rfl

theorem right_distrib_sub (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_def, right_distrib, neg_mul]; rfl

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := (k_lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ (b ≤ a) := (k_lt_iff_le_not_le a b).mp h |>.2

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := by
  intro heq; subst heq; exact not_le_of_lt h (k_le_refl a)

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := (ne_of_gt h).symm

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [k_lt_iff_le_not_le]
  refine ⟨k_le_trans a b c (le_of_lt h1) (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h1 (k_le_trans b c a (le_of_lt h2) hca)

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [k_lt_iff_le_not_le]
  refine ⟨k_le_trans a b c (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (k_le_trans b c a h2 hca)

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [k_lt_iff_le_not_le]
  refine ⟨k_le_trans a b c h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (k_le_trans c a b hca h1)

theorem add_le_add_right {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [k_add_comm a c, k_add_comm b c]; exact k_add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  k_le_trans _ (b + c) _ (add_le_add_right c h1) (k_add_le_add_left c d b h2)

theorem add_lt_add_left {a b : K} (c : K) (h : a < b) : c + a < c + b := by
  rw [k_lt_iff_le_not_le]
  refine ⟨k_add_le_add_left a b c (le_of_lt h), ?_⟩
  intro hle
  have h1 := k_add_le_add_left _ _ (-c) hle
  rw [← k_add_assoc, ← k_add_assoc, neg_add_cancel, k_zero_add, k_zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [k_add_comm a c, k_add_comm b c]; exact add_lt_add_left c h

theorem add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 := add_lt_add_left a hb
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rw [k_zero_add] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) : (0 : K) < a + b := by
  have h : a + 0 ≤ a + b := k_add_le_add_left 0 b a hb
  rw [add_zero] at h
  exact lt_of_lt_of_le ha h

theorem sub_nonneg {a b : K} : (0 : K) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right b h
    rw [k_zero_add, sub_def, k_add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right (-b) h
    rw [k_add_neg_cancel] at h1
    exact h1

theorem sub_pos {a b : K} : (0 : K) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right b h
    rw [k_zero_add, sub_def, k_add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right (-b) h
    rw [k_add_neg_cancel] at h1
    exact h1

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := sub_nonneg.mpr h
  have h2 : -a + 0 ≤ -a + (b - a) := k_add_le_add_left 0 (b - a) (-a) h1
  rw [add_zero, sub_def, k_add_comm b (-a), ← k_add_assoc] at h2
  -- Directly: add (-a - b) to a <= b
  have h3 := add_le_add_right (-a + -b) h
  have hL : a + (-a + -b) = -b := by rw [← k_add_assoc, k_add_neg_cancel, k_zero_add]
  have hR : b + (-a + -b) = -a := by
    rw [k_add_comm (-a) (-b), ← k_add_assoc, k_add_neg_cancel, k_zero_add]
  rw [hL, hR] at h3
  exact h3

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  rw [← left_distrib_sub]
  exact k_mul_nonneg c (b - a) hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : a * c ≤ b * c := by
  rw [k_mul_comm a c, k_mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : (0 : K) < c) : c * a < c * b := by
  apply sub_pos.mp
  rw [← left_distrib_sub]
  exact k_mul_pos c (b - a) hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : (0 : K) < c) : a * c < b * c := by
  rw [k_mul_comm a c, k_mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_left_cancel {a b c : K} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : kinv c * (c * a) = kinv c * (c * b) := congrArg (F.mul (kinv c)) h
  
  rw [← k_mul_assoc, ← k_mul_assoc, k_mul_comm (kinv c) c, k_mul_inv_cancel c hc,
      k_one_mul, k_one_mul] at h1
  exact h1

theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      apply mul_left_cancel ha
      rw [h, mul_zero]
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a

theorem inv_pos {a : K} (ha : (0 : K) < a) : (0 : K) < kinv a := by
  rcases k_le_total 0 (kinv a) with h | h
  · rw [k_lt_iff_le_not_le]
    refine ⟨h, ?_⟩
    intro h0
    have heq : kinv a = 0 := k_le_antisymm _ _ h0 h
    have h1 := k_mul_inv_cancel a (ne_of_gt ha)
    rw [heq, mul_zero] at h1
    exact ne_of_gt k_zero_lt_one h1.symm
  · exfalso
    have hneg : (0 : K) ≤ -(kinv a) := by
      have := neg_le_neg h; rw [neg_zero] at this; exact this
    have hprod : (0 : K) ≤ a * (-(kinv a)) := k_mul_nonneg a (-(kinv a)) (le_of_lt ha) hneg
    rw [mul_neg, k_mul_inv_cancel a (ne_of_gt ha)] at hprod
    have h1 := add_le_add_right (1 : K) hprod
    rw [k_zero_add, neg_add_cancel] at h1
    exact not_le_of_lt k_zero_lt_one h1

theorem div_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a / b :=
  k_mul_pos a (kinv b) ha (inv_pos hb)

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_def, k_mul_assoc, k_mul_comm (kinv b) b, k_mul_inv_cancel b hb, mul_one]

theorem two_pos : (0 : K) < two := add_pos k_zero_lt_one k_zero_lt_one

theorem sq_nonneg (a : K) : (0 : K) ≤ a * a := by
  rcases k_le_total 0 a with h | h
  · exact k_mul_nonneg a a h h
  · have hn : (0 : K) ≤ -a := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    rw [← neg_mul_neg]
    exact k_mul_nonneg _ _ hn hn

/-- Noncomputable absolute value via Classical.propDecidable. -/
noncomputable def absK (a : K) : K :=
  @ite K ((0 : K) ≤ a) (Classical.propDecidable _) a (-a)

theorem le_absK (a : K) : a ≤ absK a := by
  unfold absK
  split
  · exact k_le_refl a
  · rename_i h
    rcases k_le_total 0 a with h1 | h1
    · exact absurd h1 h
    · have hn : (0 : K) ≤ -a := by have := neg_le_neg h1; rw [neg_zero] at this; exact this
      exact k_le_trans a 0 (-a) h1 hn

theorem neg_le_absK (a : K) : -a ≤ absK a := by
  unfold absK
  split
  · rename_i h
    have hn : -a ≤ (0 : K) := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    exact k_le_trans (-a) 0 a hn h
  · exact k_le_refl (-a)

theorem absK_nonneg (a : K) : (0 : K) ≤ absK a := by
  unfold absK
  split
  · assumption
  · rename_i h
    rcases k_le_total 0 a with h1 | h1
    · exact absurd h1 h
    · have := neg_le_neg h1; rw [neg_zero] at this; exact this

theorem absK_mul_of_nonneg {c a : K} (hc : (0 : K) ≤ c) : absK (c * a) = c * absK a := by
  unfold absK
  split
  · rename_i hca
    split
    · rfl
    · rename_i ha
      have ha_le : a ≤ 0 := by
        rcases k_le_total 0 a with h1 | h1
        · exact absurd h1 ha
        · exact h1
      have hca_le : c * a ≤ 0 := by
        have := mul_le_mul_of_nonneg_left ha_le hc
        rw [mul_zero] at this; exact this
      have h0 : c * a = 0 := k_le_antisymm _ _ hca_le hca
      rw [mul_neg, h0, neg_zero]
  · rename_i hca
    split
    · rename_i ha
      exact absurd (k_mul_nonneg c a hc ha) hca
    · rw [mul_neg]

theorem mul_le_absK_of_abs_le_one {y r : K} (hy1 : y ≤ 1) (hy2 : -(1 : K) ≤ y) :
    y * r ≤ absK r := by
  rcases k_le_total 0 r with hr | hr
  · have h1 : y * r ≤ 1 * r := mul_le_mul_of_nonneg_right hy1 hr
    rw [k_one_mul] at h1
    exact k_le_trans _ r _ h1 (le_absK r)
  · have hnr : (0 : K) ≤ -r := by have := neg_le_neg hr; rw [neg_zero] at this; exact this
    have h1 : (-(1 : K)) * (-r) ≤ y * (-r) := mul_le_mul_of_nonneg_right hy2 hnr
    rw [neg_mul_neg, k_one_mul, mul_neg] at h1
    have h2 := neg_le_neg h1
    rw [neg_neg] at h2
    exact k_le_trans _ (-r) _ h2 (neg_le_absK r)

theorem absK_sub_le_add_absK (a b : K) : absK (a - b) ≤ absK a + absK b := by
  unfold absK
  split
  · rw [sub_def]
    exact add_le_add (le_absK a) (neg_le_absK b)
  · rw [neg_sub, sub_def]
    have h := add_le_add (le_absK b) (neg_le_absK a)
    rw [k_add_comm (absK b) (absK a)] at h; exact h

theorem two_mul_sq_add_sq_ge_sq_sub (a b : K) :
    (a - b) * (a - b) ≤ two * (a * a + b * b) := by
  apply sub_nonneg.mp
  have hid : two * (a * a + b * b) - (a - b) * (a - b) = (a + b) * (a + b) := by
    have h2a : two * (a * a + b * b) = (a * a + b * b) + (a * a + b * b) := by
      dsimp [two]; rw [right_distrib, k_one_mul]
    have hsub : (a - b) * (a - b) = (a * a + b * b) - two * (a * b) := by
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub, k_mul_comm b a]
      rw [sub_def, sub_def, sub_def, sub_def]
      dsimp [two]
      rw [right_distrib, k_one_mul, neg_add, neg_add, neg_neg]
      calc (a * a + -(a * b)) + (-(a * b) + b * b)
          = a * a + (-(a * b) + (-(a * b) + b * b)) := k_add_assoc _ _ _
        _ = a * a + (b * b + (-(a * b) + -(a * b))) := by
            rw [k_add_comm (-(a * b)) (b * b), ← k_add_assoc (-(a * b)),
                k_add_comm (-(a * b)) (b * b), k_add_assoc (b * b)]
        _ = (a * a + b * b) + (-(a * b) + -(a * b)) := (k_add_assoc _ _ _).symm
    have hadd : (a + b) * (a + b) = (a * a + b * b) + two * (a * b) := by
      rw [right_distrib, k_left_distrib, k_left_distrib, k_mul_comm b a]
      dsimp [two]; rw [right_distrib, k_one_mul]
      calc (a * a + a * b) + (a * b + b * b)
          = a * a + (a * b + (a * b + b * b)) := k_add_assoc _ _ _
        _ = a * a + (b * b + (a * b + a * b)) := by
            rw [k_add_comm (a * b) (b * b), ← k_add_assoc (a * b),
                k_add_comm (a * b) (b * b), k_add_assoc (b * b)]
        _ = (a * a + b * b) + (a * b + a * b) := (k_add_assoc _ _ _).symm
    rw [h2a, hsub, hadd]
    let S := a * a + b * b
    show (S + S) - (S - two * (a * b)) = S + two * (a * b)
    rw [sub_def, sub_def, neg_add, neg_neg, k_add_assoc S S, ← k_add_assoc S (-S),
        k_add_neg_cancel, k_zero_add]
  rw [hid]
  exact sq_nonneg (a + b)

/- ============================================================================
   PART I: EXACT N = 2 XXZ POPULATION & COHERENCE CLASSIFICATION
   ============================================================================ -/

/-- Exact eigenbasis population residuals of a local single-qubit two-bath
    Lindblad generator (Eq. 32 of Sarma et al., N = 2 XXZ) in terms of total
    diagonal Kossakowski rates A = a_L + a_R, B = b_L + b_R, C = c_L + c_R.
    Scaled by 4 to remain purely polynomial (actual residuals are r_k4 / 4). -/
def n2_r_pp4 (B C p_pp p_T p_S : K) : K :=
  B * (p_T + p_S) - two * (C * p_pp)

def n2_r_mm4 (B C p_mm p_T p_S : K) : K :=
  C * (p_T + p_S) - two * (B * p_mm)

def n2_r_T4 (A B C p_pp p_mm p_T p_S : K) : K :=
  A * (p_S - p_T) + C * (p_pp - p_T) + B * (p_mm - p_T)

def n2_r_S4 (A B C p_pp p_mm p_T p_S : K) : K :=
  A * (p_T - p_S) + C * (p_pp - p_S) + B * (p_mm - p_S)

/-- Real part of the (T, S) coherence <T | L_2'[rho_0] | S>, scaled by 8:
    8 * Re <T|L_2'[rho_0]|S> = (b_L - b_R)*(2 p_mm + p_T + p_S) - (c_L - c_R)*(2 p_pp + p_T + p_S). -/
def n2_coh_re8 (bL bR cL cR p_pp p_mm p_T p_S : K) : K :=
  (bL - bR) * (two * p_mm + p_T + p_S) - (cL - cR) * (two * p_pp + p_T + p_S)

/-- Imaginary part of the (T, S) coherence <T | L_2'[rho_0] | S> from local Lamb shifts:
    Im <T|L_2'[rho_0]|S> = (p_T - p_S) * (h_z^(L) - h_z^(R)). -/
def n2_coh_im (hL hR p_T p_S : K) : K :=
  (p_T - p_S) * (hL - hR)

/-- Theorem 1: Exact trace preservation r_++ + r_-- + r_T + r_S = 0. -/
theorem n2_trace_preservation (A B C p_pp p_mm p_T p_S : K) :
    n2_r_pp4 B C p_pp p_T p_S + n2_r_mm4 B C p_mm p_T p_S
      + n2_r_T4 A B C p_pp p_mm p_T p_S + n2_r_S4 A B C p_pp p_mm p_T p_S = 0 := by
  dsimp [n2_r_pp4, n2_r_mm4, n2_r_T4, n2_r_S4]
  have hA : A * (p_S - p_T) + A * (p_T - p_S) = 0 := by
    rw [← k_left_distrib, ← neg_sub p_S p_T, k_add_neg_cancel, mul_zero]
  have hBC_cancel : ∀ R p0 : K,
      (R * (p_T + p_S) + -(two * (R * p0)))
        + (R * (p0 - p_T) + R * (p0 - p_S)) = 0 := by
    intro R p0
    rw [left_distrib_sub, left_distrib_sub, k_left_distrib R p_T p_S]
    dsimp [two]; rw [right_distrib, k_one_mul, neg_add, sub_def, sub_def]
    let x := R * p_T; let y := R * p_S; let z := R * p0
    show ((x + y) + (-z + -z)) + ((z + -x) + (z + -y)) = 0
    have h1 : (z + -x) + (z + -y) = (z + z) + (-x + -y) := by
      rw [k_add_assoc z, ← k_add_assoc (-x), k_add_comm (-x) z,
          k_add_assoc z, ← k_add_assoc z]
    have h2 : (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
      rw [k_add_assoc x, ← k_add_assoc y, k_add_comm y (-x),
          k_add_assoc (-x), ← k_add_assoc x]
    have h3 : (-z + -z) + (z + z) = (-z + z) + (-z + z) := by
      rw [k_add_assoc (-z), ← k_add_assoc (-z) z, k_add_comm (-z) z,
          k_add_assoc z, ← k_add_assoc (-z), k_add_comm z (-z)]
    calc ((x + y) + (-z + -z)) + ((z + -x) + (z + -y))
        = ((x + y) + (-x + -y)) + ((-z + -z) + (z + z)) := by
          rw [h1, k_add_assoc (x + y), k_add_comm (z + z) (-x + -y),
              ← k_add_assoc (-z + -z), k_add_comm (-z + -z) (-x + -y),
              k_add_assoc (-x + -y), ← k_add_assoc (x + y)]
      _ = ((x + -x) + (y + -y)) + ((-z + z) + (-z + z)) := by rw [h2, h3]
      _ = (0 + 0) + (0 + 0) := by
          rw [k_add_neg_cancel, k_add_neg_cancel, neg_add_cancel]
      _ = 0 := by rw [k_zero_add, k_zero_add]
  have hC := hBC_cancel C p_pp
  have hB := hBC_cancel B p_mm
  let b1 := B * (p_T + p_S); let c2 := -(two * (C * p_pp))
  let c1 := C * (p_T + p_S); let b2 := -(two * (B * p_mm))
  let aT := A * (p_S - p_T); let cT := C * (p_pp - p_T); let bT := B * (p_mm - p_T)
  let aS := A * (p_T - p_S); let cS := C * (p_pp - p_S); let bS := B * (p_mm - p_S)
  show (((b1 + c2) + (c1 + b2)) + (aT + cT + bT)) + (aS + cS + bS) = 0
  have hT_S : (aT + cT + bT) + (aS + cS + bS)
      = (aT + aS) + ((cT + cS) + (bT + bS)) := by
    have step1 : (aT + cT + bT) + (aS + cS + bS) = ((aT + cT) + (aS + cS)) + (bT + bS) := by
      rw [k_add_assoc (aT + cT), ← k_add_assoc bT, k_add_comm bT (aS + cS),
          k_add_assoc (aS + cS), ← k_add_assoc (aT + cT)]
    have step2 : (aT + cT) + (aS + cS) = (aT + aS) + (cT + cS) := by
      rw [k_add_assoc aT, ← k_add_assoc cT, k_add_comm cT aS,
          k_add_assoc aS, ← k_add_assoc aT]
    rw [step1, step2, k_add_assoc]
  have hpp_mm : (b1 + c2) + (c1 + b2) = (c1 + c2) + (b1 + b2) := by
    rw [k_add_assoc b1, ← k_add_assoc c2, k_add_comm c2 c1,
        k_add_assoc c1, ← k_add_assoc b1, k_add_comm b1 c1,
        k_add_assoc c1, ← k_add_assoc b1, k_add_comm b1 c2,
        k_add_assoc c2, ← k_add_assoc c1]
  rw [k_add_assoc ((b1 + c2) + (c1 + b2)), hT_S, hpp_mm, hA, k_zero_add]
  have hcomb : ((c1 + c2) + (b1 + b2)) + ((cT + cS) + (bT + bS))
      = ((c1 + c2) + (cT + cS)) + ((b1 + b2) + (bT + bS)) := by
    rw [k_add_assoc (c1 + c2), ← k_add_assoc (b1 + b2),
        k_add_comm (b1 + b2) (cT + cS), k_add_assoc (cT + cS),
        ← k_add_assoc (c1 + c2)]
  rw [hcomb, hC, hB, k_zero_add]

/-- Theorem 2: Exact singlet-triplet difference identity:
    r_T4 - r_S4 = (2A + B + C) * (p_S - p_T). -/
theorem n2_rT_sub_rS_identity (A B C p_pp p_mm p_T p_S : K) :
    n2_r_T4 A B C p_pp p_mm p_T p_S - n2_r_S4 A B C p_pp p_mm p_T p_S
      = (two * A + B + C) * (p_S - p_T) := by
  dsimp [n2_r_T4, n2_r_S4]
  have hA : A * (p_S - p_T) - A * (p_T - p_S) = (two * A) * (p_S - p_T) := by
    rw [← left_distrib_sub, ← neg_sub p_S p_T, sub_def, neg_neg]
    dsimp [two]
    rw [right_distrib, k_one_mul, k_left_distrib, right_distrib]
  have hC : C * (p_pp - p_T) - C * (p_pp - p_S) = C * (p_S - p_T) := by
    rw [← left_distrib_sub]
    congr 1
    rw [sub_def, sub_def, sub_def, neg_add, neg_neg, k_add_assoc p_pp,
        k_add_comm (-p_T), ← k_add_assoc p_pp, ← k_add_assoc p_pp, k_add_neg_cancel, k_zero_add]
    rfl
  have hB : B * (p_mm - p_T) - B * (p_mm - p_S) = B * (p_S - p_T) := by
    rw [← left_distrib_sub]
    congr 1
    rw [sub_def, sub_def, sub_def, neg_add, neg_neg, k_add_assoc p_mm,
        k_add_comm (-p_T), ← k_add_assoc p_mm, ← k_add_assoc p_mm, k_add_neg_cancel, k_zero_add]
    rfl
  have hlin : ∀ a1 c1 b1 a2 c2 b2 : K,
      (a1 + c1 + b1) - (a2 + c2 + b2) = ((a1 - a2) + (b1 - b2)) + (c1 - c2) := by
    intro a1 c1 b1 a2 c2 b2
    rw [sub_def, sub_def, sub_def, sub_def, neg_add, neg_add]
    have s1 : (a1 + c1 + b1) + ((-a2 + -c2) + -b2)
        = ((a1 + c1) + (-a2 + -c2)) + (b1 + -b2) := by
      rw [k_add_assoc (a1 + c1), ← k_add_assoc b1, k_add_comm b1 (-a2 + -c2),
          k_add_assoc (-a2 + -c2), ← k_add_assoc (a1 + c1)]
    have s2 : (a1 + c1) + (-a2 + -c2) = (a1 + -a2) + (c1 + -c2) := by
      rw [k_add_assoc a1, ← k_add_assoc c1, k_add_comm c1 (-a2),
          k_add_assoc (-a2), ← k_add_assoc a1]
    rw [s1, s2, k_add_assoc (a1 + -a2), k_add_comm (c1 + -c2) (b1 + -b2),
        ← k_add_assoc (a1 + -a2)]
  rw [hlin, hA, hB, hC, ← right_distrib, ← right_distrib]

/-- Theorem 3: Universal 2-entry analytic dual SDP witness lower bound for N = 2 XXZ.
    With actual residuals r_k = r_k4 / 4 and trace normalization A + B + C = t_L + t_R,
    |r_T| + |r_S| >= (t_L + t_R)/4 * |p_S - p_T| (stated here scaled by 4). -/
theorem n2_two_entry_dual_witness (A B C tL tR p_pp p_mm p_T p_S : K)
    (hA : (0 : K) ≤ A) (hB : (0 : K) ≤ B) (hC : (0 : K) ≤ C) (hsum : A + B + C = tL + tR) :
    (tL + tR) * absK (p_S - p_T) ≤
      absK (n2_r_T4 A B C p_pp p_mm p_T p_S) + absK (n2_r_S4 A B C p_pp p_mm p_T p_S) := by
  have hcoef : tL + tR ≤ two * A + B + C := by
    rw [← hsum]
    dsimp [two]
    rw [right_distrib, k_one_mul]
    have h1 : A ≤ A + A := by
      have := k_add_le_add_left 0 A A hA
      rw [add_zero] at this; exact this
    exact add_le_add_right C (add_le_add_right B h1)
  have hABC_nn : (0 : K) ≤ A + B + C := add_nonneg (add_nonneg hA hB) hC
  have hcoef_nn : (0 : K) ≤ two * A + B + C := k_le_trans _ (tL + tR) _ (hsum ▸ hABC_nn) hcoef
  have h1 : (tL + tR) * absK (p_S - p_T) ≤ (two * A + B + C) * absK (p_S - p_T) :=
    mul_le_mul_of_nonneg_right hcoef (absK_nonneg _)
  rw [← absK_mul_of_nonneg hcoef_nn, ← n2_rT_sub_rS_identity A B C p_pp p_mm p_T p_S] at h1
  exact k_le_trans _ _ _ h1 (absK_sub_le_add_absK _ _)

/-- Theorem 4: Universal Frobenius (pop+coh) lower bound for N = 2 XXZ:
    2 * (r_T4^2 + r_S4^2) >= (t_L + t_R)^2 * (p_S - p_T)^2.
    Dividing by 32 gives tau_{pop,coh}^2 >= (t_L + t_R)^2 / 32 * (p_S - p_T)^2. -/
theorem n2_coherence_frobenius_lower_bound (A B C tL tR p_pp p_mm p_T p_S : K)
    (hA : (0 : K) ≤ A) (hB : (0 : K) ≤ B) (hC : (0 : K) ≤ C) (hsum : A + B + C = tL + tR) :
    ((tL + tR) * (tL + tR)) * ((p_S - p_T) * (p_S - p_T)) ≤
      two * (n2_r_T4 A B C p_pp p_mm p_T p_S * n2_r_T4 A B C p_pp p_mm p_T p_S
           + n2_r_S4 A B C p_pp p_mm p_T p_S * n2_r_S4 A B C p_pp p_mm p_T p_S) := by
  have hABC_nn : (0 : K) ≤ tL + tR := hsum ▸ add_nonneg (add_nonneg hA hB) hC
  have hcoef : tL + tR ≤ two * A + B + C := by
    rw [← hsum]; dsimp [two]; rw [right_distrib, k_one_mul]
    have h1 : A ≤ A + A := by have := k_add_le_add_left 0 A A hA; rw [add_zero] at this; exact this
    exact add_le_add_right C (add_le_add_right B h1)
  have hcoef_nn : (0 : K) ≤ two * A + B + C := k_le_trans _ _ _ hABC_nn hcoef
  have hsq : (tL + tR) * (tL + tR) ≤ (two * A + B + C) * (two * A + B + C) :=
    k_le_trans _ ((tL + tR) * (two * A + B + C)) _
      (mul_le_mul_of_nonneg_left hcoef hABC_nn)
      (mul_le_mul_of_nonneg_right hcoef hcoef_nn)
  have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (p_S - p_T))
  have hprod : ((two * A + B + C) * (two * A + B + C)) * ((p_S - p_T) * (p_S - p_T))
      = ((two * A + B + C) * (p_S - p_T)) * ((two * A + B + C) * (p_S - p_T)) := by
    let X := two * A + B + C; let Y := p_S - p_T
    show (X * X) * (Y * Y) = (X * Y) * (X * Y)
    rw [k_mul_assoc X X, ← k_mul_assoc X Y Y, k_mul_comm X Y, k_mul_assoc Y X Y,
        ← k_mul_assoc X Y, k_mul_comm Y X]
  rw [hprod, ← n2_rT_sub_rS_identity A B C p_pp p_mm p_T p_S] at h1
  exact k_le_trans _ _ _ h1 (two_mul_sq_add_sq_ge_sq_sub _ _)

/-- Theorem 5: Complete necessary and sufficient population feasibility criterion
    for N = 2 XXZ with t_L + t_R > 0: exact zero residuals exist iff p_S = p_T. -/
theorem n2_pop_feasible_iff (tL tR p_pp p_mm p_T p_S : K) (ht : (0 : K) < tL + tR) :
    (∃ A B C : K, (0 : K) ≤ A ∧ (0 : K) ≤ B ∧ (0 : K) ≤ C ∧ A + B + C = tL + tR ∧
      n2_r_pp4 B C p_pp p_T p_S = 0 ∧ n2_r_mm4 B C p_mm p_T p_S = 0 ∧
      n2_r_T4 A B C p_pp p_mm p_T p_S = 0 ∧ n2_r_S4 A B C p_pp p_mm p_T p_S = 0)
    ↔ p_S = p_T := by
  constructor
  · rintro ⟨A, B, C, hA, _hB, _hC, hsum, _, _, hT, hS⟩
    have hdiff := n2_rT_sub_rS_identity A B C p_pp p_mm p_T p_S
    rw [hT, hS, sub_self] at hdiff
    have hcoef_pos : (0 : K) < two * A + B + C := by
      have hcoef : tL + tR ≤ two * A + B + C := by
        rw [← hsum]; dsimp [two]; rw [right_distrib, k_one_mul]
        have h1 : A ≤ A + A := by have := k_add_le_add_left 0 A A hA; rw [add_zero] at this; exact this
        exact add_le_add_right C (add_le_add_right B h1)
      exact lt_of_lt_of_le ht hcoef
    rcases mul_eq_zero_iff.mp hdiff.symm with hc0 | hp0
    · exact absurd hc0 (ne_of_gt hcoef_pos)
    · exact sub_eq_zero.mp hp0
  · intro hp
    refine ⟨tL + tR, 0, 0, le_of_lt ht, k_le_refl 0, k_le_refl 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_zero, add_zero]
    · dsimp [n2_r_pp4]; rw [zero_mul, zero_mul, mul_zero, sub_self]
    · dsimp [n2_r_mm4]; rw [zero_mul, zero_mul, mul_zero, sub_self]
    · dsimp [n2_r_T4]; rw [hp, sub_self, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
    · dsimp [n2_r_S4]; rw [hp, sub_self, mul_zero, zero_mul, zero_mul, add_zero, add_zero]

/-- Theorem 6: Non-degenerate (ergodic, B + C > 0) N = 2 population feasibility
    for positive populations requires p_S = p_T AND p_T^2 = p_pp * p_mm. -/
theorem n2_ergodic_feasible_necessity (A B C tL tR p_pp p_mm p_T p_S : K)
    (hA : (0 : K) ≤ A) (hB : (0 : K) ≤ B) (hC : (0 : K) ≤ C) (hsum : A + B + C = tL + tR)
    (ht : (0 : K) < tL + tR) (hBC : (0 : K) < B + C)
    (hp_pp : (0 : K) < p_pp) (hp_mm : (0 : K) < p_mm)
    (h1 : n2_r_pp4 B C p_pp p_T p_S = 0) (h2 : n2_r_mm4 B C p_mm p_T p_S = 0)
    (hT : n2_r_T4 A B C p_pp p_mm p_T p_S = 0) (hS : n2_r_S4 A B C p_pp p_mm p_T p_S = 0) :
    p_S = p_T ∧ p_T * p_T = p_pp * p_mm := by
  have hp : p_S = p_T :=
    (n2_pop_feasible_iff tL tR p_pp p_mm p_T p_S ht).mp
      ⟨A, B, C, hA, hB, hC, hsum, h1, h2, hT, hS⟩
  refine ⟨hp, ?_⟩
  subst hp
  dsimp [n2_r_pp4] at h1
  dsimp [n2_r_mm4] at h2
  have h1' : B * (p_S + p_S) = two * (C * p_pp) := sub_eq_zero.mp h1
  have h2' : C * (p_S + p_S) = two * (B * p_mm) := sub_eq_zero.mp h2
  have h2p : p_S + p_S = two * p_S := by dsimp [two]; rw [right_distrib, k_one_mul]
  rw [h2p] at h1' h2'
  have h1'' : B * p_S = C * p_pp := by
    apply mul_left_cancel (ne_of_gt two_pos)
    rw [← k_mul_assoc, k_mul_comm two B, k_mul_assoc, h1']
  have h2'' : C * p_S = B * p_mm := by
    apply mul_left_cancel (ne_of_gt two_pos)
    rw [← k_mul_assoc, k_mul_comm two C, k_mul_assoc, h2']
  have hB_ne : B ≠ 0 := by
    intro hB0; subst hB0
    rw [zero_mul] at h1''
    rcases mul_eq_zero_iff.mp h1''.symm with hC0 | hp0
    · subst hC0; rw [k_zero_add] at hBC; exact ne_of_gt hBC rfl
    · exact ne_of_gt hp_pp hp0
  have hC_ne : C ≠ 0 := by
    intro hC0; subst hC0
    rw [zero_mul] at h2''
    rcases mul_eq_zero_iff.mp h2''.symm with hB0 | hp0
    · exact hB_ne hB0
    · exact ne_of_gt hp_mm hp0
  have hBC_ne : B * C ≠ 0 := by
    intro h0; rcases mul_eq_zero_iff.mp h0 with h | h
    · exact hB_ne h
    · exact hC_ne h
  apply mul_left_cancel hBC_ne
  calc (B * C) * (p_S * p_S)
      = (B * p_S) * (C * p_S) := by
        rw [k_mul_assoc B C, ← k_mul_assoc C p_S p_S, k_mul_comm C p_S,
            k_mul_assoc p_S C p_S, ← k_mul_assoc B p_S, k_mul_comm p_S C]
    _ = (C * p_pp) * (B * p_mm) := by rw [h1'', h2'']
    _ = (B * C) * (p_pp * p_mm) := by
        rw [k_mul_comm (C * p_pp) (B * p_mm), k_mul_assoc B p_mm,
            ← k_mul_assoc p_mm C p_pp, k_mul_comm p_mm C,
            k_mul_assoc C p_mm p_pp, k_mul_comm p_mm p_pp, ← k_mul_assoc B C]

/-- Theorem 7: Exact Lamb-shift vanishing on the feasible locus p_S = p_T:
    whenever p_S = p_T, Im <T | L_2'[rho_0] | S> = 0 for every local Lamb shift. -/
theorem n2_coherence_im_zero_when_pS_eq_pT (hL hR p_T p_S : K) (hp : p_S = p_T) :
    n2_coh_im hL hR p_T p_S = 0 := by
  dsimp [n2_coh_im]; rw [hp, sub_self, zero_mul]

/-- Theorem 8: Exact g = 0 feasibility (product thermal state p_T = p_S, p_T^2 = p_pp * p_mm):
    the symmetric diagonal thermal dissipator (a = 0, b = p_pp/(p_pp + p_T), c = p_T/(p_pp + p_T))
    achieves zero population residuals and zero (T, S) coherence simultaneously. -/
theorem n2_g0_exact_feasibility (p_pp p_mm p_T : K)
    (hp_pp : (0 : K) < p_pp) (hp_T : (0 : K) < p_T) (hprod : p_T * p_T = p_pp * p_mm) :
    let denom := p_pp + p_T
    let b := p_pp / denom
    let c := p_T / denom
    (0 : K) ≤ b ∧ (0 : K) ≤ c ∧ b + c = 1 ∧
    n2_r_pp4 (b + b) (c + c) p_pp p_T p_T = 0 ∧
    n2_r_mm4 (b + b) (c + c) p_mm p_T p_T = 0 ∧
    n2_r_T4 0 (b + b) (c + c) p_pp p_mm p_T p_T = 0 ∧
    n2_r_S4 0 (b + b) (c + c) p_pp p_mm p_T p_T = 0 ∧
    n2_coh_re8 b b c c p_pp p_mm p_T p_T = 0 := by
  intro denom b c
  have hden : (0 : K) < denom := add_pos hp_pp hp_T
  have hden_ne : denom ≠ 0 := ne_of_gt hden
  have hb_nn : (0 : K) ≤ b := le_of_lt (div_pos hp_pp hden)
  have hc_nn : (0 : K) ≤ c := le_of_lt (div_pos hp_T hden)
  have hsum : b + c = 1 := by
    show p_pp / denom + p_T / denom = 1
    rw [div_def, div_def, ← right_distrib]
    exact k_mul_inv_cancel denom hden_ne
  have hbp : b * p_T = c * p_pp := by
    show (p_pp / denom) * p_T = (p_T / denom) * p_pp
    rw [div_def, div_def]
    rw [k_mul_assoc, k_mul_comm (kinv denom) p_T, ← k_mul_assoc,
        k_mul_comm p_pp p_T, k_mul_assoc, k_mul_comm p_pp (kinv denom), ← k_mul_assoc]
  have hbm : b * p_mm = c * p_T := by
    apply mul_left_cancel (ne_of_gt hp_pp)
    calc p_pp * (b * p_mm)
        = b * (p_pp * p_mm) := by rw [← k_mul_assoc, k_mul_comm p_pp b, k_mul_assoc]
      _ = b * (p_T * p_T) := by rw [hprod]
      _ = (b * p_T) * p_T := (k_mul_assoc _ _ _).symm
      _ = (c * p_pp) * p_T := by rw [hbp]
      _ = p_pp * (c * p_T) := by rw [k_mul_comm c p_pp, k_mul_assoc]
  have h2x : ∀ x : K, x + x = two * x := by intro x; dsimp [two]; rw [right_distrib, k_one_mul]
  refine ⟨hb_nn, hc_nn, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [n2_r_pp4]
    rw [h2x b, h2x c, h2x p_T]
    apply sub_eq_zero.mpr
    calc (two * b) * (two * p_T)
        = two * (two * (b * p_T)) := by
          rw [k_mul_assoc two b, ← k_mul_assoc b two p_T, k_mul_comm b two, k_mul_assoc two b p_T]
      _ = two * ((two * c) * p_pp) := by rw [hbp, k_mul_assoc two c p_pp]
  · dsimp [n2_r_mm4]
    rw [h2x b, h2x c, h2x p_T]
    apply sub_eq_zero.mpr
    calc (two * c) * (two * p_T)
        = two * (two * (c * p_T)) := by
          rw [k_mul_assoc two c, ← k_mul_assoc c two p_T, k_mul_comm c two, k_mul_assoc two c p_T]
      _ = two * ((two * b) * p_mm) := by rw [← hbm, k_mul_assoc two b p_mm]
  · dsimp [n2_r_T4]
    rw [zero_mul, k_zero_add, h2x b, h2x c, left_distrib_sub, left_distrib_sub]
    rw [k_mul_assoc two c p_pp, k_mul_assoc two c p_T,
        k_mul_assoc two b p_mm, k_mul_assoc two b p_T, ← hbp, hbm]
    rw [sub_def, sub_def]
    rw [k_add_assoc (two * (b * p_T)), ← k_add_assoc (-(two * (c * p_T))),
        neg_add_cancel, k_zero_add, k_add_neg_cancel]
  · dsimp [n2_r_S4]
    rw [zero_mul, k_zero_add, h2x b, h2x c, left_distrib_sub, left_distrib_sub]
    rw [k_mul_assoc two c p_pp, k_mul_assoc two c p_T,
        k_mul_assoc two b p_mm, k_mul_assoc two b p_T, ← hbp, hbm]
    rw [sub_def, sub_def]
    rw [k_add_assoc (two * (b * p_T)), ← k_add_assoc (-(two * (c * p_T))),
        neg_add_cancel, k_zero_add, k_add_neg_cancel]
  · dsimp [n2_coh_re8]
    rw [sub_self, sub_self, zero_mul, zero_mul, sub_self]

/- ============================================================================
   PART II: EXACT 4-CYCLE NON-EQUILIBRIUM REDFIELD POSITIVITY THEOREM (N = 2)
   ============================================================================ -/

/-- Theorem 9: Universal 4-cycle non-equilibrium positivity for N = 2 isotropic XXZ.
    For ANY positive upward rates u1S, uS2 > 0, ANY positive branch weights aT, aS > 0,
    and ANY effective Boltzmann ratios 0 < r_m < r_T < r_p (holding for every
    beta_L, beta_R > 0, every gamma_L, gamma_R > 0, every 0 < g < w0/2, and every
    positive bath spectral shape J(w) > 0), the exact Redfield steady state satisfies
    p_S > p_T strictly. -/
theorem n2_four_cycle_pS_gt_pT (u1S uS2 aT aS r_m r_T r_p : K)
    (hu1 : (0 : K) < u1S) (hu2 : (0 : K) < uS2) (haT : (0 : K) < aT) (haS : (0 : K) < aS)
    (hrm : (0 : K) < r_m) (h1 : r_m < r_T) (h2 : r_T < r_p) :
    let R := (aT * (r_T * r_T) + aS * (r_p * r_m)) / (aT + aS)
    let p_T_rel := (r_T + R) / (1 + r_T)
    let p_S_rel := (u1S * r_p + uS2 * R) / (u1S + uS2 * r_m)
    p_T_rel < p_S_rel := by
  intro R p_T_rel p_S_rel
  have hrT : (0 : K) < r_T := lt_trans hrm h1
  have hrp : (0 : K) < r_p := lt_trans hrT h2
  have ha_pos : (0 : K) < aT + aS := add_pos haT haS
  have hR_pos : (0 : K) < R :=
    div_pos (add_pos (k_mul_pos aT (r_T * r_T) haT (k_mul_pos r_T r_T hrT hrT))
                     (k_mul_pos aS (r_p * r_m) haS (k_mul_pos r_p r_m hrp hrm))) ha_pos
  have hd1 : (0 : K) < 1 + r_T := add_pos k_zero_lt_one hrT
  have hd2 : (0 : K) < u1S + uS2 * r_m := add_pos hu1 (k_mul_pos uS2 r_m hu2 hrm)
  have hR_lt : R < r_p * r_T := by
    have hnum : aT * (r_T * r_T) + aS * (r_p * r_m) < (r_p * r_T) * (aT + aS) := by
      rw [k_left_distrib, k_mul_comm (r_p * r_T) aT, k_mul_comm (r_p * r_T) aS]
      have ht1 : aT * (r_T * r_T) < aT * (r_p * r_T) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2 hrT) haT
      have ht2 : aS * (r_p * r_m) < aS * (r_p * r_T) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 hrp) haS
      exact lt_trans (add_lt_add_right _ ht1) (add_lt_add_left _ ht2)
    have hdiv := mul_lt_mul_of_pos_right hnum (inv_pos ha_pos)
    rw [k_mul_assoc, k_mul_inv_cancel (aT + aS) (ne_of_gt ha_pos), mul_one] at hdiv
    exact hdiv
  have hR_gt : r_m * r_T < R := by
    have hnum : (r_m * r_T) * (aT + aS) < aT * (r_T * r_T) + aS * (r_p * r_m) := by
      rw [k_left_distrib, k_mul_comm (r_m * r_T) aT, k_mul_comm (r_m * r_T) aS]
      have ht1 : aT * (r_m * r_T) < aT * (r_T * r_T) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 hrT) haT
      have ht2 : aS * (r_m * r_T) < aS * (r_p * r_m) := by
        rw [k_mul_comm r_p r_m]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 hrm) haS
      exact lt_trans (add_lt_add_right _ ht1) (add_lt_add_left _ ht2)
    have hdiv := mul_lt_mul_of_pos_right hnum (inv_pos ha_pos)
    rw [k_mul_assoc, k_mul_inv_cancel (aT + aS) (ne_of_gt ha_pos), mul_one] at hdiv
    exact hdiv
  have hcross : (r_T + R) * (u1S + uS2 * r_m) < (u1S * r_p + uS2 * R) * (1 + r_T) := by
    apply sub_pos.mp
    have hid : (u1S * r_p + uS2 * R) * (1 + r_T) - (r_T + R) * (u1S + uS2 * r_m)
        = u1S * ((r_p - r_T) + (r_p * r_T - R))
          + uS2 * ((R - r_m * r_T) + R * (r_T - r_m)) := by
      have hL : (u1S * r_p + uS2 * R) * (1 + r_T)
          = (u1S * r_p + u1S * (r_p * r_T)) + (uS2 * R + uS2 * (R * r_T)) := by
        rw [right_distrib, k_left_distrib, k_left_distrib, mul_one, mul_one,
            k_mul_assoc u1S r_p r_T, k_mul_assoc uS2 R r_T]
      have hR' : (r_T + R) * (u1S + uS2 * r_m)
          = (u1S * r_T + u1S * R) + (uS2 * (r_m * r_T) + uS2 * (R * r_m)) := by
        rw [right_distrib, k_left_distrib, k_left_distrib,
            k_mul_comm r_T u1S, k_mul_comm R u1S,
            ← k_mul_assoc r_T uS2 r_m, k_mul_comm r_T uS2, k_mul_assoc uS2 r_T r_m, k_mul_comm r_T r_m,
            ← k_mul_assoc R uS2 r_m, k_mul_comm R uS2, k_mul_assoc uS2 R r_m]
        rw [k_add_assoc (u1S * r_T), ← k_add_assoc (uS2 * (r_m * r_T)),
            k_add_comm (uS2 * (r_m * r_T)) (u1S * R), k_add_assoc (u1S * R),
            ← k_add_assoc (u1S * r_T)]
      rw [hL, hR']
      have hsub4 : ∀ x1 x2 y1 y2 z1 z2 w1 w2 : K,
          ((x1 + x2) + (y1 + y2)) - ((z1 + z2) + (w1 + w2))
          = ((x1 - z1) + (x2 - z2)) + ((y1 - w1) + (y2 - w2)) := by
        intro x1 x2 y1 y2 z1 z2 w1 w2
        have h2s : ∀ a1 a2 b1 b2 : K, (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) := by
          intro a1 a2 b1 b2; rw [sub_def, sub_def, sub_def, neg_add]
          rw [k_add_assoc a1, ← k_add_assoc a2, k_add_comm a2 (-b1),
              k_add_assoc (-b1), ← k_add_assoc a1]
        rw [h2s, h2s, h2s]
      rw [hsub4]
      rw [← left_distrib_sub u1S r_p r_T, ← left_distrib_sub u1S (r_p * r_T) R, ← k_left_distrib u1S]
      rw [← left_distrib_sub uS2 R (r_m * r_T), ← left_distrib_sub uS2 (R * r_T) (R * r_m),
          ← left_distrib_sub R r_T r_m, ← k_left_distrib uS2]
    rw [hid]
    have t1 : (0 : K) < r_p - r_T := sub_pos.mpr h2
    have t2 : (0 : K) < r_p * r_T - R := sub_pos.mpr hR_lt
    have t3 : (0 : K) < R - r_m * r_T := sub_pos.mpr hR_gt
    have t4 : (0 : K) < R * (r_T - r_m) := k_mul_pos R (r_T - r_m) hR_pos (sub_pos.mpr h1)
    exact add_pos (k_mul_pos u1S _ hu1 (add_pos t1 t2)) (k_mul_pos uS2 _ hu2 (add_pos t3 t4))
  have hinv : (0 : K) < kinv (1 + r_T) * kinv (u1S + uS2 * r_m) :=
    k_mul_pos _ _ (inv_pos hd1) (inv_pos hd2)
  have hfin := mul_lt_mul_of_pos_right hcross hinv
  have hL_eq : ((r_T + R) * (u1S + uS2 * r_m)) * (kinv (1 + r_T) * kinv (u1S + uS2 * r_m)) = p_T_rel := by
    let X := r_T + R; let D1 := 1 + r_T; let D2 := u1S + uS2 * r_m
    show (X * D2) * (kinv D1 * kinv D2) = X * kinv D1
    calc (X * D2) * (kinv D1 * kinv D2)
        = (X * kinv D1) * (D2 * kinv D2) := by
          rw [k_mul_assoc X D2, ← k_mul_assoc D2 (kinv D1) (kinv D2), k_mul_comm D2 (kinv D1),
              k_mul_assoc (kinv D1) D2 (kinv D2), ← k_mul_assoc X (kinv D1)]
      _ = X * kinv D1 := by
          rw [k_mul_inv_cancel D2 (ne_of_gt hd2), mul_one]
  have hR_eq : ((u1S * r_p + uS2 * R) * (1 + r_T)) * (kinv (1 + r_T) * kinv (u1S + uS2 * r_m)) = p_S_rel := by
    let Y := u1S * r_p + uS2 * R; let D1 := 1 + r_T; let D2 := u1S + uS2 * r_m
    show (Y * D1) * (kinv D1 * kinv D2) = Y * kinv D2
    calc (Y * D1) * (kinv D1 * kinv D2)
        = (Y * (D1 * kinv D1)) * kinv D2 := by
          rw [k_mul_assoc Y D1, ← k_mul_assoc D1 (kinv D1) (kinv D2), ← k_mul_assoc Y]
      _ = Y * kinv D2 := by
          rw [k_mul_inv_cancel D1 (ne_of_gt hd1), mul_one]
  rw [hL_eq, hR_eq] at hfin
  exact hfin

/- ============================================================================
   PART III: UNIVERSAL ALL-N (N >= 2) 3-ENTRY ANALYTIC DUAL SDP WITNESS
   ============================================================================ -/

/-- Theorem 10: General weak duality for a 3-site sparse dual witness (y1, y2, y3)
    with |y_i| <= 1 against any nonnegative rates (A, B, C) summing to T_tot:
    if y . r_a >= delta, y . r_b >= delta, y . r_c >= delta, then
    |r_1| + |r_2| + |r_3| >= T_tot * delta. -/
theorem all_n_three_entry_weak_duality
    (A B C T_tot delta y1 y2 y3 ra1 ra2 ra3 rb1 rb2 rb3 rc1 rc2 rc3 : K)
    (hA : (0 : K) ≤ A) (hB : (0 : K) ≤ B) (hC : (0 : K) ≤ C) (hsum : A + B + C = T_tot)
    (hy1a : y1 ≤ 1) (hy1b : -(1 : K) ≤ y1)
    (hy2a : y2 ≤ 1) (hy2b : -(1 : K) ≤ y2)
    (hy3a : y3 ≤ 1) (hy3b : -(1 : K) ≤ y3)
    (hda : delta ≤ y1 * ra1 + y2 * ra2 + y3 * ra3)
    (hdb : delta ≤ y1 * rb1 + y2 * rb2 + y3 * rb3)
    (hdc : delta ≤ y1 * rc1 + y2 * rc2 + y3 * rc3) :
    let r1 := A * ra1 + B * rb1 + C * rc1
    let r2 := A * ra2 + B * rb2 + C * rc2
    let r3 := A * ra3 + B * rb3 + C * rc3
    T_tot * delta ≤ absK r1 + absK r2 + absK r3 := by
  intro r1 r2 r3
  have h1 := mul_le_mul_of_nonneg_left hda hA
  have h2 := mul_le_mul_of_nonneg_left hdb hB
  have h3 := mul_le_mul_of_nonneg_left hdc hC
  have hlow : T_tot * delta ≤
      A * (y1 * ra1 + y2 * ra2 + y3 * ra3)
      + B * (y1 * rb1 + y2 * rb2 + y3 * rb3)
      + C * (y1 * rc1 + y2 * rc2 + y3 * rc3) := by
    rw [← hsum, right_distrib, right_distrib]
    exact add_le_add (add_le_add h1 h2) h3
  have hrearr :
      A * (y1 * ra1 + y2 * ra2 + y3 * ra3)
      + B * (y1 * rb1 + y2 * rb2 + y3 * rb3)
      + C * (y1 * rc1 + y2 * rc2 + y3 * rc3)
      = y1 * r1 + y2 * r2 + y3 * r3 := by
    dsimp [r1, r2, r3]
    repeat rw [k_left_distrib]
    have hmul : ∀ u v w : K, u * (v * w) = v * (u * w) := by
      intro u v w; rw [← k_mul_assoc, k_mul_comm u v, k_mul_assoc]
    rw [hmul A y1 ra1, hmul A y2 ra2, hmul A y3 ra3,
        hmul B y1 rb1, hmul B y2 rb2, hmul B y3 rb3,
        hmul C y1 rc1, hmul C y2 rc2, hmul C y3 rc3]
    have h32 : ∀ p1 p2 p3 q1 q2 q3 : K,
        (p1 + p2 + p3) + (q1 + q2 + q3) = (p1 + q1) + (p2 + q2) + (p3 + q3) := by
      intro p1 p2 p3 q1 q2 q3
      have h22 : ∀ x1 x2 w1 w2 : K, (x1 + x2) + (w1 + w2) = (x1 + w1) + (x2 + w2) := by
        intro x1 x2 w1 w2
        rw [k_add_assoc x1, ← k_add_assoc x2, k_add_comm x2 w1,
            k_add_assoc w1, ← k_add_assoc x1]
      rw [h22 (p1 + p2) p3 (q1 + q2) q3, h22 p1 p2 q1 q2]
    have h32_all : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : K,
        (a1 + a2 + a3) + (b1 + b2 + b3) + (c1 + c2 + c3)
        = (a1 + b1 + c1) + (a2 + b2 + c2) + (a3 + b3 + c3) := by
      intro a1 a2 a3 b1 b2 b3 c1 c2 c3
      rw [h32 a1 a2 a3 b1 b2 b3, h32 (a1 + b1) (a2 + b2) (a3 + b3) c1 c2 c3]
    exact h32_all _ _ _ _ _ _ _ _ _
  rw [hrearr] at hlow
  have hup : y1 * r1 + y2 * r2 + y3 * r3 ≤ absK r1 + absK r2 + absK r3 :=
    add_le_add (add_le_add (mul_le_absK_of_abs_le_one hy1a hy1b)
                           (mul_le_absK_of_abs_le_one hy2a hy2b))
               (mul_le_absK_of_abs_le_one hy3a hy3b)
  exact k_le_trans _ _ _ hlow hup

/-- Theorem 11: Explicit 3-entry analytic dual witness construction for arbitrary N >= 2.
    When the ferromagnetic-sector determinant pbar1 * pbarNm1 > pFp * pFm and the
    1-magnon dephasing entry ra3 > 0, there exists an explicit 3-entry witness
    (y1, y2, y3) in [-1, 1]^3 with strictly positive dual margin delta > 0 on all
    three channels (dephasing a, pumping b, decay c). -/
theorem all_n_three_entry_witness_exists
    (pFp pFm pbar1 pbarNm1 ra3 rb3 rc3 : K)
    (hpFp : (0 : K) < pFp) (hpFm : (0 : K) < pFm) (hp1 : (0 : K) < pbar1) (hpN : (0 : K) < pbarNm1)
    (hdet : pFp * pFm < pbar1 * pbarNm1) (hra3 : (0 : K) < ra3) :
    ∃ y1 y2 y3 delta : K,
      (0 : K) < delta ∧
      y1 ≤ 1 ∧ -(1 : K) ≤ y1 ∧
      y2 ≤ 1 ∧ -(1 : K) ≤ y2 ∧
      y3 ≤ 1 ∧ -(1 : K) ≤ y3 ∧
      delta ≤ y1 * 0 + y2 * 0 + y3 * ra3 ∧
      delta ≤ y1 * pbar1 + y2 * (-pFm) + y3 * rb3 ∧
      delta ≤ y1 * (-pFp) + y2 * pbarNm1 + y3 * rc3 := by
  let t1 := pFp / pbarNm1
  let t2 := pbar1 / pFm
  have ht1_pos : (0 : K) < t1 := div_pos hpFp hpN
  have ht2_pos : (0 : K) < t2 := div_pos hp1 hpFm
  have ht1_lt_t2 : t1 < t2 := by
    have hinv : (0 : K) < kinv pbarNm1 * kinv pFm := k_mul_pos _ _ (inv_pos hpN) (inv_pos hpFm)
    have h := mul_lt_mul_of_pos_right hdet hinv
    have hL : (pFp * pFm) * (kinv pbarNm1 * kinv pFm) = t1 := by
      show (pFp * pFm) * (kinv pbarNm1 * kinv pFm) = pFp * kinv pbarNm1
      rw [k_mul_assoc pFp pFm, ← k_mul_assoc pFm (kinv pbarNm1) (kinv pFm),
          k_mul_comm pFm (kinv pbarNm1), k_mul_assoc (kinv pbarNm1) pFm (kinv pFm)]
      rw [k_mul_inv_cancel pFm (ne_of_gt hpFm), mul_one]
    have hR : (pbar1 * pbarNm1) * (kinv pbarNm1 * kinv pFm) = t2 := by
      show (pbar1 * pbarNm1) * (kinv pbarNm1 * kinv pFm) = pbar1 * kinv pFm
      rw [k_mul_assoc pbar1 pbarNm1, ← k_mul_assoc pbarNm1 (kinv pbarNm1) (kinv pFm)]
      rw [k_mul_inv_cancel pbarNm1 (ne_of_gt hpN), k_one_mul]
    rw [hL, hR] at h; exact h
  let t := (t1 + t2) / two
  have ht_pos : (0 : K) < t := div_pos (add_pos ht1_pos ht2_pos) two_pos
  have ht_gt_t1 : t1 < t := by
    have h := add_lt_add_left t1 ht1_lt_t2
    have h2t1 : t1 + t1 = two * t1 := by dsimp [two]; rw [right_distrib, k_one_mul]
    rw [h2t1] at h
    have hd := mul_lt_mul_of_pos_right h (inv_pos two_pos)
    
    rw [k_mul_comm two t1, k_mul_assoc, k_mul_inv_cancel two (ne_of_gt two_pos), mul_one] at hd
    exact hd
  have ht_lt_t2 : t < t2 := by
    have h := add_lt_add_right t2 ht1_lt_t2
    have h2t2 : t2 + t2 = two * t2 := by dsimp [two]; rw [right_distrib, k_one_mul]
    rw [h2t2] at h
    have hd := mul_lt_mul_of_pos_right h (inv_pos two_pos)
    
    rw [k_mul_comm two t2, k_mul_assoc, k_mul_inv_cancel two (ne_of_gt two_pos), mul_one] at hd
    exact hd
  let s := (1 : K) + t
  have hs_pos : (0 : K) < s := add_pos k_zero_lt_one ht_pos
  let y1 := (1 : K) / s
  let y2 := t / s
  have hy1_pos : (0 : K) < y1 := div_pos k_zero_lt_one hs_pos
  have hy2_pos : (0 : K) < y2 := div_pos ht_pos hs_pos
  have hy1_le : y1 ≤ 1 := by
    have h : (1 : K) ≤ s := by
      have := k_add_le_add_left 0 t 1 (le_of_lt ht_pos); rw [add_zero] at this; exact this
    have hd := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hs_pos))
    rw [k_mul_inv_cancel s (ne_of_gt hs_pos)] at hd; exact hd
  have hy2_le : y2 ≤ 1 := by
    have h : t ≤ s := by
      have := add_le_add_right t (le_of_lt k_zero_lt_one); rw [k_zero_add] at this; exact this
    have hd := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hs_pos))
    rw [k_mul_inv_cancel s (ne_of_gt hs_pos)] at hd; exact hd
  have hneg1_le0 : -(1 : K) ≤ (0 : K) := by
    have := neg_le_neg (le_of_lt (k_zero_lt_one (K := K))); rw [neg_zero] at this; exact this
  let mb := y1 * pbar1 + y2 * (-pFm)
  let mc := y1 * (-pFp) + y2 * pbarNm1
  have hmb_pos : (0 : K) < mb := by
    have h1 : t * pFm < pbar1 := by
      have := mul_lt_mul_of_pos_right ht_lt_t2 hpFm
      rwa [div_mul_cancel (ne_of_gt hpFm)] at this
    have h2 : (0 : K) < (pbar1 - t * pFm) / s := div_pos (sub_pos.mpr h1) hs_pos
    have heq : (pbar1 - t * pFm) / s = mb := by
      show (pbar1 - t * pFm) * kinv s = (1 * kinv s) * pbar1 + (t * kinv s) * (-pFm)
      rw [sub_def, right_distrib, k_one_mul, k_mul_comm pbar1 (kinv s), neg_mul, mul_neg,
          k_mul_assoc t pFm (kinv s), k_mul_comm pFm (kinv s), ← k_mul_assoc t (kinv s) pFm]
    rwa [heq] at h2
  have hmc_pos : (0 : K) < mc := by
    have h1 : pFp < t * pbarNm1 := by
      have := mul_lt_mul_of_pos_right ht_gt_t1 hpN
      rwa [div_mul_cancel (ne_of_gt hpN)] at this
    have h2 : (0 : K) < (t * pbarNm1 - pFp) / s := div_pos (sub_pos.mpr h1) hs_pos
    have heq : (t * pbarNm1 - pFp) / s = mc := by
      show (t * pbarNm1 - pFp) * kinv s = (1 * kinv s) * (-pFp) + (t * kinv s) * pbarNm1
      rw [sub_def, right_distrib, k_one_mul, k_mul_comm (-pFp) (kinv s),
          k_mul_assoc t pbarNm1 (kinv s), k_mul_comm pbarNm1 (kinv s),
          ← k_mul_assoc t (kinv s) pbarNm1, k_add_comm]
    rwa [heq] at h2
  let m := @ite K (mb ≤ mc) (Classical.propDecidable _) mb mc
  have hm_pos : (0 : K) < m := by dsimp [m]; split <;> assumption
  have hm_le_mb : m ≤ mb := by
    dsimp [m]; split
    · exact k_le_refl mb
    · rename_i h; rcases k_le_total mb mc with h1 | h1; exact absurd h1 h; exact h1
  have hm_le_mc : m ≤ mc := by
    dsimp [m]; split
    · assumption
    · exact k_le_refl mc
  let D := (1 : K) + absK rb3 + absK rc3 + two * m
  have hD_pos : (0 : K) < D :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg k_zero_lt_one (absK_nonneg rb3))
                                 (absK_nonneg rc3))
      (le_of_lt (k_mul_pos two m two_pos hm_pos))
  let y3 := m / (two * D)
  have h2D_pos : (0 : K) < two * D := k_mul_pos two D two_pos hD_pos
  have hy3_pos : (0 : K) < y3 := div_pos hm_pos h2D_pos
  have hy3_le : y3 ≤ 1 := by
    have hm_le_2D : m ≤ two * D := by
      have h1 : two * m ≤ D := by
        dsimp [D]
        have hpos : (0 : K) ≤ 1 + absK rb3 + absK rc3 :=
          add_nonneg (add_nonneg (le_of_lt k_zero_lt_one) (absK_nonneg rb3)) (absK_nonneg rc3)
        have := add_le_add_right (two * m) hpos; rwa [k_zero_add] at this
      have h2 : m ≤ two * m := by
        dsimp [two]; rw [right_distrib, k_one_mul]
        have := k_add_le_add_left 0 m m (le_of_lt hm_pos); rwa [add_zero] at this
      have h3 : D ≤ two * D := by
        dsimp [two]; rw [right_distrib, k_one_mul]
        have := k_add_le_add_left 0 D D (le_of_lt hD_pos); rwa [add_zero] at this
      exact k_le_trans _ (two * m) _ h2 (k_le_trans _ D _ h1 h3)
    have hd := mul_le_mul_of_nonneg_right hm_le_2D (le_of_lt (inv_pos h2D_pos))
    rwa [k_mul_inv_cancel (two * D) (ne_of_gt h2D_pos)] at hd
  have hy3_D : y3 * D = m / two := by
    show (m * kinv (two * D)) * D = m * kinv two
    apply mul_left_cancel (ne_of_gt h2D_pos)
    have hL : (two * D) * ((m * kinv (two * D)) * D) = m * D := by
      rw [k_mul_comm (two * D), k_mul_assoc (m * kinv (two * D)) D (two * D),
          k_mul_comm D (two * D), ← k_mul_assoc (m * kinv (two * D)) (two * D) D,
          k_mul_assoc m (kinv (two * D)) (two * D), k_mul_comm (kinv (two * D)) (two * D)]
      rw [k_mul_inv_cancel (two * D) (ne_of_gt h2D_pos), mul_one]
    have hR : (two * D) * (m * kinv two) = m * D := by
      rw [k_mul_comm (two * D) (m * kinv two), k_mul_assoc m (kinv two) (two * D),
          ← k_mul_assoc (kinv two) two D, k_mul_comm (kinv two) two]
      rw [k_mul_inv_cancel two (ne_of_gt two_pos), k_one_mul]
    rw [hL, hR]
  have hy3_rb : y3 * absK rb3 ≤ m / two := by
    have hrb_le_D : absK rb3 ≤ D := by
      dsimp [D]
      have h1 : absK rb3 ≤ 1 + absK rb3 := by
        have := add_le_add_right (absK rb3) (le_of_lt k_zero_lt_one); rwa [k_zero_add] at this
      have h2 : (0 : K) ≤ absK rc3 + two * m :=
        add_nonneg (absK_nonneg rc3) (le_of_lt (k_mul_pos two m two_pos hm_pos))
      have h3 : (1 + absK rb3) + 0 ≤ (1 + absK rb3) + (absK rc3 + two * m) :=
        k_add_le_add_left 0 (absK rc3 + two * m) (1 + absK rb3) h2
      rw [add_zero, ← k_add_assoc] at h3
      exact k_le_trans _ _ _ h1 h3
    have h1 := mul_le_mul_of_nonneg_left hrb_le_D (le_of_lt hy3_pos)
    rwa [hy3_D] at h1
  have hy3_rc : y3 * absK rc3 ≤ m / two := by
    have hrc_le_D : absK rc3 ≤ D := by
      dsimp [D]
      have h1 : (0 : K) ≤ 1 + absK rb3 := add_nonneg (le_of_lt k_zero_lt_one) (absK_nonneg rb3)
      have h2 : absK rc3 ≤ (1 + absK rb3) + absK rc3 := by
        have := add_le_add_right (absK rc3) h1; rwa [k_zero_add] at this
      have h3 : ((1 + absK rb3) + absK rc3) + 0 ≤ ((1 + absK rb3) + absK rc3) + two * m :=
        k_add_le_add_left 0 (two * m) ((1 + absK rb3) + absK rc3)
          (le_of_lt (k_mul_pos two m two_pos hm_pos))
      rw [add_zero] at h3
      exact k_le_trans _ _ _ h2 h3
    have h1 := mul_le_mul_of_nonneg_left hrc_le_D (le_of_lt hy3_pos)
    rwa [hy3_D] at h1
  let ma := y3 * ra3
  let m2 := m / two
  have hma_pos : (0 : K) < ma := k_mul_pos y3 ra3 hy3_pos hra3
  have hm2_pos : (0 : K) < m2 := div_pos hm_pos two_pos
  let delta := @ite K (ma ≤ m2) (Classical.propDecidable _) ma m2
  have hdelta_pos : (0 : K) < delta := by dsimp [delta]; split <;> assumption
  have hdelta_le_ma : delta ≤ ma := by
    dsimp [delta]; split
    · exact k_le_refl ma
    · rename_i h; rcases k_le_total ma m2 with h1 | h1; exact absurd h1 h; exact h1
  have hdelta_le_m2 : delta ≤ m2 := by
    dsimp [delta]; split
    · assumption
    · exact k_le_refl m2
  have hm_eq : m2 + m2 = m := by
    show m * kinv two + m * kinv two = m
    rw [← right_distrib]
    have h2m : m + m = m * two := by dsimp [two]; rw [k_left_distrib, mul_one]
    rw [h2m, k_mul_assoc]; 
    rw [k_mul_inv_cancel two (ne_of_gt two_pos), mul_one]
  refine ⟨y1, y2, y3, delta, hdelta_pos,
    hy1_le, k_le_trans _ 0 _ hneg1_le0 (le_of_lt hy1_pos),
    hy2_le, k_le_trans _ 0 _ hneg1_le0 (le_of_lt hy2_pos),
    hy3_le, k_le_trans _ 0 _ hneg1_le0 (le_of_lt hy3_pos), ?_, ?_, ?_⟩
  · rw [mul_zero, mul_zero, k_zero_add, k_zero_add]; exact hdelta_le_ma
  · have hstep : m2 ≤ mb + y3 * rb3 := by
      have hneg : -(y3 * rb3) ≤ m2 := by
        have h1 : -rb3 ≤ absK rb3 := neg_le_absK rb3
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hy3_pos)
        rw [mul_neg] at h2
        exact k_le_trans _ _ _ h2 hy3_rb
      have hsum_le : m2 + -(y3 * rb3) ≤ mb :=
        k_le_trans _ (m2 + m2) _ (k_add_le_add_left _ _ m2 hneg) (hm_eq ▸ hm_le_mb)
      have hadd := add_le_add_right (y3 * rb3) hsum_le
      rw [k_add_assoc, neg_add_cancel, add_zero] at hadd
      exact hadd
    exact k_le_trans _ m2 _ hdelta_le_m2 hstep
  · have hstep : m2 ≤ mc + y3 * rc3 := by
      have hneg : -(y3 * rc3) ≤ m2 := by
        have h1 : -rc3 ≤ absK rc3 := neg_le_absK rc3
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hy3_pos)
        rw [mul_neg] at h2
        exact k_le_trans _ _ _ h2 hy3_rc
      have hsum_le : m2 + -(y3 * rc3) ≤ mc :=
        k_le_trans _ (m2 + m2) _ (k_add_le_add_left _ _ m2 hneg) (hm_eq ▸ hm_le_mc)
      have hadd := add_le_add_right (y3 * rc3) hsum_le
      rw [k_add_assoc, neg_add_cancel, add_zero] at hadd
      exact hadd
    exact k_le_trans _ m2 _ hdelta_le_m2 hstep

/-- Theorem 12: All-N thermal equilibrium weighted-average strict inequality.
    For any finite weighted average sum_{i=0}^{n+1} w_i x_i (N = n + 2 >= 2)
    with w_i > 0, sum w_i = 1, x_i >= 1 for all i, and x_{n+1} > 1,
    we have (sum w_i x_i)^2 > 1 strictly (certifying pbar^(1) * pbar^(N-1) > p_{F_+} * p_{F_-}
    for every N >= 2, beta > 0, g > 0). -/
def sumFin : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem all_n_equilibrium_det_sq_gt_one (n : Nat) (w x : Fin (n + 2) → K)
    (hw : ∀ i, (0 : K) < w i) (hsum : sumFin (n + 2) w = 1)
    (hxl : (1 : K) < x (Fin.last (n + 1)))
    (hx_all : ∀ i, (1 : K) ≤ x i) :
    let S := sumFin (n + 2) (fun i => w i * x i)
    (1 : K) < S * S := by
  intro S
  have hle_prefix : ∀ (k : Nat) (wk xk : Fin k → K),
      (∀ i, (0 : K) < wk i) → (∀ i, (1 : K) ≤ xk i) →
      sumFin k wk ≤ sumFin k (fun i => wk i * xk i) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact k_le_refl 0
    | succ m ih =>
      intro wk xk hwk hxk
      dsimp [sumFin]
      have hprev := ih (fun i => wk i.castSucc) (fun i => xk i.castSucc)
                       (fun i => hwk i.castSucc) (fun i => hxk i.castSucc)
      have hlast : wk (Fin.last m) ≤ wk (Fin.last m) * xk (Fin.last m) := by
        have := mul_le_mul_of_nonneg_left (hxk (Fin.last m)) (le_of_lt (hwk (Fin.last m)))
        rwa [mul_one] at this
      exact add_le_add hprev hlast
  have hS : (1 : K) < S := by
    dsimp [S, sumFin]
    have hprev := hle_prefix (n + 1) (fun i => w i.castSucc) (fun i => x i.castSucc)
                             (fun i => hw i.castSucc) (fun i => hx_all i.castSucc)
    have hlast : w (Fin.last (n + 1)) < w (Fin.last (n + 1)) * x (Fin.last (n + 1)) := by
      have := mul_lt_mul_of_pos_left hxl (hw (Fin.last (n + 1)))
      rwa [mul_one] at this
    have hcomb : sumFin (n + 1) (fun i => w i.castSucc) + w (Fin.last (n + 1))
        < sumFin (n + 1) (fun i => w i.castSucc * x i.castSucc)
          + w (Fin.last (n + 1)) * x (Fin.last (n + 1)) :=
      lt_of_le_of_lt (add_le_add_right _ hprev) (add_lt_add_left _ hlast)
    have hsum' : sumFin (n + 1) (fun i => w i.castSucc) + w (Fin.last (n + 1)) = 1 := hsum
    rwa [hsum'] at hcomb
  have hS_pos : (0 : K) < S := lt_trans k_zero_lt_one hS
  have h1 := mul_lt_mul_of_pos_left hS hS_pos
  rw [mul_one] at h1
  exact lt_trans hS h1

end FieldBasics

end SO2Lindblad

#print axioms SO2Lindblad.n2_trace_preservation
#print axioms SO2Lindblad.n2_rT_sub_rS_identity
#print axioms SO2Lindblad.n2_two_entry_dual_witness
#print axioms SO2Lindblad.n2_coherence_frobenius_lower_bound
#print axioms SO2Lindblad.n2_pop_feasible_iff
#print axioms SO2Lindblad.n2_ergodic_feasible_necessity
#print axioms SO2Lindblad.n2_coherence_im_zero_when_pS_eq_pT
#print axioms SO2Lindblad.n2_g0_exact_feasibility
#print axioms SO2Lindblad.n2_four_cycle_pS_gt_pT
#print axioms SO2Lindblad.all_n_three_entry_weak_duality
#print axioms SO2Lindblad.all_n_three_entry_witness_exists
#print axioms SO2Lindblad.all_n_equilibrium_det_sq_gt_one
