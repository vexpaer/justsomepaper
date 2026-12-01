import AlanaziPart1.Basic
import AlanaziPart1.Transfer

namespace AlanaziPart1

/-!
# Euler's Recurrence, Monotonicity, and `p(m) = ∑ p_{>=2}(m - c)`

This file establishes three foundational results for `partGe2Count` (`p_{>=2}`) and `partCount` (`p`):
1. `partCount_eq_sum_p2`: `partCount m = sum0To m (fun c => partGe2Count (m - c))`.
2. `p2_mono`: `partGe2Count k ≤ partGe2Count (k + 1)` for all `k ≥ 1`.
3. `p2_euler_recurrence`: `m * partGe2Count m = sum1To m (fun d => sigGe2 d * partGe2Count (m - d))`,
   where `sigGe2 d = ∑_{j=2}^d (if j ∣ d then j else 0)` satisfies `d ≤ sigGe2 d ≤ d * d` (for `d ≥ 2`).
4. A verified dynamic-programming evaluator `p2Array` matching `partGe2Count` on `0..N`.
-/

/-- Finite sum `f 0 + f 1 + ... + f n`. -/
def sum0To : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => sum0To n f + f (n + 1)

theorem sum0To_eq_f0_add_sum1To (n : Nat) (f : Nat → Nat) :
    sum0To n f = f 0 + sum1To n f := by
  induction n with
  | zero => simp [sum0To, sum1To]
  | succ k ih =>
    simp only [sum0To, sum1To]
    omega

theorem sum1To_le_sum1To {n : Nat} {f g : Nat → Nat}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) :
    sum1To n f ≤ sum1To n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sum1To]
    have h1 := ih (fun j h1 h2 => h j h1 (Nat.le_succ_of_le h2))
    have h2 := h (k + 1) (Nat.succ_pos k) (Nat.le_refl _)
    omega

theorem sum1To_add (n : Nat) (f g : Nat → Nat) :
    sum1To n (fun k => f k + g k) = sum1To n f + sum1To n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum1To]
    omega

theorem sum1To_mul_left (c n : Nat) (f : Nat → Nat) :
    c * sum1To n f = sum1To n (fun k => c * f k) := by
  induction n with
  | zero => simp [sum1To]
  | succ k ih =>
    simp only [sum1To, Nat.mul_add, ih]

theorem sum1To_zero (n : Nat) : sum1To n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sum1To, ih]

theorem sum1To_swap (a b : Nat) (f : Nat → Nat → Nat) :
    sum1To a (fun i => sum1To b (fun j => f i j)) =
    sum1To b (fun j => sum1To a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sum1To]
    symm
    exact sum1To_zero b
  | succ k ih =>
    simp only [sum1To]
    rw [ih, ← sum1To_add]

theorem sum0To_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ k, k ≤ n → f k = g k) :
    sum0To n f = sum0To n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sum0To]
    rw [ih (fun j hj => h j (Nat.le_succ_of_le hj)), h (k + 1) (Nat.le_refl _)]

/-! ### Section 1: `partCount m = ∑_{c=0}^m partGe2Count (m - c)` -/

theorem listSum_replicate_one (c : Nat) : listSum (List.replicate c 1) = c := by
  induction c with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, listSum_cons, ih]; omega

theorem isWeaklyDec_replicate (c x : Nat) : isWeaklyDec (List.replicate c x) = true := by
  cases c with
  | zero => rfl
  | succ k =>
    simp only [List.replicate_succ, isWeaklyDec]
    induction k with
    | zero => rfl
    | succ k' ih => simp [List.replicate_succ, isWeaklyDecLe, ih]

theorem allGe_replicate_one (c : Nat) : allGe 1 (List.replicate c 1) = true := by
  rw [allGe_iff]
  intro x hx
  have := List.eq_of_mem_replicate hx
  omega

theorem isWeaklyDec_split_ones :
    ∀ l : List Nat, isWeaklyDec l = true → allGe 1 l = true →
      l = l.filter (fun x => decide (2 ≤ x)) ++ List.replicate (l.filter (fun x => decide (x = 1))).length 1 := by
  intro l hdec hge1
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx1 : 1 ≤ x := allGe_iff.mp hge1 x List.mem_cons_self
    have hxs_dec : isWeaklyDec xs = true := isWeaklyDec_of_isWeaklyDecLe hdec
    have hxs_ge1 : allGe 1 xs = true := allGe_iff.mpr (fun y hy => allGe_iff.mp hge1 y (List.mem_cons_of_mem x hy))
    have ih' := ih hxs_dec hxs_ge1
    by_cases hx2 : 2 ≤ x
    · have hne1 : x ≠ 1 := by omega
      simp [hx2, hne1]
      exact ih'
    · have hx_eq1 : x = 1 := by omega
      subst hx_eq1
      have hall1 : ∀ y ∈ xs, y = 1 := by
        intro y hy
        have h1 := isWeaklyDecLe_mem hdec y hy
        have h2 := allGe_iff.mp hxs_ge1 y hy
        omega
      have hf2 : xs.filter (fun z => decide (2 ≤ z)) = [] := by
        have : ∀ ys : List Nat, (∀ y ∈ ys, y = 1) → ys.filter (fun z => decide (2 ≤ z)) = [] := by
          intro ys; induction ys with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hyall
            have hy := hyall y List.mem_cons_self
            have hy2 : ¬ (2 ≤ y) := by omega
            simp [hy2, ihy (fun z hz => hyall z (List.mem_cons_of_mem y hz))]
        exact this xs hall1
      have hf1 : (xs.filter (fun z => decide (z = 1))).length = xs.length := by
        have : ∀ ys : List Nat, (∀ y ∈ ys, y = 1) → (ys.filter (fun z => decide (z = 1))).length = ys.length := by
          intro ys; induction ys with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hyall
            have hy := hyall y List.mem_cons_self
            simp [hy, ihy (fun z hz => hyall z (List.mem_cons_of_mem y hz))]
        exact this xs hall1
      have hxs_rep : xs = List.replicate xs.length 1 := by
        have : ∀ ys : List Nat, (∀ y ∈ ys, y = 1) → ys = List.replicate ys.length 1 := by
          intro ys; induction ys with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro hyall
            have hy := hyall y List.mem_cons_self
            rw [hy, List.length_cons, List.replicate_succ]
            congr 1
            exact ihy (fun z hz => hyall z (List.mem_cons_of_mem y hz))
        exact this xs hall1
      simp [hf2, hf1, List.replicate_succ]
      exact hxs_rep

theorem filter_ge2_append_replicate_one (pi : List Nat) (c : Nat) (hge2 : allGe 2 pi = true) :
    (pi ++ List.replicate c 1).filter (fun x => decide (2 ≤ x)) = pi := by
  rw [List.filter_append]
  have h1 : pi.filter (fun x => decide (2 ≤ x)) = pi := by
    induction pi with
    | nil => rfl
    | cons x xs ih =>
      have hx := allGe_iff.mp hge2 x List.mem_cons_self
      have hxs := allGe_iff.mpr (fun y hy => allGe_iff.mp hge2 y (List.mem_cons_of_mem x hy))
      simp [hx, ih hxs]
  have h2 : (List.replicate c 1).filter (fun x => decide (2 ≤ x)) = [] := by
    induction c with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ]
  rw [h1, h2, List.append_nil]

theorem filter_eq1_append_replicate_one (pi : List Nat) (c : Nat) (hge2 : allGe 2 pi = true) :
    ((pi ++ List.replicate c 1).filter (fun x => decide (x = 1))).length = c := by
  rw [List.filter_append, List.length_append]
  have h1 : pi.filter (fun x => decide (x = 1)) = [] := by
    induction pi with
    | nil => rfl
    | cons x xs ih =>
      have hx := allGe_iff.mp hge2 x List.mem_cons_self
      have hne : x ≠ 1 := by omega
      have hxs := allGe_iff.mpr (fun y hy => allGe_iff.mp hge2 y (List.mem_cons_of_mem x hy))
      simp [hne, ih hxs]
  have h2 : ((List.replicate c 1).filter (fun x => decide (x = 1))).length = c := by
    induction c with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ]
  rw [h1, List.length_nil, Nat.zero_add, h2]

/-- Filter-partitioning exact equality for `0..K`. -/
theorem length_eq_sum0To_filter {α : Type} (L : List α) (f : α → Nat) (K : Nat)
    (hb : ∀ x ∈ L, f x ≤ K) :
    L.length = sum0To K (fun c => (L.filter (fun x => decide (f x = c))).length) := by
  induction L with
  | nil =>
    simp only [List.length_nil]
    symm
    have : ∀ n, sum0To n (fun _ => 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ihk => simp [sum0To, ihk]
    exact this K
  | cons a as ih =>
    have ha := hb a List.mem_cons_self
    have ih' := ih (fun x hx => hb x (List.mem_cons_of_mem a hx))
    have hstep : ∀ n, sum0To n (fun c => ((a :: as).filter (fun x => decide (f x = c))).length) =
        sum0To n (fun c => (as.filter (fun x => decide (f x = c))).length) +
        (if f a ≤ n then 1 else 0) := by
      intro n
      induction n with
      | zero =>
        simp only [sum0To]
        by_cases h0 : f a = 0
        · simp [h0]
        · have hle : ¬ (f a ≤ 0) := by omega
          simp [h0, hle]
      | succ n' ihn =>
        simp only [sum0To]
        rw [ihn]
        by_cases hfa : f a = n' + 1
        · have hflt : ((a :: as).filter (fun x => decide (f x = n' + 1))).length =
              (as.filter (fun x => decide (f x = n' + 1))).length + 1 := by simp [hfa]
          rw [hflt]; split <;> split <;> omega
        · have hflt : ((a :: as).filter (fun x => decide (f x = n' + 1))).length =
              (as.filter (fun x => decide (f x = n' + 1))).length := by simp [hfa]
          rw [hflt]; split <;> split <;> omega
    rw [hstep K]
    simp [ha, ih']

theorem partCount_eq_sum_p2 (m : Nat) :
    partCount m = sum0To m (fun c => partGe2Count (m - c)) := by
  unfold partCount
  let L := enumPartitions m
  let countOnes : List Nat → Nat := fun l => (l.filter (fun x => decide (x = 1))).length
  have hbound : ∀ l ∈ L, countOnes l ≤ m := by
    intro l hl
    rw [mem_enumPartitions] at hl
    simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hle : ∀ xs : List Nat, (xs.filter (fun x => decide (x = 1))).length ≤ listSum xs := by
      intro xs; induction xs with
      | nil => simp [listSum]
      | cons x rest ih =>
        by_cases hx : x = 1
        · subst hx; simp [listSum_cons]; omega
        · simp [hx, listSum_cons]; omega
    have := hle l
    dsimp only [countOnes]; omega
  rw [length_eq_sum0To_filter L countOnes m hbound]
  apply sum0To_congr
  intro c hc
  let Lc := L.filter (fun l => decide (countOnes l = c))
  unfold partGe2Count
  have hle1 : Lc.length ≤ (enumPartitionsGe2 (m - c)).length := by
    apply length_le_of_inj Lc (enumPartitionsGe2 (m - c)) (fun l => l.filter (fun x => decide (2 ≤ x)))
    · exact (nodup_enumPartitions m).filter _
    · intro l hl
      have ⟨hlL, hlc⟩ := mem_filter_iff.mp hl
      simp only [decide_eq_true_eq] at hlc
      rw [mem_enumPartitions] at hlL
      simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at hlL
      rcases hlL with ⟨⟨hdec, hge1⟩, hsum⟩
      have hsplit := isWeaklyDec_split_ones l hdec hge1
      have hsum_split : listSum (l.filter (fun x => decide (2 ≤ x))) + c = m := by
        have h1 := congrArg listSum hsplit
        dsimp only [countOnes] at hlc
        rw [listSum_append, listSum_replicate_one, hlc] at h1
        omega
      rw [mem_enumPartitionsGe2]
      simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨isWeaklyDec_filter hdec, allGe_iff.mpr ?_⟩, by omega⟩
      intro x hx
      have := (mem_filter_iff.mp hx).2
      simp only [decide_eq_true_eq] at this
      exact this
    · intro l₁ hl₁ l₂ hl₂ heq
      have ⟨hl₁L, hlc₁⟩ := mem_filter_iff.mp hl₁
      have ⟨hl₂L, hlc₂⟩ := mem_filter_iff.mp hl₂
      simp only [decide_eq_true_eq] at hlc₁ hlc₂
      rw [mem_enumPartitions] at hl₁L hl₂L
      simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at hl₁L hl₂L
      have hs1 := isWeaklyDec_split_ones l₁ hl₁L.1.1 hl₁L.1.2
      have hs2 := isWeaklyDec_split_ones l₂ hl₂L.1.1 hl₂L.1.2
      dsimp only [countOnes] at hlc₁ hlc₂
      rw [hs1, hs2, heq, hlc₁, hlc₂]
  have hle2 : (enumPartitionsGe2 (m - c)).length ≤ Lc.length := by
    apply length_le_of_inj (enumPartitionsGe2 (m - c)) Lc (fun pi => pi ++ List.replicate c 1)
    · exact nodup_enumPartitionsGe2 (m - c)
    · intro pi hpi
      rw [mem_enumPartitionsGe2] at hpi
      simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hpi
      rcases hpi with ⟨⟨hdec, hge2⟩, hsum⟩
      rw [mem_filter_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_enumPartitions]
        simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨isWeaklyDec_append hdec (isWeaklyDec_replicate c 1) ?_, ?_⟩, ?_⟩
        · intro a ha b hb
          have hb1 := List.eq_of_mem_replicate hb
          have ha2 := allGe_iff.mp hge2 a ha
          omega
        · rw [allGe_append]
          refine ⟨allGe_iff.mpr (fun x hx => by have := allGe_iff.mp hge2 x hx; omega),
                  allGe_replicate_one c⟩
        · rw [listSum_append, listSum_replicate_one]; omega
      · simp only [decide_eq_true_eq, countOnes]
        exact filter_eq1_append_replicate_one pi c hge2
    · intro pi₁ hpi₁ pi₂ hpi₂ heq
      rw [mem_enumPartitionsGe2] at hpi₁ hpi₂
      simp only [isPartitionGe2, Bool.and_eq_true] at hpi₁ hpi₂
      have h1 := filter_ge2_append_replicate_one pi₁ c hpi₁.1.2
      have h2 := filter_ge2_append_replicate_one pi₂ c hpi₂.1.2
      rw [← h1, ← h2, heq]
  exact Nat.le_antisymm hle1 hle2

/-! ### Section 2: Monotonicity `p_{>=2}(k) ≤ p_{>=2}(k + 1)` for `k ≥ 1` -/

def incHead : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: xs

theorem p2_mono (k : Nat) (hk : 1 ≤ k) : partGe2Count k ≤ partGe2Count (k + 1) := by
  unfold partGe2Count
  apply length_le_of_inj (enumPartitionsGe2 k) (enumPartitionsGe2 (k + 1)) incHead
  · exact nodup_enumPartitionsGe2 k
  · intro l hl
    rw [mem_enumPartitionsGe2] at hl
    simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hdec, hge2⟩, hsum⟩
    cases l with
    | nil => simp [listSum] at hsum; omega
    | cons x xs =>
      rw [mem_enumPartitionsGe2]
      simp only [incHead, isPartitionGe2, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · cases xs with
        | nil => rfl
        | cons y ys =>
          simp only [isWeaklyDec, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec ⊢
          exact ⟨by omega, hdec.2⟩
      · simp only [allGe, Bool.and_eq_true, decide_eq_true_eq] at hge2 ⊢
        exact ⟨by omega, hge2.2⟩
      · exact decide_eq_true (by simp only [listSum_cons] at hsum ⊢; omega)
  · intro l₁ hl₁ l₂ hl₂ heq
    cases l₁ with
    | nil =>
      rw [mem_enumPartitionsGe2] at hl₁
      simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hl₁
      have : listSum [] = 0 := rfl
      omega
    | cons x₁ xs₁ =>
      cases l₂ with
      | nil =>
        rw [mem_enumPartitionsGe2] at hl₂
        simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hl₂
        have : listSum [] = 0 := rfl
        omega
      | cons x₂ xs₂ =>
        simp only [incHead, List.cons.injEq] at heq
        rcases heq with ⟨hx, hxs⟩
        have : x₁ = x₂ := by omega
        rw [this, hxs]

/-! ### Section 3: Euler's Recurrence for `p_{>=2}` -/

/-- Sum of divisors `j ≥ 2` of `d`. -/
def sigGe2 (d : Nat) : Nat :=
  sum1To d (fun j => if 2 ≤ j ∧ d % j = 0 then j else 0)

theorem sigGe2_ge_self (d : Nat) (hd : 2 ≤ d) : d ≤ sigGe2 d := by
  unfold sigGe2
  cases d with
  | zero => omega
  | succ d' =>
    simp only [sum1To]
    have h1 : 2 ≤ d' + 1 ∧ (d' + 1) % (d' + 1) = 0 := ⟨hd, Nat.mod_self _⟩
    simp [h1]

theorem sigGe2_le_sq (d : Nat) : sigGe2 d ≤ d * d := by
  unfold sigGe2
  have h1 : sum1To d (fun j => if 2 ≤ j ∧ d % j = 0 then j else 0) ≤ sum1To d (fun _ => d) := by
    apply sum1To_le_sum1To
    intro j _ hjd
    split <;> omega
  have h2 : ∀ n c, sum1To n (fun _ => c) = n * c := by
    intro n c; induction n with
    | zero => simp [sum1To]
    | succ k ih => simp [sum1To, ih, Nat.succ_mul]
  rw [h2 d d] at h1
  exact h1

/-- Multiplicity of `j` in list `l`. -/
def countVal (j : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = j then 1 else 0) + countVal j xs

theorem countVal_le_length (j : Nat) (l : List Nat) : countVal j l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countVal, List.length_cons]
    split <;> omega

theorem countVal_mul_le_listSum (j : Nat) (l : List Nat) :
    j * countVal j l ≤ listSum l := by
  induction l with
  | nil => simp [countVal, listSum]
  | cons x xs ih =>
    simp only [countVal, listSum_cons, Nat.mul_add]
    by_cases hx : x = j
    · subst hx; simp; omega
    · simp [hx]; omega

theorem listSum_eq_sum_countVal (m : Nat) (l : List Nat)
    (h1 : ∀ x ∈ l, 1 ≤ x ∧ x ≤ m) :
    listSum l = sum1To m (fun j => j * countVal j l) := by
  induction l with
  | nil =>
    simp only [listSum]
    symm
    have : ∀ k, sum1To k (fun j => j * countVal j []) = 0 := by
      intro k; rw [sum1To_congr (g := fun _ => 0) (fun _ _ _ => by simp [countVal]), sum1To_zero]
    exact this m
  | cons x xs ih =>
    have hx := h1 x List.mem_cons_self
    have ih' := ih (fun y hy => h1 y (List.mem_cons_of_mem x hy))
    have hstep : ∀ k, sum1To k (fun j => j * countVal j (x :: xs)) =
        sum1To k (fun j => j * countVal j xs) + (if x ≤ k then x else 0) := by
      intro k
      induction k with
      | zero =>
        simp only [sum1To]
        have : ¬ (x ≤ 0) := by omega
        simp [this]
      | succ k' ihk =>
        simp only [sum1To]
        rw [ihk]
        by_cases hxk : x = k' + 1
        · subst hxk
          have hle1 : ¬ (k' + 1 ≤ k') := by omega
          simp [countVal, hle1, Nat.mul_add]; omega
        · have hcv : countVal (k' + 1) (x :: xs) = countVal (k' + 1) xs := by
            simp [countVal, hxk]
          rw [hcv]; split <;> split <;> omega
    rw [hstep m, listSum_cons, ih']
    simp [hx.2]; omega

theorem countVal_eq_sum_ge (B c : Nat) (hc : c ≤ B) :
    c = sum1To B (fun r => if r ≤ c then 1 else 0) := by
  induction B generalizing c with
  | zero => simp [sum1To]; omega
  | succ k ih =>
    simp only [sum1To]
    by_cases hck : c = k + 1
    · subst hck
      have h1 : ∀ r, 1 ≤ r → r ≤ k → (if r ≤ k + 1 then 1 else 0) = (if r ≤ k then 1 else 0) := by
        intro r _ hrk
        have h1 : r ≤ k + 1 := by omega
        simp [h1, hrk]
      rw [sum1To_congr h1, ← ih k (Nat.le_refl k)]
      simp
    · have hle : c ≤ k := by omega
      have hnot : ¬ (k + 1 ≤ c) := by omega
      rw [← ih c hle]
      simp [hnot]

/-- Insert one copy of `j` into a weakly decreasing list. -/
def insertDec (j : Nat) : List Nat → List Nat
  | [] => [j]
  | x :: xs => if j ≥ x then j :: x :: xs else x :: insertDec j xs

/-- Remove one copy of `j` from a list (first occurrence). -/
def removeDec (j : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = j then xs else x :: removeDec j xs

/-- Insert `r` copies of `j` into a weakly decreasing list. -/
def insertMany (r j : Nat) (l : List Nat) : List Nat :=
  match r with
  | 0 => l
  | r' + 1 => insertDec j (insertMany r' j l)

/-- Remove `r` copies of `j` from a list. -/
def removeMany (r j : Nat) (l : List Nat) : List Nat :=
  match r with
  | 0 => l
  | r' + 1 => removeDec j (removeMany r' j l)

theorem listSum_insertDec (j : Nat) (l : List Nat) :
    listSum (insertDec j l) = listSum l + j := by
  induction l with
  | nil => simp [insertDec, listSum]
  | cons x xs ih =>
    simp only [insertDec]
    split
    · simp [listSum_cons]; omega
    · simp [listSum_cons, ih]; omega

theorem mem_insertDec {j x : Nat} {l : List Nat} :
    x ∈ insertDec j l ↔ x = j ∨ x ∈ l := by
  induction l with
  | nil => simp [insertDec]
  | cons y ys ih =>
    simp only [insertDec]
    split
    · simp [List.mem_cons]
    · simp [List.mem_cons, ih]; constructor <;> (intro h; rcases h with h | h | h <;> simp [h])

theorem countVal_insertDec_self (j : Nat) (l : List Nat) :
    countVal j (insertDec j l) = countVal j l + 1 := by
  induction l with
  | nil => simp [insertDec, countVal]
  | cons x xs ih =>
    simp only [insertDec]
    split
    · simp [countVal]; omega
    · simp [countVal, ih]; omega

theorem isWeaklyDecLe_insertDec (ub j : Nat) (l : List Nat)
    (hdec : isWeaklyDecLe ub l = true) (hjub : j ≤ ub) :
    isWeaklyDecLe ub (insertDec j l) = true := by
  induction l generalizing ub with
  | nil => simp [insertDec, isWeaklyDecLe, hjub]
  | cons x xs ih =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec
    simp only [insertDec]
    by_cases hjx : j ≥ x
    · simp only [hjx, ↓reduceIte, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hjub, ⟨trivial, hdec.2⟩⟩
    · simp only [hjx, ↓reduceIte, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdec.1, ih x hdec.2 (by omega)⟩

theorem isWeaklyDec_insertDec (j : Nat) (l : List Nat) (hdec : isWeaklyDec l = true) :
    isWeaklyDec (insertDec j l) = true := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [insertDec]
    by_cases hjx : j ≥ x
    · simp only [hjx, ↓reduceIte, isWeaklyDec, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨trivial, hdec⟩
    · simp only [hjx, ↓reduceIte, isWeaklyDec]
      exact isWeaklyDecLe_insertDec x j xs hdec (by omega)

theorem removeDec_insertDec (j : Nat) (l : List Nat) (hdec : isWeaklyDec l = true) :
    removeDec j (insertDec j l) = l := by
  induction l with
  | nil => simp [insertDec, removeDec]
  | cons x xs ih =>
    simp only [insertDec]
    by_cases hjx : j ≥ x
    · simp [hjx, removeDec]
    · have hne : x ≠ j := by omega
      simp [hjx, removeDec, hne, ih (isWeaklyDec_of_isWeaklyDecLe hdec)]

theorem listSum_removeDec (j : Nat) (l : List Nat) (hpos : 1 ≤ countVal j l) :
    listSum (removeDec j l) + j = listSum l := by
  induction l with
  | nil => simp [countVal] at hpos
  | cons x xs ih =>
    simp only [removeDec, countVal] at hpos ⊢
    by_cases hx : x = j
    · subst hx; simp [listSum_cons]; omega
    · simp only [hx, ↓reduceIte] at hpos ⊢
      have ih' := ih (by omega)
      simp only [listSum_cons]; omega

theorem mem_of_mem_removeDec {j x : Nat} {l : List Nat} (hx : x ∈ removeDec j l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [removeDec] at hx
    split at hx
    · exact List.mem_cons_of_mem y hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih hx')

theorem countVal_removeDec_self (j : Nat) (l : List Nat) (hpos : 1 ≤ countVal j l) :
    countVal j (removeDec j l) + 1 = countVal j l := by
  induction l with
  | nil => simp [countVal] at hpos
  | cons x xs ih =>
    simp only [removeDec, countVal] at hpos ⊢
    by_cases hx : x = j
    · subst hx; simp; omega
    · simp only [hx, ↓reduceIte] at hpos ⊢
      have ih' := ih (by omega)
      simp only [countVal, hx, ↓reduceIte]; omega

theorem isWeaklyDecLe_removeDec (ub j : Nat) (l : List Nat) (hdec : isWeaklyDecLe ub l = true) :
    isWeaklyDecLe ub (removeDec j l) = true := by
  induction l generalizing ub with
  | nil => rfl
  | cons x xs ih =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec
    simp only [removeDec]
    by_cases hx : x = j
    · simp only [hx, ↓reduceIte]
      exact isWeaklyDecLe_mono hdec.1 hdec.2
    · simp only [hx, ↓reduceIte, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdec.1, ih x hdec.2⟩

theorem isWeaklyDec_removeDec (j : Nat) (l : List Nat) (hdec : isWeaklyDec l = true) :
    isWeaklyDec (removeDec j l) = true := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [removeDec]
    by_cases hx : x = j
    · simp only [hx, ↓reduceIte]
      exact isWeaklyDec_of_isWeaklyDecLe hdec
    · simp only [hx, ↓reduceIte, isWeaklyDec]
      exact isWeaklyDecLe_removeDec x j xs hdec

theorem insertDec_removeDec (j : Nat) (l : List Nat)
    (hdec : isWeaklyDec l = true) (hpos : 1 ≤ countVal j l) :
    insertDec j (removeDec j l) = l := by
  induction l with
  | nil => simp [countVal] at hpos
  | cons x xs ih =>
    simp only [countVal] at hpos
    by_cases hx : x = j
    · subst hx
      simp only [removeDec, ↓reduceIte]
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [isWeaklyDec, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec
        simp [insertDec, hdec.1]
    · simp only [hx, ↓reduceIte] at hpos
      have hxs_pos : 1 ≤ countVal j xs := by omega
      have hmem : j ∈ xs := by
        have : ∀ ys : List Nat, 1 ≤ countVal j ys → j ∈ ys := by
          intro ys; induction ys with
          | nil => intro h; simp [countVal] at h
          | cons z zs ihz =>
            intro h; simp only [countVal] at h
            by_cases hz : z = j
            · subst hz; exact List.mem_cons_self
            · simp [hz] at h; exact List.mem_cons_of_mem z (ihz h)
        exact this xs hxs_pos
      have hjle : j ≤ x := isWeaklyDecLe_mem hdec j hmem
      have hlt : ¬ (j ≥ x) := by omega
      simp only [removeDec, hx, ↓reduceIte, insertDec, hlt]
      congr 1
      exact ih (isWeaklyDec_of_isWeaklyDecLe hdec) hxs_pos

theorem insertMany_props (r j : Nat) (l : List Nat) (hdec : isWeaklyDec l = true) :
    isWeaklyDec (insertMany r j l) = true ∧
    listSum (insertMany r j l) = listSum l + r * j ∧
    countVal j (insertMany r j l) = countVal j l + r ∧
    (∀ x ∈ insertMany r j l, x = j ∨ x ∈ l) ∧
    removeMany r j (insertMany r j l) = l := by
  induction r with
  | zero => exact ⟨hdec, by simp [insertMany], by simp [insertMany], fun _ hx => Or.inr hx, rfl⟩
  | succ r' ih =>
    rcases ih with ⟨hdec', hsum', hcv', hmem', hrem'⟩
    refine ⟨isWeaklyDec_insertDec j _ hdec', ?_, ?_, ?_, ?_⟩
    · simp only [insertMany, listSum_insertDec, hsum', Nat.succ_mul]; omega
    · simp only [insertMany, countVal_insertDec_self, hcv']; omega
    · intro x hx
      rcases mem_insertDec.mp hx with rfl | hx'
      · left; rfl
      · exact hmem' x hx'
    · simp only [insertMany, removeMany]
      have h1 := removeDec_insertDec j (insertMany r' j l) hdec'
      -- Wait: removeMany (r'+1) j (insertDec j u) = removeDec j (removeMany r' j (insertDec j u))
      -- Let's prove removeDec commutes with removeMany!
      have hcomm : ∀ k u, removeMany k j (removeDec j u) = removeDec j (removeMany k j u) := by
        intro k u; induction k with
        | zero => rfl
        | succ k' ihk => simp only [removeMany, ihk]
      rw [← hcomm r' (insertDec j (insertMany r' j l)), h1, hrem']

theorem removeMany_props (r j : Nat) (l : List Nat)
    (hdec : isWeaklyDec l = true) (hcv : r ≤ countVal j l) :
    isWeaklyDec (removeMany r j l) = true ∧
    listSum (removeMany r j l) + r * j = listSum l ∧
    countVal j (removeMany r j l) + r = countVal j l ∧
    (∀ x ∈ removeMany r j l, x ∈ l) ∧
    insertMany r j (removeMany r j l) = l := by
  induction r with
  | zero => simp [insertMany, removeMany, hdec]
  | succ r' ih =>
    rcases ih (by omega) with ⟨hdec', hsum', hcv', hmem', hins'⟩
    have hpos : 1 ≤ countVal j (removeMany r' j l) := by omega
    refine ⟨isWeaklyDec_removeDec j _ hdec', ?_, ?_, ?_, ?_⟩
    · simp only [removeMany]
      have := listSum_removeDec j (removeMany r' j l) hpos
      rw [Nat.succ_mul]; omega
    · simp only [removeMany]
      have := countVal_removeDec_self j (removeMany r' j l) hpos
      omega
    · intro x hx; exact hmem' x (mem_of_mem_removeDec hx)
    · simp only [removeMany, insertMany]
      have hcomm : ∀ k u, insertMany k j (insertDec j u) = insertDec j (insertMany k j u) := by
        intro k u; induction k with
        | zero => rfl
        | succ k' ihk => simp only [insertMany, ihk]
      rw [← hcomm r' (removeDec j (removeMany r' j l)),
          insertDec_removeDec j (removeMany r' j l) hdec' hpos, hins']

/-- Bijection lemma: `#{l ∈ P_{>=2}(m) : r ≤ countVal j l} = p_{>=2}(m - r * j)` when `j ≥ 2` and `r * j ≤ m`. -/
theorem filter_countVal_ge_eq_p2 (m j r : Nat) (hj : 2 ≤ j) (hrj : r * j ≤ m) :
    ((enumPartitionsGe2 m).filter (fun l => decide (r ≤ countVal j l))).length =
    partGe2Count (m - r * j) := by
  let L := (enumPartitionsGe2 m).filter (fun l => decide (r ≤ countVal j l))
  unfold partGe2Count
  have hle1 : L.length ≤ (enumPartitionsGe2 (m - r * j)).length := by
    apply length_le_of_inj L (enumPartitionsGe2 (m - r * j)) (removeMany r j)
    · exact (nodup_enumPartitionsGe2 m).filter _
    · intro l hl
      have ⟨hlm, hcv⟩ := mem_filter_iff.mp hl
      simp only [decide_eq_true_eq] at hcv
      rw [mem_enumPartitionsGe2] at hlm
      simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hlm
      rcases hlm with ⟨⟨hdec, hge2⟩, hsum⟩
      rcases removeMany_props r j l hdec hcv with ⟨hdec', hsum', _, hmem', _⟩
      rw [mem_enumPartitionsGe2]
      simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hdec', allGe_iff.mpr (fun x hx => allGe_iff.mp hge2 x (hmem' x hx))⟩, by omega⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      have ⟨hl₁m, hcv₁⟩ := mem_filter_iff.mp hl₁
      have ⟨hl₂m, hcv₂⟩ := mem_filter_iff.mp hl₂
      simp only [decide_eq_true_eq] at hcv₁ hcv₂
      rw [mem_enumPartitionsGe2] at hl₁m hl₂m
      simp only [isPartitionGe2, Bool.and_eq_true] at hl₁m hl₂m
      have h1 := (removeMany_props r j l₁ hl₁m.1.1 hcv₁).2.2.2.2
      have h2 := (removeMany_props r j l₂ hl₂m.1.1 hcv₂).2.2.2.2
      rw [← h1, ← h2, heq]
  have hle2 : (enumPartitionsGe2 (m - r * j)).length ≤ L.length := by
    apply length_le_of_inj (enumPartitionsGe2 (m - r * j)) L (insertMany r j)
    · exact nodup_enumPartitionsGe2 (m - r * j)
    · intro pi hpi
      rw [mem_enumPartitionsGe2] at hpi
      simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hpi
      rcases hpi with ⟨⟨hdec, hge2⟩, hsum⟩
      rcases insertMany_props r j pi hdec with ⟨hdec', hsum', hcv', hmem', _⟩
      rw [mem_filter_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_enumPartitionsGe2]
        simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hdec', allGe_iff.mpr ?_⟩, by omega⟩
        intro x hx
        rcases hmem' x hx with rfl | hx'
        · exact hj
        · exact allGe_iff.mp hge2 x hx'
      · simp only [decide_eq_true_eq]; omega
    · intro pi₁ hpi₁ pi₂ hpi₂ heq
      rw [mem_enumPartitionsGe2] at hpi₁ hpi₂
      simp only [isPartitionGe2, Bool.and_eq_true] at hpi₁ hpi₂
      have h1 := (insertMany_props r j pi₁ hpi₁.1.1).2.2.2.2
      have h2 := (insertMany_props r j pi₂ hpi₂.1.1).2.2.2.2
      rw [← h1, ← h2, heq]
  exact Nat.le_antisymm hle1 hle2

/-- Helper: sum of a function over a list. -/
def sumOver {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumOver xs f

theorem sumOver_const {α : Type} (L : List α) (c : Nat) :
    sumOver L (fun _ => c) = c * L.length := by
  induction L with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Nat.mul_succ]; omega

theorem sumOver_congr {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x = g x) :
    sumOver L f = sumOver L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumOver_sum1To {α : Type} (L : List α) (n : Nat) (f : α → Nat → Nat) :
    sumOver L (fun x => sum1To n (fun k => f x k)) =
    sum1To n (fun k => sumOver L (fun x => f x k)) := by
  induction n with
  | zero =>
    simp only [sum1To]
    induction L with
    | nil => rfl
    | cons _ _ ih => simp [sumOver, ih]
  | succ k ih =>
    simp only [sum1To]
    rw [← ih]
    clear ih
    induction L with
    | nil => rfl
    | cons x xs ihL => simp only [sumOver]; omega

theorem sumOver_mul_left {α : Type} (c : Nat) (L : List α) (f : α → Nat) :
    sumOver L (fun x => c * f x) = c * sumOver L f := by
  induction L with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Nat.mul_add]

theorem sumOver_indicator {α : Type} (L : List α) (p : α → Bool) :
    sumOver L (fun x => if p x = true then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver, List.filter_cons]
    cases hp : p x <;> simp [ih] <;> omega

/-- Reindexing double sum `∑_{j=1}^m ∑_{r=1}^m (if 2 ≤ j ∧ r * j ≤ m then j * f (m - r * j) else 0)
    = ∑_{d=1}^m sigGe2 d * f (m - d)`. -/
theorem reindex_divisors (m : Nat) (f : Nat → Nat) :
    sum1To m (fun j => sum1To m (fun r => if 2 ≤ j ∧ r * j ≤ m then j * f (m - r * j) else 0)) =
    sum1To m (fun d => sigGe2 d * f (m - d)) := by
  have hrhs : sum1To m (fun d => sigGe2 d * f (m - d)) =
      sum1To m (fun j => sum1To m (fun d => if 2 ≤ j ∧ j ≤ d ∧ d % j = 0 then j * f (m - d) else 0)) := by
    rw [← sum1To_swap]
    apply sum1To_congr
    intro d _ hdm
    unfold sigGe2
    have hmul : sum1To d (fun j => if 2 ≤ j ∧ d % j = 0 then j else 0) * f (m - d) =
        sum1To d (fun j => if 2 ≤ j ∧ d % j = 0 then j * f (m - d) else 0) := by
      have : ∀ k, sum1To k (fun j => if 2 ≤ j ∧ d % j = 0 then j else 0) * f (m - d) =
          sum1To k (fun j => if 2 ≤ j ∧ d % j = 0 then j * f (m - d) else 0) := by
        intro k; induction k with
        | zero => simp [sum1To]
        | succ k' ihk =>
          simp only [sum1To, Nat.add_mul, ihk]
          split <;> simp [Nat.add_mul]
      exact this d
    rw [hmul]
    have hext : ∀ k, d ≤ k →
        sum1To d (fun j => if 2 ≤ j ∧ d % j = 0 then j * f (m - d) else 0) =
        sum1To k (fun j => if 2 ≤ j ∧ j ≤ d ∧ d % j = 0 then j * f (m - d) else 0) := by
      intro k hdk
      induction k with
      | zero =>
        have : d = 0 := by omega
        subst this; rfl
      | succ k' ihk =>
        by_cases hdk' : d ≤ k'
        · rw [ihk hdk']
          simp only [sum1To]
          have hgt : ¬ (k' + 1 ≤ d) := by omega
          simp [hgt]
        · have heq : d = k' + 1 := by omega
          subst heq
          apply sum1To_congr
          intro j _ hjd
          simp [hjd]
    exact hext m hdm
  rw [hrhs]
  apply sum1To_congr
  intro j hj1 hjm
  by_cases hj2 : 2 ≤ j
  · have hkey : ∀ K, K ≤ m →
        sum1To m (fun r => if 2 ≤ j ∧ r * j ≤ K then j * f (m - r * j) else 0) =
        sum1To K (fun d => if 2 ≤ j ∧ j ≤ d ∧ d % j = 0 then j * f (m - d) else 0) := by
      intro K hKm
      induction K with
      | zero =>
        simp only [sum1To]
        rw [sum1To_congr (g := fun _ => 0) (fun r hr1 _ => by
          have : 1 * 2 ≤ r * j := Nat.mul_le_mul hr1 hj2
          have hne : ¬ (2 ≤ j ∧ r * j ≤ 0) := by omega
          simp only [hne, ↓reduceIte]), sum1To_zero]
      | succ K' ihK =>
        simp only [sum1To]
        rw [← ihK (by omega)]
        have hdiff : ∀ n,
            sum1To n (fun r => if 2 ≤ j ∧ r * j ≤ K' + 1 then j * f (m - r * j) else 0) =
            sum1To n (fun r => if 2 ≤ j ∧ r * j ≤ K' then j * f (m - r * j) else 0) +
            (if (K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n then j * f (m - (K' + 1)) else 0) := by
          intro n
          induction n with
          | zero =>
            simp only [sum1To]
            have hno : ¬ ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ 0) := by omega
            simp only [hno, ↓reduceIte, Nat.add_zero]
          | succ n' ihn =>
            simp only [sum1To]
            rw [ihn]
            by_cases heq : (n' + 1) * j = K' + 1
            · have hq : (K' + 1) / j = n' + 1 := by
                rw [← heq]; exact Nat.mul_div_cancel (n' + 1) (by omega)
              have hmod : (K' + 1) % j = 0 := by
                rw [← heq]; exact Nat.mul_mod_left (n' + 1) j
              have hnot : ¬ ((n' + 1) * j ≤ K') := by omega
              have hle : (n' + 1) * j ≤ K' + 1 := by omega
              have hc1 : ¬ ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n') := by omega
              have hc2 : (K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n' + 1 := by omega
              have ht1 : (if 2 ≤ j ∧ (n' + 1) * j ≤ K' + 1 then j * f (m - (n' + 1) * j) else 0) = j * f (m - (K' + 1)) := by
                split
                · rw [heq]
                · omega
              have ht2 : (if 2 ≤ j ∧ (n' + 1) * j ≤ K' then j * f (m - (n' + 1) * j) else 0) = 0 := by split <;> omega
              have ht3 : (if (K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n' then j * f (m - (K' + 1)) else 0) = 0 := by split <;> omega
              have ht4 : (if (K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n' + 1 then j * f (m - (K' + 1)) else 0) = j * f (m - (K' + 1)) := by
                split
                · rfl
                · omega
              rw [ht1, ht2, ht3, ht4]
            · have hqne : ¬ ((K' + 1) % j = 0 ∧ (K' + 1) / j = n' + 1) := by
                intro ⟨hmod, hq⟩
                have hdiv := Nat.div_add_mod (K' + 1) j
                rw [hmod, Nat.add_zero, hq, Nat.mul_comm] at hdiv
                exact heq hdiv
              have hiff1 : ((n' + 1) * j ≤ K' + 1) ↔ ((n' + 1) * j ≤ K') := by omega
              have hiff2 : ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n' + 1) ↔
                  ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n') := by
                constructor
                · intro ⟨h1, h2, h3⟩
                  by_cases h4 : (K' + 1) / j = n' + 1
                  · exact absurd ⟨h1, h4⟩ hqne
                  · exact ⟨h1, h2, by omega⟩
                · intro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
              by_cases hc : (n' + 1) * j ≤ K'
              · have hc2 := hiff1.mpr hc
                by_cases he : (K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n'
                · have he2 := hiff2.mpr he
                  simp only [hj2, hc, hc2, he, he2, and_self, ↓reduceIte]; omega
                · have he2 : ¬ ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n' + 1) := fun h => he (hiff2.mp h)
                  simp only [hj2, hc, hc2, he, he2, and_self, ↓reduceIte]; omega
              · have hc2 : ¬ ((n' + 1) * j ≤ K' + 1) := fun h => hc (hiff1.mp h)
                by_cases he : (K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n'
                · have he2 := hiff2.mpr he
                  simp only [hj2, hc, hc2, he, he2, and_false, ↓reduceIte]; omega
                · have he2 : ¬ ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ n' + 1) := fun h => he (hiff2.mp h)
                  simp only [hj2, hc, hc2, he, he2, and_false, ↓reduceIte]
        rw [hdiff m]
        have hcond : ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ m) ↔
            (2 ≤ j ∧ j ≤ K' + 1 ∧ (K' + 1) % j = 0) := by
          constructor
          · intro ⟨hmod, hq1, _⟩
            refine ⟨hj2, ?_, hmod⟩
            have hdiv := Nat.div_add_mod (K' + 1) j
            have : j * 1 ≤ j * ((K' + 1) / j) := Nat.mul_le_mul_left j hq1
            omega
          · intro ⟨_, hjle, hmod⟩
            refine ⟨hmod, Nat.div_pos hjle (by omega), ?_⟩
            have : (K' + 1) / j ≤ K' + 1 := Nat.div_le_self _ _
            omega
        by_cases hc : 2 ≤ j ∧ j ≤ K' + 1 ∧ (K' + 1) % j = 0
        · have hc2 := hcond.mpr hc
          simp only [hc, hc2]
        · have hc2 : ¬ ((K' + 1) % j = 0 ∧ 1 ≤ (K' + 1) / j ∧ (K' + 1) / j ≤ m) := fun h => hc (hcond.mp h)
          simp only [hc, hc2, ↓reduceIte]
    exact hkey m (Nat.le_refl m)
  · rw [sum1To_congr (g := fun _ => 0) (fun _ _ _ => by simp [hj2]), sum1To_zero,
        sum1To_congr (g := fun _ => 0) (fun _ _ _ => by simp [hj2]), sum1To_zero]

/-- **Euler's Recurrence for `p_{>=2}`**:
    For every `m : Nat`, `m * partGe2Count m = ∑_{d=1}^m sigGe2 d * partGe2Count (m - d)`. -/
theorem p2_euler_recurrence (m : Nat) :
    m * partGe2Count m = sum1To m (fun d => sigGe2 d * partGe2Count (m - d)) := by
  let L := enumPartitionsGe2 m
  have hlhs : m * partGe2Count m = sumOver L listSum := by
    unfold partGe2Count
    rw [← sumOver_const L m]
    apply sumOver_congr
    intro l hl
    rw [mem_enumPartitionsGe2] at hl
    simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.2.symm
  rw [hlhs]
  have h1 : sumOver L listSum = sumOver L (fun l => sum1To m (fun j => j * countVal j l)) := by
    apply sumOver_congr
    intro l hl
    rw [mem_enumPartitionsGe2] at hl
    simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hl
    apply listSum_eq_sum_countVal m l
    intro x hx
    have h2 := allGe_iff.mp hl.1.2 x hx
    have hle := head_le_listSum hx
    omega
  rw [h1, sumOver_sum1To]
  have h2 : sum1To m (fun j => sumOver L (fun l => j * countVal j l)) =
      sum1To m (fun j => sum1To m (fun r => if 2 ≤ j ∧ r * j ≤ m then j * partGe2Count (m - r * j) else 0)) := by
    apply sum1To_congr
    intro j hj1 hjm
    rw [sumOver_mul_left]
    by_cases hj2 : 2 ≤ j
    · have hcv : sumOver L (fun l => countVal j l) =
          sumOver L (fun l => sum1To m (fun r => if r ≤ countVal j l then 1 else 0)) := by
        apply sumOver_congr
        intro l hl
        rw [mem_enumPartitionsGe2] at hl
        simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hl
        have hle1 := countVal_mul_le_listSum j l
        have hle2 : countVal j l ≤ m := by
          have : 1 * countVal j l ≤ j * countVal j l := Nat.mul_le_mul_right _ hj1
          omega
        exact countVal_eq_sum_ge m (countVal j l) hle2
      rw [hcv, sumOver_sum1To, sum1To_mul_left]
      apply sum1To_congr
      intro r hr1 hrm
      have hind : sumOver L (fun l => if r ≤ countVal j l then 1 else 0) =
          (L.filter (fun l => decide (r ≤ countVal j l))).length := by
        rw [← sumOver_indicator L (fun l => decide (r ≤ countVal j l))]
        apply sumOver_congr
        intro l _
        by_cases h : r ≤ countVal j l <;> simp [h]
      rw [hind]
      by_cases hrj : r * j ≤ m
      · simp only [hj2, hrj, and_self, ↓reduceIte]
        rw [filter_countVal_ge_eq_p2 m j r hj2 hrj]
      · simp only [hj2, hrj, and_false, ↓reduceIte]
        have hnil : L.filter (fun l => decide (r ≤ countVal j l)) = [] := by
          cases h : L.filter (fun l => decide (r ≤ countVal j l)) with
          | nil => rfl
          | cons l _ =>
            have hl : l ∈ L.filter (fun l => decide (r ≤ countVal j l)) := by rw [h]; exact List.mem_cons_self
            have ⟨hlm, hrc⟩ := mem_filter_iff.mp hl
            simp only [decide_eq_true_eq] at hrc
            rw [mem_enumPartitionsGe2] at hlm
            simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hlm
            have hle := countVal_mul_le_listSum j l
            have : r * j ≤ j * countVal j l := by rw [Nat.mul_comm j]; exact Nat.mul_le_mul_right j hrc
            omega
        rw [hnil]; simp
    · -- j = 1: countVal 1 l = 0 for all l ∈ enumPartitionsGe2 m
      have hj_eq : j = 1 := by omega
      subst hj_eq
      have hzero : sumOver L (fun l => countVal 1 l) = 0 := by
        have h0 : ∀ l ∈ L, countVal 1 l = 0 := by
          intro l hl
          rw [mem_enumPartitionsGe2] at hl
          simp only [isPartitionGe2, Bool.and_eq_true] at hl
          have : ∀ xs : List Nat, allGe 2 xs = true → countVal 1 xs = 0 := by
            intro xs hxs; induction xs with
            | nil => rfl
            | cons x rest ihr =>
              have hx := allGe_iff.mp hxs x List.mem_cons_self
              have hne : x ≠ 1 := by omega
              simp [countVal, hne, ihr (allGe_iff.mpr (fun y hy => allGe_iff.mp hxs y (List.mem_cons_of_mem x hy)))]
          exact this l hl.1.2
        rw [sumOver_congr h0, sumOver_const]; simp
      rw [hzero, Nat.mul_zero]
      symm
      rw [sum1To_congr (g := fun _ => 0) (fun _ _ _ => by simp), sum1To_zero]
  rw [h2]
  exact reindex_divisors m partGe2Count

/-! ### Section 4: Verified DP Table for `partGe2Count` -/

/-- Build an array of length `N + 1` where entry `m` is `partGe2Count m`,
    computed via Euler's recurrence `m * p_{>=2}(m) = ∑_{d=1}^m sigGe2 d * p_{>=2}(m - d)`. -/
def p2Step (arr : Array Nat) : Array Nat :=
  let m := arr.size
  let s := sum1To m (fun d => sigGe2 d * arr.getD (m - d) 0)
  arr.push (s / m)

def p2Array : Nat → Array Nat
  | 0 => #[1]
  | n + 1 => p2Step (p2Array n)

theorem p2Array_size (n : Nat) : (p2Array n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [p2Array, p2Step, ih]

theorem p2Array_getD_eq (n : Nat) :
    ∀ k, k ≤ n → (p2Array n).getD k 0 = partGe2Count k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    have h0 : partGe2Count 0 = 1 := by
      unfold partGe2Count
      have hnil : enumPartitionsGe2 0 = [[]] := by
        have hmem : [] ∈ enumPartitionsGe2 0 := by rw [mem_enumPartitionsGe2]; rfl
        cases h : enumPartitionsGe2 0 with
        | nil => rw [h] at hmem; cases hmem
        | cons x xs =>
          have hx0 : x = [] := by
            have hx : x ∈ enumPartitionsGe2 0 := by rw [h]; exact List.mem_cons_self
            rw [mem_enumPartitionsGe2] at hx
            simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hx
            cases x with
            | nil => rfl
            | cons a _ =>
              have := allGe_iff.mp hx.1.2 a List.mem_cons_self
              simp only [listSum_cons] at hx; omega
          have hxs : xs = [] := by
            cases h2 : xs with
            | nil => rfl
            | cons y _ =>
              have hy : y ∈ enumPartitionsGe2 0 := by rw [h, h2]; exact List.mem_cons_of_mem x List.mem_cons_self
              rw [mem_enumPartitionsGe2] at hy
              simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq] at hy
              have hy0 : y = [] := by
                cases y with
                | nil => rfl
                | cons a _ =>
                  have := allGe_iff.mp hy.1.2 a List.mem_cons_self
                  simp only [listSum_cons] at hy; omega
              have hnd := nodup_enumPartitionsGe2 0
              rw [h, h2, hx0, hy0, List.nodup_cons] at hnd
              exact absurd List.mem_cons_self hnd.1
          rw [hx0, hxs]
      rw [hnil]; rfl
    rw [h0]; rfl
  | succ m ih =>
    intro k hk
    simp only [p2Array, p2Step]
    have hsz : (p2Array m).size = m + 1 := p2Array_size m
    by_cases hkm : k ≤ m
    · -- Old index k < size
      have hlt : k < (p2Array m).size := by omega
      have hpush : ∀ v, ((p2Array m).push v).getD k 0 = (p2Array m).getD k 0 := by
        intro v
        have hlt2 : k < ((p2Array m).push v).size := by simp [Array.size_push]; omega
        simp only [Array.getD, hlt, hlt2, ↓reduceDIte]
        exact Array.getElem_push_lt hlt
      rw [hpush]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have hpush : ∀ v, ((p2Array m).push v).getD (m + 1) 0 = v := by
        intro v
        have hlt2 : m + 1 < ((p2Array m).push v).size := by simp [hsz]
        simp only [Array.getD, hlt2, ↓reduceDIte]
        have heq_idx : m + 1 = (p2Array m).size := hsz.symm
        simp [heq_idx]
      rw [hpush, hsz]
      have hsum_eq : sum1To (m + 1) (fun d => sigGe2 d * (p2Array m).getD (m + 1 - d) 0) =
          sum1To (m + 1) (fun d => sigGe2 d * partGe2Count (m + 1 - d)) := by
        apply sum1To_congr
        intro d hd1 hdm
        rw [ih (m + 1 - d) (by omega)]
      rw [hsum_eq, ← p2_euler_recurrence (m + 1)]
      rw [Nat.mul_comm, Nat.mul_div_cancel _ (Nat.succ_pos m)]

end AlanaziPart1
