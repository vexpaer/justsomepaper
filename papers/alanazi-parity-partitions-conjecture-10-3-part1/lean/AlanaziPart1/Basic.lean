/-
  AlanaziPart1/Basic.lean
  Pure Lean 4 (v4.36.0, zero Mathlib) definitions of integer partitions,
  partitions into parts >= 2, and non-unitary parity-separated partitions
  Q_{od}^{eu,(A)}(n) and Q_{eu}^{od,(A)}(n) in Convention (A),
  together with complete, duplicate-free enumerators and cardinality lemmas.
-/

namespace AlanaziPart1

/-! ### Basic list predicates and operations -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

@[simp] theorem listSum_nil : listSum [] = 0 := rfl
@[simp] theorem listSum_cons (x : Nat) (xs : List Nat) :
    listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (l₁ l₂ : List Nat) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem listSum_reverse (l : List Nat) : listSum l.reverse = listSum l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum_append, ih, Nat.add_comm]

/-- Weakly decreasing list of natural numbers (with upper bound `ub`). -/
def isWeaklyDecLe (ub : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x ≤ ub) && isWeaklyDecLe x xs

/-- Strictly decreasing list of natural numbers (with strict upper bound `ub`). -/
def isStrictlyDecLt (ub : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < ub) && isStrictlyDecLt x xs

def isWeaklyDec : List Nat → Bool
  | [] => true
  | x :: xs => isWeaklyDecLe x xs

def isStrictlyDec : List Nat → Bool
  | [] => true
  | x :: xs => isStrictlyDecLt x xs

def allGe (lo : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lo ≤ x) && allGe lo xs

def allEven : List Nat → Bool
  | [] => true
  | x :: xs => decide (x % 2 = 0) && allEven xs

def allOdd : List Nat → Bool
  | [] => true
  | x :: xs => decide (x % 2 = 1) && allOdd xs

def evenParts (l : List Nat) : List Nat :=
  l.filter (fun x => decide (x % 2 = 0))

def oddParts (l : List Nat) : List Nat :=
  l.filter (fun x => decide (x % 2 = 1))

/-! ### Combinatorial definitions of the four partition classes -/

/-- Standard integer partitions of `m`: weakly decreasing positive integers summing to `m`. -/
def isPartition (m : Nat) (l : List Nat) : Bool :=
  isWeaklyDec l && allGe 1 l && decide (listSum l = m)

/-- Partitions of `m` into parts >= 2. -/
def isPartitionGe2 (m : Nat) (l : List Nat) : Bool :=
  isWeaklyDec l && allGe 2 l && decide (listSum l = m)

/-- Non-unitary partitions of `n` in Q_{od}^{eu,(A)}(n) (Convention A):
    parts >= 2, weakly decreasing, sum = n, distinct odd parts, at least one odd part,
    and every even part strictly larger than every odd part. -/
def isQOdEuA (n : Nat) (l : List Nat) : Bool :=
  let ev := evenParts l
  let od := oddParts l
  isWeaklyDec l && allGe 2 l && decide (listSum l = n) &&
  isStrictlyDec od && decide (!od.isEmpty) &&
  (match ev.getLast?, od.head? with
   | some eMin, some oMax => decide (oMax < eMin)
   | _, _ => true)

/-- Non-unitary partitions of `n` in Q_{eu}^{od,(A)}(n) (Convention A):
    parts >= 2, weakly decreasing, sum = n, distinct odd parts,
    and every odd part strictly larger than every even part (even class may be empty). -/
def isQEuOdA (n : Nat) (l : List Nat) : Bool :=
  let ev := evenParts l
  let od := oddParts l
  isWeaklyDec l && allGe 2 l && decide (listSum l = n) &&
  isStrictlyDec od &&
  (match od.getLast?, ev.head? with
   | some oMin, some eMax => decide (eMax < oMin)
   | _, _ => true)

/-! ### Generic Nodup and injection cardinality lemmas -/

theorem nodup_cons_iff {α : Type} {a : α} {l : List α} :
    (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup := by
  simp [List.nodup_cons]

theorem mem_filter_iff {α : Type} {p : α → Bool} {a : α} {l : List α} :
    a ∈ l.filter p ↔ a ∈ l ∧ p a = true := by
  simp [List.mem_filter]

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [nodup_cons_iff] at hl
    rw [List.map_cons, nodup_cons_iff]
    refine ⟨?_, ih hl.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x a hfx
    subst hxa
    exact hl.1 hx

theorem nodup_length_le_of_subset {β : Type} [DecidableEq β] :
    ∀ (L B : List β), L.Nodup → (∀ b ∈ L, b ∈ B) → L.length ≤ B.length := by
  intro L
  induction L with
  | nil => intro B _ _; simp
  | cons x xs ih =>
    intro B hnd hsub
    rw [nodup_cons_iff] at hnd
    have hxB : x ∈ B := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ B.erase x := by
      intro y hy
      have hyB : y ∈ B := hsub y (List.mem_cons_of_mem x hy)
      have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr hyB
    have hrec := ih (B.erase x) hnd.2 hsub'
    have hlen_erase : (B.erase x).length + 1 = B.length := by
      rw [List.length_erase_of_mem hxB]
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      omega
    simp only [List.length_cons]
    omega

theorem length_le_of_inj {α β : Type} [DecidableEq β]
    (A : List α) (B : List β) (f : α → β)
    (hA : A.Nodup)
    (hmem : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
  have hmap_nodup : (A.map f).Nodup := by
    induction A with
    | nil => simp
    | cons a as ih =>
      rw [nodup_cons_iff] at hA
      rw [List.map_cons, nodup_cons_iff]
      refine ⟨?_, ih hA.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
      intro hmem_map
      rcases List.mem_map.mp hmem_map with ⟨x, hx, hfx⟩
      have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hfx
      subst hxa
      exact hA.1 hx
  have hsub : ∀ b ∈ A.map f, b ∈ B := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact hmem a ha
  have hlen := nodup_length_le_of_subset (A.map f) B hmap_nodup hsub
  simpa using hlen

theorem length_add_le_of_disj_inj {α β γ : Type} [DecidableEq γ]
    (A : List α) (B : List β) (C : List γ)
    (f : α → γ) (g : β → γ)
    (hA : A.Nodup) (hB : B.Nodup)
    (hf_mem : ∀ a ∈ A, f a ∈ C)
    (hg_mem : ∀ b ∈ B, g b ∈ C)
    (hf_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂)
    (hg_inj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, g b₁ = g b₂ → b₁ = b₂)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, f a ≠ g b) :
    A.length + B.length ≤ C.length := by
  let S : List (Sum α β) := A.map Sum.inl ++ B.map Sum.inr
  let h : Sum α β → γ := fun x => match x with | Sum.inl a => f a | Sum.inr b => g b
  have hS_nodup : S.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj hA (fun _ _ heq => Sum.inl.inj heq)
    · exact nodup_map_of_inj hB (fun _ _ heq => Sum.inr.inj heq)
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      cases hxy
  have hlen := length_le_of_inj S C h hS_nodup
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact hf_mem a ha
      · rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hg_mem b hb)
    (by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases List.mem_append.mp hx₁ with h₁ | h₁ <;>
      rcases List.mem_append.mp hx₂ with h₂ | h₂
      · rcases List.mem_map.mp h₁ with ⟨a₁, ha₁, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨a₂, ha₂, rfl⟩
        exact congrArg Sum.inl (hf_inj a₁ ha₁ a₂ ha₂ heq)
      · rcases List.mem_map.mp h₁ with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨b, hb, rfl⟩
        exact absurd heq (hdisj a ha b hb)
      · rcases List.mem_map.mp h₁ with ⟨b, hb, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨a, ha, rfl⟩
        exact absurd heq.symm (hdisj a ha b hb)
      · rcases List.mem_map.mp h₁ with ⟨b₁, hb₁, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨b₂, hb₂, rfl⟩
        exact congrArg Sum.inr (hg_inj b₁ hb₁ b₂ hb₂ heq))
  simpa [S] using hlen

/-! ### Complete duplicate-free partition enumerators -/

/-- Enumerate all weakly decreasing lists of integers in `[lo, ub]` summing to `n`. -/
def enumPartBounded (lo : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | n + 1, ub + 1 =>
    if ub + 1 < lo then []
    else
      let withPart :=
        if ub + 1 ≤ n + 1 then
          (enumPartBounded lo (n + 1 - (ub + 1)) (ub + 1)).map (fun l => (ub + 1) :: l)
        else []
      let withoutPart := enumPartBounded lo (n + 1) ub
      withPart ++ withoutPart
termination_by n ub => (n, ub)

def enumPartitions (m : Nat) : List (List Nat) :=
  enumPartBounded 1 m m

def enumPartitionsGe2 (m : Nat) : List (List Nat) :=
  enumPartBounded 2 m m

def enumQOdEuA (n : Nat) : List (List Nat) :=
  (enumPartitionsGe2 n).filter (isQOdEuA n)

def enumQEuOdA (n : Nat) : List (List Nat) :=
  (enumPartitionsGe2 n).filter (isQEuOdA n)

/-- Combinatorial counting functions defined directly as cardinalities of the partition sets. -/
def partCount (m : Nat) : Nat := (enumPartitions m).length
def partGe2Count (m : Nat) : Nat := (enumPartitionsGe2 m).length
def qOdEuCount (n : Nat) : Nat := (enumQOdEuA n).length
def qEuOdCount (n : Nat) : Nat := (enumQEuOdA n).length

/-! ### Soundness, completeness, and Nodup of `enumPartBounded` -/

theorem allGe_of_ge {lo₁ lo₂ : Nat} (h : lo₁ ≤ lo₂) {l : List Nat} :
    allGe lo₂ l = true → allGe lo₁ l = true := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨hx, hxs⟩
    exact ⟨Nat.le_trans h hx, ih hxs⟩

theorem isWeaklyDecLe_mono {ub₁ ub₂ : Nat} (h : ub₁ ≤ ub₂) {l : List Nat} :
    isWeaklyDecLe ub₁ l = true → isWeaklyDecLe ub₂ l = true := by
  cases l with
  | nil => intro _; rfl
  | cons x xs =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨hx, hxs⟩
    exact ⟨Nat.le_trans hx h, hxs⟩

theorem head_le_listSum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ listSum l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [listSum]
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · have := ih hy; omega

theorem isWeaklyDec_iff_le_sum {l : List Nat} :
    isWeaklyDec l = true ↔ isWeaklyDecLe (listSum l) l = true := by
  cases l with
  | nil => simp [isWeaklyDec, isWeaklyDecLe]
  | cons x xs =>
    simp only [isWeaklyDec, isWeaklyDecLe, Bool.and_eq_true, listSum]
    constructor
    · intro h; exact ⟨decide_eq_true (Nat.le_add_right x (listSum xs)), h⟩
    · intro ⟨_, h⟩; exact h

theorem mem_enumPartBounded (lo : Nat) (hlo : 1 ≤ lo) :
    ∀ n ub l, l ∈ enumPartBounded lo n ub ↔
      isWeaklyDecLe ub l = true ∧ allGe lo l = true ∧ listSum l = n := by
  intro n ub
  induction n, ub using enumPartBounded.induct lo with
  | case1 ub =>
    intro l
    simp only [enumPartBounded, List.mem_singleton]
    constructor
    · rintro rfl; simp [isWeaklyDecLe, allGe]
    · intro ⟨_, hge, hsum⟩
      cases l with
      | nil => rfl
      | cons x xs =>
        simp only [allGe, Bool.and_eq_true, decide_eq_true_eq] at hge
        simp only [listSum] at hsum
        omega
  | case2 n =>
    intro l
    simp only [enumPartBounded, List.not_mem_nil, false_iff]
    intro ⟨hdec, hge, hsum⟩
    cases l with
    | nil => simp at hsum
    | cons x xs =>
      simp only [isWeaklyDecLe, allGe, Bool.and_eq_true, decide_eq_true_eq] at hdec hge
      omega
  | case3 n ub hlt =>
    intro l
    simp only [enumPartBounded, hlt, ↓reduceIte, List.not_mem_nil, false_iff]
    intro ⟨hdec, hge, hsum⟩
    cases l with
    | nil => simp at hsum
    | cons x xs =>
      simp only [isWeaklyDecLe, allGe, Bool.and_eq_true, decide_eq_true_eq] at hdec hge
      omega
  | case4 n ub hlt ih_with ih_without =>
    intro l
    simp only [enumPartBounded, hlt, ↓reduceIte, List.mem_append]
    constructor
    · intro h
      rcases h with h1 | h2
      · split at h1
        · rename_i hle
          rcases List.mem_map.mp h1 with ⟨rest, hrest, rfl⟩
          have ⟨hdec, hge, hsum⟩ := (ih_with hle rest).mp hrest
          refine ⟨?_, ?_, ?_⟩
          · simp [isWeaklyDecLe, hdec]
          · simp only [allGe, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hge⟩
          · simp only [listSum]; omega
        · simp at h1
      · have ⟨hdec, hge, hsum⟩ := (ih_without l).mp h2
        exact ⟨isWeaklyDecLe_mono (Nat.le_succ ub) hdec, hge, hsum⟩
    · intro ⟨hdec, hge, hsum⟩
      cases l with
      | nil => simp at hsum
      | cons x xs =>
        simp only [isWeaklyDecLe, allGe, Bool.and_eq_true, decide_eq_true_eq] at hdec hge
        by_cases hxeq : x = ub + 1
        · subst hxeq
          left
          have hle : ub + 1 ≤ n + 1 := by simp only [listSum] at hsum; omega
          simp only [hle, ↓reduceIte, List.mem_map]
          refine ⟨xs, (ih_with hle xs).mpr ⟨hdec.2, hge.2, ?_⟩, rfl⟩
          simp only [listSum] at hsum; omega
        · right
          have hxle : x ≤ ub := by omega
          exact (ih_without (x :: xs)).mpr ⟨by simp [isWeaklyDecLe, hxle, hdec.2],
            by simp [allGe, hge.1, hge.2], hsum⟩

theorem nodup_enumPartBounded (lo : Nat) (hlo : 1 ≤ lo) :
    ∀ n ub, (enumPartBounded lo n ub).Nodup := by
  intro n ub
  induction n, ub using enumPartBounded.induct lo with
  | case1 ub => simp [enumPartBounded]
  | case2 n => simp [enumPartBounded]
  | case3 n ub hlt => simp [enumPartBounded, hlt]
  | case4 n ub hlt ih_with ih_without =>
    simp only [enumPartBounded, hlt, ↓reduceIte, List.nodup_append]
    refine ⟨?_, ih_without, ?_⟩
    · split
      · rename_i hle
        exact nodup_map_of_inj (ih_with hle) (fun _ _ heq => (List.cons.inj heq).2)
      · simp
    · intro l₁ h₁ l₂ h₂ heq
      subst heq
      split at h₁
      · rename_i hle
        rcases List.mem_map.mp h₁ with ⟨rest, _, rfl⟩
        have ⟨hdec, _, _⟩ := (mem_enumPartBounded lo hlo (n + 1) ub ((ub + 1) :: rest)).mp h₂
        simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec
        omega
      · simp at h₁

theorem mem_enumPartitions (m : Nat) (l : List Nat) :
    l ∈ enumPartitions m ↔ isPartition m l = true := by
  rw [enumPartitions, mem_enumPartBounded 1 (Nat.le_refl 1)]
  simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hdec, hge, hsum⟩
    refine ⟨⟨?_, hge⟩, hsum⟩
    rw [isWeaklyDec_iff_le_sum, hsum]; exact hdec
  · intro ⟨⟨hdec, hge⟩, hsum⟩
    refine ⟨?_, hge, hsum⟩
    rw [isWeaklyDec_iff_le_sum, hsum] at hdec; exact hdec

theorem mem_enumPartitionsGe2 (m : Nat) (l : List Nat) :
    l ∈ enumPartitionsGe2 m ↔ isPartitionGe2 m l = true := by
  rw [enumPartitionsGe2, mem_enumPartBounded 2 (by omega)]
  simp only [isPartitionGe2, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hdec, hge, hsum⟩
    refine ⟨⟨?_, hge⟩, hsum⟩
    rw [isWeaklyDec_iff_le_sum, hsum]; exact hdec
  · intro ⟨⟨hdec, hge⟩, hsum⟩
    refine ⟨?_, hge, hsum⟩
    rw [isWeaklyDec_iff_le_sum, hsum] at hdec; exact hdec

theorem nodup_enumPartitions (m : Nat) : (enumPartitions m).Nodup :=
  nodup_enumPartBounded 1 (Nat.le_refl 1) m m

theorem nodup_enumPartitionsGe2 (m : Nat) : (enumPartitionsGe2 m).Nodup :=
  nodup_enumPartBounded 2 (by omega) m m

theorem nodup_enumQOdEuA (n : Nat) : (enumQOdEuA n).Nodup :=
  (nodup_enumPartitionsGe2 n).filter _

theorem nodup_enumQEuOdA (n : Nat) : (enumQEuOdA n).Nodup :=
  (nodup_enumPartitionsGe2 n).filter _

theorem mem_enumQOdEuA (n : Nat) (l : List Nat) :
    l ∈ enumQOdEuA n ↔ isQOdEuA n l = true := by
  rw [enumQOdEuA, mem_filter_iff, mem_enumPartitionsGe2]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    simp only [isQOdEuA, isPartitionGe2, Bool.and_eq_true] at h ⊢
    exact h.1.1.1

theorem mem_enumQEuOdA (n : Nat) (l : List Nat) :
    l ∈ enumQEuOdA n ↔ isQEuOdA n l = true := by
  rw [enumQEuOdA, mem_filter_iff, mem_enumPartitionsGe2]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    simp only [isQEuOdA, isPartitionGe2, Bool.and_eq_true] at h ⊢
    exact h.1.1

end AlanaziPart1
