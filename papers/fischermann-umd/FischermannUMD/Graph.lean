/-
  FischermannUMD/Graph.lean
  Basic finite simple graph definitions, finite counting over `Fin n`,
  dominating sets, unique minimum dominating sets, and edge/non-edge
  partition identities. Pure Lean 4.36.0 (zero Mathlib).
-/

namespace FischermannUMD

/-! ### Finite Summation & Counting over `Fin n` -/

def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumList (a :: t) f = f a + sumList t f := by
  unfold sumList
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift t f (f a)

theorem sumList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    sumList (l₁ ++ l₂) f = sumList l₁ f + sumList l₂ f := by
  induction l₁ with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [List.cons_append, sumList_cons, ih, Nat.add_assoc]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, ih]
    omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, ih, Nat.mul_add]

theorem sumList_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  have h1 := sumList_le l f g (fun x hx => Nat.le_of_eq (h x hx))
  have h2 := sumList_le l g f (fun x hx => Nat.le_of_eq (h x hx).symm)
  omega

theorem sumList_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
    sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumList_nil]
    have : sumList l₂ (fun _ => 0) = 0 := by rw [sumList_const]; simp
    exact this.symm
  | cons a t ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem sumList_ge_of_mem {α : Type} (l : List α) (f : α → Nat) {a : α} (ha : a ∈ l) :
    f a ≤ sumList l f := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rw [sumList_cons]
    cases ha with
    | head => omega
    | tail _ h => have := ih h; omega

theorem sumList_gt_of_mem {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) {a : α} (ha : a ∈ l) (hlt : f a < g a) :
    sumList l f < sumList l g := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    simp only [sumList_cons]
    cases ha with
    | head =>
      have ht := sumList_le t f g (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      omega
    | tail _ h =>
      have hb := hle b (List.mem_cons_self ..)
      have ht := ih (fun x hx => hle x (List.mem_cons_of_mem b hx)) h
      omega

theorem sumList_eq_zero_iff {α : Type} (l : List α) (f : α → Nat) :
    sumList l f = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, Nat.add_eq_zero_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, ht⟩ x (rfl | hx)
      · exact ha
      · exact ht x hx
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

/-! ### `sumFin` and `cardBool` -/

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumList (List.finRange n) f

def boolNat (b : Bool) : Nat := if b then 1 else 0

def cardBool {n : Nat} (S : Fin n → Bool) : Nat :=
  sumFin (fun v => boolNat (S v))

theorem mem_finRange {n : Nat} (v : Fin n) : v ∈ List.finRange n :=
  List.mem_finRange v

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun v => f v + g v) = sumFin f + sumFin g :=
  sumList_add (List.finRange n) f g

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c := by
  unfold sumFin
  rw [sumList_const, List.length_finRange]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun v => c * f v) = c * sumFin f :=
  sumList_mul_left (List.finRange n) c f

theorem sumFin_le {n : Nat} (f g : Fin n → Nat) (h : ∀ v, f v ≤ g v) :
    sumFin f ≤ sumFin g :=
  sumList_le (List.finRange n) f g (fun v _ => h v)

theorem sumFin_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ v, f v = g v) :
    sumFin f = sumFin g :=
  sumList_congr (List.finRange n) f g (fun v _ => h v)

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFin (fun u => sumFin (fun v => f u v)) =
    sumFin (fun v => sumFin (fun u => f u v)) :=
  sumList_comm (List.finRange n) (List.finRange m) f

theorem sumFin_ge_at {n : Nat} (f : Fin n → Nat) (v : Fin n) :
    f v ≤ sumFin f :=
  sumList_ge_of_mem (List.finRange n) f (mem_finRange v)

theorem sumFin_gt_of_exists {n : Nat} (f g : Fin n → Nat)
    (hle : ∀ v, f v ≤ g v) (v : Fin n) (hlt : f v < g v) :
    sumFin f < sumFin g :=
  sumList_gt_of_mem (List.finRange n) f g (fun u _ => hle u) (mem_finRange v) hlt

theorem sumFin_single {n : Nat} (u : Fin n) (c : Nat) :
    sumFin (fun v => if v == u then c else 0) = c := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : u ∈ List.finRange n := mem_finRange u
  suffices ∀ (l : List (Fin n)), l.Nodup → u ∈ l →
      sumList l (fun v => if v == u then c else 0) = c from
    this (List.finRange n) hnodup hmem
  intro l hnd hm
  induction l with
  | nil => cases hm
  | cons a t ih =>
    rw [sumList_cons]
    rw [List.nodup_cons] at hnd
    cases hm with
    | head =>
      have ht0 : sumList t (fun v => if v == u then c else 0) = 0 := by
        rw [sumList_eq_zero_iff]
        intro x hx
        have hne : x ≠ u := fun heq => hnd.1 (heq ▸ hx)
        simp [hne]
      rw [ht0]
      simp
    | tail _ hmt =>
      have hne : a ≠ u := fun heq => hnd.1 (heq ▸ hmt)
      have ha0 : (if a == u then c else 0) = 0 := by simp [hne]
      rw [ha0, Nat.zero_add]
      exact ih hnd.2 hmt

theorem cardBool_compl {n : Nat} (S : Fin n → Bool) :
    cardBool S + cardBool (fun v => !S v) = n := by
  unfold cardBool
  rw [← sumFin_add]
  have : sumFin (fun v => boolNat (S v) + boolNat (!S v)) = sumFin (fun _ : Fin n => 1) := by
    apply sumFin_congr
    intro v
    cases S v <;> rfl
  rw [this, sumFin_const, Nat.mul_one]

theorem cardBool_le_n {n : Nat} (S : Fin n → Bool) : cardBool S ≤ n := by
  have := cardBool_compl S; omega

theorem cardBool_le_of_imp {n : Nat} (S T : Fin n → Bool)
    (h : ∀ v, S v = true → T v = true) : cardBool S ≤ cardBool T := by
  apply sumFin_le
  intro v
  cases hs : S v with
  | false => simp [boolNat]
  | true => simp [boolNat, h v hs]

theorem cardBool_eq_of_iff {n : Nat} (S T : Fin n → Bool)
    (h : ∀ v, S v = T v) : cardBool S = cardBool T := by
  apply sumFin_congr
  intro v
  rw [h v]

theorem cardBool_disjoint_or {n : Nat} (S T : Fin n → Bool)
    (hdisj : ∀ v, S v = true → T v = false) :
    cardBool (fun v => S v || T v) = cardBool S + cardBool T := by
  unfold cardBool
  rw [← sumFin_add]
  apply sumFin_congr
  intro v
  cases hs : S v with
  | false => simp [boolNat, hs]
  | true =>
    have ht := hdisj v hs
    simp [boolNat, hs, ht]

theorem cardBool_insert {n : Nat} (S : Fin n → Bool) (u : Fin n) (hu : S u = false) :
    cardBool (fun v => S v || (v == u)) = cardBool S + 1 := by
  rw [cardBool_disjoint_or]
  · congr 1
    unfold cardBool boolNat
    exact sumFin_single u 1
  · intro v hv
    cases h : (v == u) with
    | false => rfl
    | true =>
      have : v = u := eq_of_beq h
      rw [this, hu] at hv
      cases hv

theorem cardBool_erase {n : Nat} (S : Fin n → Bool) (u : Fin n) (hu : S u = true) :
    cardBool (fun v => S v && !(v == u)) + 1 = cardBool S := by
  have h1 : ∀ v, S v = ((S v && !(v == u)) || (v == u)) := by
    intro v
    by_cases hv : v = u
    · subst hv; simp [hu]
    · have : (v == u) = false := beq_false_of_ne hv
      simp [this]
  rw [cardBool_eq_of_iff S _ h1]
  rw [cardBool_insert (fun v => S v && !(v == u)) u (by simp)]

theorem cardBool_pos_iff {n : Nat} (S : Fin n → Bool) :
    0 < cardBool S ↔ ∃ v, S v = true := by
  constructor
  · intro hpos
    match Classical.em (∃ v, S v = true) with
    | Or.inl hex => exact hex
    | Or.inr hnone =>
      have h0 : cardBool S = 0 := by
        unfold cardBool sumFin
        rw [sumList_eq_zero_iff]
        intro v _
        cases hs : S v with
        | false => rfl
        | true => exact False.elim (hnone ⟨v, hs⟩)
      omega
  · rintro ⟨v, hv⟩
    have := sumFin_ge_at (fun u => boolNat (S u)) v
    simp only [hv, boolNat] at this
    exact this

theorem exists_ne_of_cardBool_ge_two {n : Nat} (S : Fin n → Bool)
    (h : cardBool S ≥ 2) (u : Fin n) : ∃ v, S v = true ∧ v ≠ u := by
  let S' : Fin n → Bool := fun v => S v && !(v == u)
  have hpos : 0 < cardBool S' := by
    cases hu : S u with
    | false =>
      have heq : cardBool S' = cardBool S := by
        apply cardBool_eq_of_iff
        intro v
        by_cases hv : v = u
        · subst hv; simp [S', hu]
        · simp [S', beq_false_of_ne hv]
      omega
    | true =>
      have her := cardBool_erase S u hu
      have heq : cardBool S' = cardBool (fun v => S v && !(v == u)) := rfl
      omega
  obtain ⟨v, hv⟩ := (cardBool_pos_iff S').mp hpos
  simp only [S', Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
  exact ⟨v, hv.1, hv.2⟩

theorem cardBool_ge_two_of_ne {n : Nat} (S : Fin n → Bool) {u v : Fin n}
    (hu : S u = true) (hv : S v = true) (hne : u ≠ v) : cardBool S ≥ 2 := by
  have h1 := cardBool_erase S u hu
  have hpos : 0 < cardBool (fun w => S w && !(w == u)) := by
    rw [cardBool_pos_iff]
    exact ⟨v, by simp [hv, beq_false_of_ne hne.symm]⟩
  omega

/-! ### Finite Simple Graphs -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace SimpleGraph

variable {n : Nat}

def noIsolated (G : SimpleGraph n) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, G.adj u v = true

def isDominatingSet (G : SimpleGraph n) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, D v = true ∨ ∃ d : Fin n, D d = true ∧ G.adj d v = true

def isUniqueMinDomSet (G : SimpleGraph n) (D : Fin n → Bool) : Prop :=
  G.isDominatingSet D ∧
  ∀ D' : Fin n → Bool, G.isDominatingSet D' →
    (cardBool D' < cardBool D → False) ∧
    (cardBool D' = cardBool D → D' = D)

/-! ### Ordered Edge & Non-Edge Counts -/

/-- Number of unordered edges `{(u, v) : u < v, adj u v}`. -/
def edgeCount (G : SimpleGraph n) : Nat :=
  sumFin (fun u => sumFin (fun v => if u.val < v.val && G.adj u v then 1 else 0))

/-- Number of ordered adjacent pairs `(u, v)` (= `2 * edgeCount G`). -/
def twoEdgeCount (G : SimpleGraph n) : Nat :=
  sumFin (fun u => sumFin (fun v => boolNat (G.adj u v)))

/-- Number of ordered adjacent pairs inside subset `S`. -/
def twoEdgesIn (G : SimpleGraph n) (S : Fin n → Bool) : Nat :=
  sumFin (fun u => sumFin (fun v => if S u && S v && G.adj u v then 1 else 0))

/-- Number of ordered distinct non-adjacent pairs inside subset `S`. -/
def twoNonEdgesIn (G : SimpleGraph n) (S : Fin n → Bool) : Nat :=
  sumFin (fun u => sumFin (fun v => if S u && S v && !(u == v) && !G.adj u v then 1 else 0))

/-- Number of ordered adjacent pairs `(u, v)` with `u ∈ X` and `v ∈ Y`. -/
def crossEdges (G : SimpleGraph n) (X Y : Fin n → Bool) : Nat :=
  sumFin (fun u => sumFin (fun v => if X u && Y v && G.adj u v then 1 else 0))

/-- Number of ordered distinct non-adjacent pairs `(u, v)` with `u ∈ X` and `v ∈ Y`. -/
def crossNonEdges (G : SimpleGraph n) (X Y : Fin n → Bool) : Nat :=
  sumFin (fun u => sumFin (fun v => if X u && Y v && !(u == v) && !G.adj u v then 1 else 0))

theorem twoEdgeCount_eq_two_mul_edgeCount (G : SimpleGraph n) :
    G.twoEdgeCount = 2 * G.edgeCount := by
  have h1 : G.edgeCount =
      sumFin (fun u => sumFin (fun v => if v.val < u.val && G.adj u v then 1 else 0)) := by
    unfold edgeCount
    rw [sumFin_comm]
    apply sumFin_congr; intro u
    apply sumFin_congr; intro v
    rw [G.symm v u]
  have h2 : G.twoEdgeCount = G.edgeCount +
      sumFin (fun u => sumFin (fun v => if v.val < u.val && G.adj u v then 1 else 0)) := by
    unfold twoEdgeCount edgeCount
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    cases hadj : G.adj u v with
    | false => simp [boolNat]
    | true =>
      have hne : u.val ≠ v.val := by
        intro heq
        have : u = v := Fin.ext heq
        rw [this, G.loopless] at hadj
        cases hadj
      by_cases hlt : u.val < v.val
      · have hgt : ¬(v.val < u.val) := by omega
        simp [boolNat, hlt, hgt]
      · have hgt : v.val < u.val := by omega
        simp [boolNat, hlt, hgt]
  omega

theorem twoEdgesIn_add_twoNonEdgesIn (G : SimpleGraph n) (S : Fin n → Bool) :
    G.twoEdgesIn S + G.twoNonEdgesIn S = cardBool S * (cardBool S - 1) := by
  have hsum : G.twoEdgesIn S + G.twoNonEdgesIn S =
      sumFin (fun u => sumFin (fun v => if S u && S v && !(u == v) then 1 else 0)) := by
    unfold twoEdgesIn twoNonEdgesIn
    rw [← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add]
    apply sumFin_congr; intro v
    by_cases hsu : S u = true
    · by_cases hsv : S v = true
      · by_cases heq : u = v
        · subst heq; simp [hsu, G.loopless]
        · have hbeq : (u == v) = false := beq_false_of_ne heq
          cases G.adj u v <;> simp [hsu, hsv, hbeq]
      · simp [hsv]
    · simp [hsu]
  rw [hsum]
  have hinner : ∀ u : Fin n,
      sumFin (fun v => if S u && S v && !(u == v) then 1 else 0) =
      if S u then cardBool S - 1 else 0 := by
    intro u
    cases hsu : S u with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [sumFin_congr _ (fun _ => 0) (fun _ => rfl), sumFin_const, Nat.mul_zero]
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      have herase := cardBool_erase S u hsu
      have hcongr : sumFin (fun v => if S v && !(u == v) then 1 else 0) =
          cardBool (fun v => S v && !(v == u)) := by
        unfold cardBool
        apply sumFin_congr; intro v
        by_cases h : v = u
        · subst h; simp [boolNat]
        · simp [boolNat, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      rw [hcongr]
      omega
  rw [sumFin_congr _ _ hinner]
  have hmul : sumFin (fun u => if S u then cardBool S - 1 else 0) =
      sumFin (fun u => boolNat (S u) * (cardBool S - 1)) := by
    apply sumFin_congr; intro u
    cases S u <;> simp [boolNat]
  rw [hmul]
  have hpull : sumFin (fun u => boolNat (S u) * (cardBool S - 1)) =
      sumFin (fun u => (cardBool S - 1) * boolNat (S u)) := by
    apply sumFin_congr; intro u; exact Nat.mul_comm _ _
  rw [hpull, sumFin_mul_left, Nat.mul_comm]
  rfl

theorem crossEdges_symm (G : SimpleGraph n) (X Y : Fin n → Bool) :
    G.crossEdges X Y = G.crossEdges Y X := by
  unfold crossEdges
  rw [sumFin_comm]
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  rw [G.symm v u, Bool.and_comm (X v) (Y u)]

theorem crossNonEdges_symm (G : SimpleGraph n) (X Y : Fin n → Bool) :
    G.crossNonEdges X Y = G.crossNonEdges Y X := by
  unfold crossNonEdges
  rw [sumFin_comm]
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  rw [G.symm v u, Bool.and_comm (X v) (Y u)]
  by_cases h : u = v
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem twoEdgeCount_partition (G : SimpleGraph n) (D : Fin n → Bool) :
    G.twoEdgeCount =
      G.twoEdgesIn D + 2 * G.crossEdges D (fun v => !D v) + G.twoEdgesIn (fun v => !D v) := by
  have hsym := G.crossEdges_symm D (fun v => !D v)
  have h : G.twoEdgeCount =
      G.twoEdgesIn D + G.crossEdges D (fun v => !D v) +
      G.crossEdges (fun v => !D v) D + G.twoEdgesIn (fun v => !D v) := by
    unfold twoEdgeCount twoEdgesIn crossEdges
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro v
    cases hdu : D u <;> cases hdv : D v <;> cases hadj : G.adj u v <;> simp [boolNat, hdu, hdv]
  omega

theorem twoNonEdgesIn_partition (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hdisj : ∀ v, X v = true → Y v = false) :
    G.twoNonEdgesIn (fun v => X v || Y v) =
      G.twoNonEdgesIn X + 2 * G.crossNonEdges X Y + G.twoNonEdgesIn Y := by
  have hsym := G.crossNonEdges_symm X Y
  have h : G.twoNonEdgesIn (fun v => X v || Y v) =
      G.twoNonEdgesIn X + G.crossNonEdges X Y +
      G.crossNonEdges Y X + G.twoNonEdgesIn Y := by
    unfold twoNonEdgesIn crossNonEdges
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro v
    cases hxu : X u <;> cases hxv : X v
    · cases hyu : Y u <;> cases hyv : Y v <;> simp [hxu, hxv, hyu, hyv]
    · have hyv := hdisj v hxv
      cases hyu : Y u <;> simp [hxu, hxv, hyu, hyv]
    · have hyu := hdisj u hxu
      cases hyv : Y v <;> simp [hxu, hxv, hyu, hyv]
    · have hyu := hdisj u hxu
      have hyv := hdisj v hxv
      simp [hxu, hxv, hyu, hyv]
  omega

theorem twoEdgesIn_le_card_mul (G : SimpleGraph n) (S : Fin n → Bool) :
    G.twoEdgesIn S ≤ cardBool S * (cardBool S - 1) := by
  have := G.twoEdgesIn_add_twoNonEdgesIn S
  omega

end SimpleGraph

end FischermannUMD
