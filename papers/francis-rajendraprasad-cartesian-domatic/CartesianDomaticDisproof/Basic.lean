namespace CartesianDomaticDisproof

/-- A finite simple graph on vertex type `V`, enumerated by a duplicate-free list `verts`. -/
structure SimpleGraph (V : Type) where
  verts : List V
  verts_nodup : verts.Nodup
  verts_mem : ∀ v : V, v ∈ verts
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- A graph has no isolated vertices if every vertex has at least one neighbor. -/
def NoIsolated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.adj v u = true

/-- A predicate `S` is a dominating set if every vertex is in `S` or adjacent to a vertex in `S`. -/
def IsDominatingSet {V : Type} (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ v : V, S v ∨ ∃ u : V, G.adj v u = true ∧ S u

/-- A predicate `S` is a total dominating set if every vertex is adjacent to a vertex in `S`. -/
def IsTotalDominatingSet {V : Type} (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ v : V, ∃ u : V, G.adj v u = true ∧ S u

/-- A domatic `k`-coloring assigns each vertex a color in `Fin k` so that every closed
    neighborhood contains all `k` colors. -/
def IsDomaticColoring {V : Type} (G : SimpleGraph V) (k : Nat) (col : V → Fin k) : Prop :=
  ∀ v : V, ∀ c : Fin k, ∃ u : V, (u = v ∨ G.adj v u = true) ∧ col u = c

/-- A total domatic `k`-coloring assigns each vertex a color in `Fin k` so that every open
    neighborhood contains all `k` colors. -/
def IsTotalDomaticColoring {V : Type} (G : SimpleGraph V) (k : Nat) (col : V → Fin k) : Prop :=
  ∀ v : V, ∀ c : Fin k, ∃ u : V, G.adj v u = true ∧ col u = c

/-- `G` has exact domatic number `d`. -/
def HasDomaticExact {V : Type} (G : SimpleGraph V) (d : Nat) : Prop :=
  (∃ col : V → Fin d, IsDomaticColoring G d col) ∧
  (∀ k : Nat, ∀ col : V → Fin k, IsDomaticColoring G k col → k ≤ d)

/-- `G` has exact total domatic number `d`. -/
def HasTotalDomaticExact {V : Type} (G : SimpleGraph V) (d : Nat) : Prop :=
  (∃ col : V → Fin d, IsTotalDomaticColoring G d col) ∧
  (∀ k : Nat, ∀ col : V → Fin k, IsTotalDomaticColoring G k col → k ≤ d)

theorem isTotalDomaticColoring_implies_isDomaticColoring {V : Type} {G : SimpleGraph V}
    {k : Nat} {col : V → Fin k} (h : IsTotalDomaticColoring G k col) :
    IsDomaticColoring G k col := by
  intro v c
  obtain ⟨u, hadj, hcol⟩ := h v c
  exact ⟨u, Or.inr hadj, hcol⟩

theorem colorClass_isDominatingSet {V : Type} {G : SimpleGraph V}
    {k : Nat} {col : V → Fin k} (h : IsDomaticColoring G k col) (c : Fin k) :
    IsDominatingSet G (fun v => col v = c) := by
  intro v
  obtain ⟨u, huv, hcol⟩ := h v c
  cases huv with
  | inl heq =>
    subst heq
    exact Or.inl hcol
  | inr hadj =>
    exact Or.inr ⟨u, hadj, hcol⟩

/-! ### List Helpers for Counting and Cartesian Products -/

theorem nodup_map_pair_right {V W : Type} (v : V) {l : List W} (hl : l.Nodup) :
    (l.map (fun w => (v, w))).Nodup := by
  induction l with
  | nil => simp
  | cons w ws ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨w', hw', heq⟩ := hmem
      cases heq
      exact hl.1 hw'
    · exact ih hl.2

theorem nodup_flatMap_prod {V W : Type} {lV : List V} {lW : List W}
    (hV : lV.Nodup) (hW : lW.Nodup) :
    (lV.flatMap (fun v => lW.map (fun w => (v, w)))).Nodup := by
  induction lV with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hV
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨nodup_map_pair_right v hW, ih hV.2, ?_⟩
    intro p hp1 q hp2 heq
    subst heq
    rw [List.mem_map] at hp1
    obtain ⟨w, _, rfl⟩ := hp1
    rw [List.mem_flatMap] at hp2
    obtain ⟨v', hv', hp2'⟩ := hp2
    rw [List.mem_map] at hp2'
    obtain ⟨w', _, heq'⟩ := hp2'
    cases heq'
    exact hV.1 hv'

theorem length_flatMap_prod {V W : Type} (lV : List V) (lW : List W) :
    (lV.flatMap (fun v => lW.map (fun w => (v, w)))).length = lV.length * lW.length := by
  induction lV with
  | nil => simp
  | cons v vs ih =>
    simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Cartesian product `G □ H` of two finite simple graphs. -/
def cartesianProd {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  verts := G.verts.flatMap (fun v => H.verts.map (fun w => (v, w)))
  verts_nodup := nodup_flatMap_prod G.verts_nodup H.verts_nodup
  verts_mem := fun ⟨v, w⟩ => by
    rw [List.mem_flatMap]
    exact ⟨v, G.verts_mem v, List.mem_map.mpr ⟨w, H.verts_mem w, rfl⟩⟩
  adj := fun ⟨v1, w1⟩ ⟨v2, w2⟩ =>
    (decide (v1 = v2) && H.adj w1 w2) || (G.adj v1 v2 && decide (w1 = w2))
  symm := fun ⟨v1, w1⟩ ⟨v2, w2⟩ => by
    dsimp only
    have hv : decide (v1 = v2) = decide (v2 = v1) := by
      by_cases h : v1 = v2
      · subst h; simp
      · have h' : v2 ≠ v1 := fun h2 => h h2.symm
        simp [h, h']
    have hw : decide (w1 = w2) = decide (w2 = w1) := by
      by_cases h : w1 = w2
      · subst h; simp
      · have h' : w2 ≠ w1 := fun h2 => h h2.symm
        simp [h, h']
    rw [hv, hw, G.symm v1 v2, H.symm w1 w2]
  loopless := fun ⟨v, w⟩ => by
    simp [G.loopless v, H.loopless w]

theorem cartesianProd_adj_iff {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v1 v2 : V) (w1 w2 : W) :
    (cartesianProd G H).adj (v1, w1) (v2, w2) = true ↔
      (v1 = v2 ∧ H.adj w1 w2 = true) ∨ (G.adj v1 v2 = true ∧ w1 = w2) := by
  simp [cartesianProd]

/-! ### Counting Lemmas and Pigeonhole Upper Bound -/

theorem sum_map_eq_zero_of_not_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∉ l → (l.map (fun x => if a = x then 1 else 0)).sum = 0 := by
  intro l hnotin
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hne : a ≠ y := fun h => hnotin (h ▸ List.mem_cons_self)
    have hnotin' : a ∉ ys := fun h => hnotin (List.mem_cons_of_mem y h)
    simp [hne, ih hnotin']

theorem sum_map_eq_one_of_mem_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → a ∈ l →
      (l.map (fun x => if a = x then 1 else 0)).sum = 1 := by
  intro l hnd hmem
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hax : a = x
    · subst hax
      simp [sum_map_eq_zero_of_not_mem a hnd.1]
    · have hmem' : a ∈ xs := by
        cases List.mem_cons.mp hmem with
        | inl heq => exact absurd heq hax
        | inr h => exact h
      simp [hax, ih hnd.2 hmem']

theorem sum_filter_fin {V : Type} (L : List V) (k : Nat) (col : V → Fin k) :
    ((List.finRange k).map (fun c => (L.filter (fun v => decide (col v = c))).length)).sum =
      L.length := by
  induction L with
  | nil =>
    have hzero : ∀ l : List (Fin k), (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with
      | nil => simp
      | cons _ xs ih => simp [ih]
    simpa using hzero (List.finRange k)
  | cons x xs ih =>
    have hsplit : ∀ l : List (Fin k),
        (l.map (fun c => ((x :: xs).filter (fun v => decide (col v = c))).length)).sum =
        (l.map (fun c => if col x = c then 1 else 0)).sum +
        (l.map (fun c => (xs.filter (fun v => decide (col v = c))).length)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons c cs ihc =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihc]
        simp only [List.filter_cons]
        by_cases hxc : col x = c
        · simp only [hxc, decide_true, List.length_cons, ↓reduceIte]
          omega
        · simp only [hxc, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
    rw [hsplit (List.finRange k), ih]
    have hone := sum_map_eq_one_of_mem_nodup (col x) (List.nodup_finRange k) (List.mem_finRange (col x))
    rw [hone]
    simp [Nat.add_comm]

theorem mul_le_sum_map {α : Type} (f : α → Nat) (m : Nat) :
    ∀ l : List α, (∀ x ∈ l, m ≤ f x) → l.length * m ≤ (l.map f).sum := by
  intro l hle
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx : m ≤ f x := hle x List.mem_cons_self
    have hxs : xs.length * m ≤ (xs.map f).sum :=
      ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    rw [Nat.succ_mul]
    omega

/-- Pigeonhole bound: if every color class of a domatic `k`-coloring has size at least `γ`,
    then `k * γ ≤ |V(G)|`. -/
theorem domatic_mul_le_card {V : Type} (G : SimpleGraph V) (k γ : Nat) (col : V → Fin k)
    (hγ : ∀ c : Fin k, γ ≤ (G.verts.filter (fun v => decide (col v = c))).length) :
    k * γ ≤ G.verts.length := by
  have h1 := mul_le_sum_map
    (fun c : Fin k => (G.verts.filter (fun v => decide (col v = c))).length)
    γ (List.finRange k) (fun c _ => hγ c)
  rw [List.length_finRange, sum_filter_fin] at h1
  exact h1

/-- If `A` is duplicate-free and every element of `A` belongs to `B`, then `A.length ≤ B.length`. -/
theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro B _ _; simp
  | cons a as ih =>
    intro B hnd hsub
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen : as.length ≤ (B.erase a).length := ih hnd.2 hsub'
    have herase : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]
    omega

end CartesianDomaticDisproof
