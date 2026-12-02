/-
  WellIndumatchedGirth11/Basic.lean

  Core definitions and general lemmas for finite simple graphs, reachability,
  simple cycles, girth, induced matchings, well-indumatched graphs, maximal
  extension, and heredity under closed-neighborhood deletion and connected
  component restriction.

  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

namespace WellIndumatchedGirth11

/-- A finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

namespace SimpleGraph

variable {n : Nat}

theorem adj_ne (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [G.loopless] at h
  cases h

theorem adj_comm (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v = true) :
    G.adj v u = true := by
  rw [G.symm]
  exact h

theorem adj_false_comm (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v = false) :
    G.adj v u = false := by
  rw [G.symm]
  exact h

/-- Reachability in `G` defined inductively by single-edge steps. -/
inductive Reachable (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

theorem Reachable.trans {G : SimpleGraph n} {u v w : Fin n}
    (h₁ : Reachable G u v) (h₂ : Reachable G v w) : Reachable G u w := by
  induction h₁ with
  | refl => exact h₂
  | step hadj _ ih => exact Reachable.step hadj (ih h₂)

theorem Reachable.symm {G : SimpleGraph n} {u v : Fin n}
    (h : Reachable G u v) : Reachable G v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih =>
    exact ih.trans (Reachable.step (G.adj_comm hadj) (Reachable.refl _))

/-- A graph `G` is connected if every pair of vertices is mutually reachable. -/
def Connected (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

/-- A simple cycle of length `k ≥ 3` in `G`. -/
def IsCycle (G : SimpleGraph n) (k : Nat) (_hk : 3 ≤ k) (v : Fin k → Fin n) : Prop :=
  (∀ i j : Fin k, v i = v j → i = j) ∧
  (∀ i : Fin k, G.adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = true)

/-- `G` has girth `g ≥ 3` if it contains a `g`-cycle and no cycle of length `< g`. -/
def HasGirth (G : SimpleGraph n) (g : Nat) (hg : 3 ≤ g) : Prop :=
  (∃ v : Fin g → Fin n, IsCycle G g hg v) ∧
  (∀ k (hk : 3 ≤ k), k < g → ¬ ∃ v : Fin k → Fin n, IsCycle G k hk v)

/-- Shorthand for girth 11. -/
def HasGirth11 (G : SimpleGraph n) : Prop :=
  HasGirth G 11 (by omega)

/-- Two edges `e₁, e₂` are vertex-disjoint and have no edge between their endpoints. -/
def EdgeDisjointNonAdj (G : SimpleGraph n) (e₁ e₂ : Fin n × Fin n) : Prop :=
  e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧
  G.adj e₁.1 e₂.1 = false ∧ G.adj e₁.1 e₂.2 = false ∧
  G.adj e₁.2 e₂.1 = false ∧ G.adj e₁.2 e₂.2 = false

theorem EdgeDisjointNonAdj.symm {G : SimpleGraph n} {e₁ e₂ : Fin n × Fin n}
    (h : EdgeDisjointNonAdj G e₁ e₂) : EdgeDisjointNonAdj G e₂ e₁ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1.symm, h3.symm, h2.symm, h4.symm,
    G.adj_false_comm h5, G.adj_false_comm h7,
    G.adj_false_comm h6, G.adj_false_comm h8⟩

/-- An induced matching represented as a list of edges. -/
def IsInducedMatching (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2 = true) ∧ M.Pairwise (EdgeDisjointNonAdj G)

/-- Membership in the closed neighborhood `N[V(M)]` of an edge list `M`. -/
def inClosedNhd (G : SimpleGraph n) (M : List (Fin n × Fin n)) (x : Fin n) : Prop :=
  ∃ e ∈ M, x = e.1 ∨ x = e.2 ∨ G.adj x e.1 = true ∨ G.adj x e.2 = true

theorem not_inClosedNhd_iff {G : SimpleGraph n} {M : List (Fin n × Fin n)} {x : Fin n} :
    ¬ inClosedNhd G M x ↔
      ∀ e ∈ M, x ≠ e.1 ∧ x ≠ e.2 ∧ G.adj x e.1 = false ∧ G.adj x e.2 = false := by
  constructor
  · intro h e he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1; exact h ⟨e, he, Or.inl h1⟩
    · intro h2; exact h ⟨e, he, Or.inr (Or.inl h2)⟩
    · cases h3 : G.adj x e.1
      · rfl
      · exact False.elim (h ⟨e, he, Or.inr (Or.inr (Or.inl h3))⟩)
    · cases h4 : G.adj x e.2
      · rfl
      · exact False.elim (h ⟨e, he, Or.inr (Or.inr (Or.inr h4))⟩)
  · intro h ⟨e, he, hor⟩
    rcases h e he with ⟨h1, h2, h3, h4⟩
    rcases hor with rfl | rfl | h5 | h6
    · exact h1 rfl
    · exact h2 rfl
    · rw [h3] at h5; cases h5
    · rw [h4] at h6; cases h6

theorem inClosedNhd_append {G : SimpleGraph n} {M₁ M₂ : List (Fin n × Fin n)} {x : Fin n} :
    inClosedNhd G (M₁ ++ M₂) x ↔ inClosedNhd G M₁ x ∨ inClosedNhd G M₂ x := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl ⟨e, h1, h⟩
    · exact Or.inr ⟨e, h2, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, List.mem_append_left _ he, h⟩
    · exact ⟨e, List.mem_append_right _ he, h⟩

theorem isInducedMatching_cons {G : SimpleGraph n} {a b : Fin n} {M : List (Fin n × Fin n)} :
    IsInducedMatching G ((a, b) :: M) ↔
      G.adj a b = true ∧ IsInducedMatching G M ∧ ¬ inClosedNhd G M a ∧ ¬ inClosedNhd G M b := by
  constructor
  · rintro ⟨hadj, hpw⟩
    rw [List.pairwise_cons] at hpw
    refine ⟨hadj (a, b) (List.mem_cons_self ..),
      ⟨fun e he => hadj e (List.mem_cons_of_mem _ he), hpw.2⟩, ?_, ?_⟩
    · rw [not_inClosedNhd_iff]
      intro e he
      rcases hpw.1 e he with ⟨h1, h2, _, _, h5, h6, _, _⟩
      exact ⟨h1, h2, h5, h6⟩
    · rw [not_inClosedNhd_iff]
      intro e he
      rcases hpw.1 e he with ⟨_, _, h3, h4, _, _, h7, h8⟩
      exact ⟨h3, h4, h7, h8⟩
  · rintro ⟨hab, ⟨hadj, hpw⟩, ha, hb⟩
    rw [not_inClosedNhd_iff] at ha hb
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hab
      · exact hadj e he'
    · rw [List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro e he
      rcases ha e he with ⟨ha1, ha2, ha3, ha4⟩
      rcases hb e he with ⟨hb1, hb2, hb3, hb4⟩
      exact ⟨ha1, ha2, hb1, hb2, ha3, ha4, hb3, hb4⟩

theorem isInducedMatching_append {G : SimpleGraph n} {M₁ M₂ : List (Fin n × Fin n)} :
    IsInducedMatching G (M₁ ++ M₂) ↔
      IsInducedMatching G M₁ ∧ IsInducedMatching G M₂ ∧
      ∀ e ∈ M₁, ¬ inClosedNhd G M₂ e.1 ∧ ¬ inClosedNhd G M₂ e.2 := by
  induction M₁ with
  | nil =>
    simp [IsInducedMatching]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, isInducedMatching_cons, ih, inClosedNhd_append]
    constructor
    · rintro ⟨hab, ⟨hrest, hM₂, hrel⟩, hna, hnb⟩
      have hna1 : ¬ inClosedNhd G rest a := fun h => hna (Or.inl h)
      have hna2 : ¬ inClosedNhd G M₂ a := fun h => hna (Or.inr h)
      have hnb1 : ¬ inClosedNhd G rest b := fun h => hnb (Or.inl h)
      have hnb2 : ¬ inClosedNhd G M₂ b := fun h => hnb (Or.inr h)
      refine ⟨⟨hab, hrest, hna1, hnb1⟩, hM₂, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨hna2, hnb2⟩
      · exact hrel e he'
    · rintro ⟨⟨hab, hrest, hna1, hnb1⟩, hM₂, hrel⟩
      have h0 := hrel (a, b) (List.mem_cons_self ..)
      refine ⟨hab, ⟨hrest, hM₂, fun e he => hrel e (List.mem_cons_of_mem _ he)⟩, ?_, ?_⟩
      · rintro (h | h)
        · exact hna1 h
        · exact h0.1 h
      · rintro (h | h)
        · exact hnb1 h
        · exact h0.2 h

/-- An induced matching `M` is inclusion-wise maximal if no edge can be added to `M`. -/
def IsMaximalIM (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsInducedMatching G M ∧
  ∀ a b : Fin n, G.adj a b = true → inClosedNhd G M a ∨ inClosedNhd G M b

/-- A graph `G` is well-indumatched if all its maximal induced matchings have equal size. -/
def WellIndumatched (G : SimpleGraph n) : Prop :=
  ∀ M₁ M₂ : List (Fin n × Fin n), IsMaximalIM G M₁ → IsMaximalIM G M₂ → M₁.length = M₂.length

/-- Endpoints of an induced matching are pairwise distinct. -/
private theorem fst_nodup_of_im {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsInducedMatching G M) : (M.map Prod.fst).Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rw [isInducedMatching_cons] at hM
    rcases hM with ⟨_, hrest, hna, _⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hrest⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e, he, hfst⟩
    rw [not_inClosedNhd_iff] at hna
    exact (hna e he).1 hfst.symm

/-- Injectivity of indexing into a `Nodup` list. -/
theorem nodup_getElem_inj {α : Type} {L : List α} (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (h : L[i] = L[j]) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    match i, j with
    | 0, 0 => rfl
    | 0, j + 1 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
      exact False.elim (hnd.1 (h ▸ List.getElem_mem (by simp at hj; omega)))
    | i + 1, 0 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
      exact False.elim (hnd.1 (h.symm ▸ List.getElem_mem (by simp at hi; omega)))
    | i + 1, j + 1 =>
      simp only [List.getElem_cons_succ] at h
      have := ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) h
      omega

/-- A `Nodup` list contained in another list has length at most that of the second list. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {L₁ L₂ : List α}
    (hnd : L₁.Nodup) (hsub : ∀ x ∈ L₁, x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ∈ L₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hrest
    have hlen : (L₂.erase a).length + 1 = L₂.length := by
      have h1 := List.length_erase_of_mem ha
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- A `Nodup` list of elements in `Fin n` has length at most `n`. -/
theorem nodup_fin_length_le {n : Nat} {L : List (Fin n)} (hnd : L.Nodup) : L.length ≤ n := by
  have hle := nodup_length_le_of_subset hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using hle

theorem im_length_le {G : SimpleGraph n} {M : List (Fin n × Fin n)}
    (hM : IsInducedMatching G M) : M.length ≤ n := by
  have h := nodup_fin_length_le (fst_nodup_of_im hM)
  simpa [List.length_map] using h

/-- Every induced matching extends to a maximal induced matching. -/
theorem exists_maximal_extension (G : SimpleGraph n) (M : List (Fin n × Fin n))
    (hM : IsInducedMatching G M) :
    ∃ M_ext : List (Fin n × Fin n), IsMaximalIM G (M_ext ++ M) := by
  suffices ∀ k (M : List (Fin n × Fin n)), IsInducedMatching G M → n - M.length ≤ k →
      ∃ M_ext, IsMaximalIM G (M_ext ++ M) by
    exact this (n - M.length) M hM (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro M hM hle
    refine ⟨[], ?_⟩
    simp only [List.nil_append]
    refine ⟨hM, ?_⟩
    intro a b hab
    apply Classical.byContradiction
    intro hnot
    have hna : ¬ inClosedNhd G M a := fun h => hnot (Or.inl h)
    have hnb : ¬ inClosedNhd G M b := fun h => hnot (Or.inr h)
    have hM' : IsInducedMatching G ((a, b) :: M) :=
      isInducedMatching_cons.mpr ⟨hab, hM, hna, hnb⟩
    have hlen := im_length_le hM'
    simp only [List.length_cons] at hlen
    omega
  | succ k ih =>
    intro M hM hle
    by_cases hmax : ∀ a b : Fin n, G.adj a b = true → inClosedNhd G M a ∨ inClosedNhd G M b
    · exact ⟨[], hM, hmax⟩
    · have hex : ∃ a b : Fin n, G.adj a b = true ∧ ¬ inClosedNhd G M a ∧ ¬ inClosedNhd G M b := by
        have h1 := Classical.not_forall.mp hmax
        rcases h1 with ⟨a, ha⟩
        have h2 := Classical.not_forall.mp ha
        rcases h2 with ⟨b, hb⟩
        have h3 : G.adj a b = true ∧ ¬ (inClosedNhd G M a ∨ inClosedNhd G M b) :=
          Classical.not_imp.mp hb
        exact ⟨a, b, h3.1, fun h => h3.2 (Or.inl h), fun h => h3.2 (Or.inr h)⟩
      rcases hex with ⟨a, b, hab, hna, hnb⟩
      have hM' : IsInducedMatching G ((a, b) :: M) :=
        isInducedMatching_cons.mpr ⟨hab, hM, hna, hnb⟩
      have hlen := im_length_le hM'
      simp only [List.length_cons] at hlen
      have hle' : n - ((a, b) :: M).length ≤ k := by
        simp only [List.length_cons]
        omega
      rcases ih ((a, b) :: M) hM' hle' with ⟨M_ext, hmax'⟩
      refine ⟨M_ext ++ [(a, b)], ?_⟩
      simpa [List.append_assoc] using hmax'

/-- If two induced matchings have the same closed neighborhood in a well-indumatched graph,
    they have the same cardinality. -/
theorem eq_length_of_same_closedNhd {G : SimpleGraph n} (hwi : WellIndumatched G)
    {M₁ M₂ : List (Fin n × Fin n)}
    (hM₁ : IsInducedMatching G M₁) (hM₂ : IsInducedMatching G M₂)
    (hsame : ∀ x : Fin n, inClosedNhd G M₁ x ↔ inClosedNhd G M₂ x) :
    M₁.length = M₂.length := by
  rcases exists_maximal_extension G M₁ hM₁ with ⟨M_ext, hmax₁⟩
  have him₁ := hmax₁.1
  rw [isInducedMatching_append] at him₁
  have him₂ : IsInducedMatching G (M_ext ++ M₂) := by
    rw [isInducedMatching_append]
    refine ⟨him₁.1, hM₂, ?_⟩
    intro e he
    have h := him₁.2.2 e he
    exact ⟨fun hx => h.1 ((hsame e.1).mpr hx), fun hx => h.2 ((hsame e.2).mpr hx)⟩
  have hmax₂ : IsMaximalIM G (M_ext ++ M₂) := by
    refine ⟨him₂, ?_⟩
    intro a b hab
    rcases hmax₁.2 a b hab with ha | hb
    · rw [inClosedNhd_append] at ha
      rcases ha with ha1 | ha2
      · exact Or.inl (inClosedNhd_append.mpr (Or.inl ha1))
      · exact Or.inl (inClosedNhd_append.mpr (Or.inr ((hsame a).mp ha2)))
    · rw [inClosedNhd_append] at hb
      rcases hb with hb1 | hb2
      · exact Or.inr (inClosedNhd_append.mpr (Or.inl hb1))
      · exact Or.inr (inClosedNhd_append.mpr (Or.inr ((hsame b).mp hb2)))
  have heq := hwi (M_ext ++ M₁) (M_ext ++ M₂) hmax₁ hmax₂
  simp only [List.length_append] at heq
  omega

/-! ### Induced subgraphs via boolean vertex subsets -/

/-- The list of vertices selected by `P : Fin n → Bool`. -/
def subVerts (n : Nat) (P : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter P

theorem subVerts_nodup (n : Nat) (P : Fin n → Bool) : (subVerts n P).Nodup :=
  (List.nodup_finRange n).filter P

theorem mem_subVerts {n : Nat} {P : Fin n → Bool} {x : Fin n} :
    x ∈ subVerts n P ↔ P x = true := by
  simp [subVerts, List.mem_filter, List.mem_finRange]

theorem subVerts_getElem_inj {n : Nat} {P : Fin n → Bool}
    {i j : Fin (subVerts n P).length}
    (h : (subVerts n P)[i] = (subVerts n P)[j]) : i = j := by
  exact Fin.ext (nodup_getElem_inj (subVerts_nodup n P) i.isLt j.isLt h)

theorem subVerts_getElem_prop {n : Nat} {P : Fin n → Bool}
    (i : Fin (subVerts n P).length) : P (subVerts n P)[i] = true := by
  exact mem_subVerts.mp (List.getElem_mem i.isLt)

theorem exists_subVert_of_prop {n : Nat} {P : Fin n → Bool} {x : Fin n}
    (hx : P x = true) : ∃ i : Fin (subVerts n P).length, (subVerts n P)[i] = x := by
  have hmem : x ∈ subVerts n P := mem_subVerts.mpr hx
  rcases List.getElem_of_mem hmem with ⟨idx, hlt, heq⟩
  exact ⟨⟨idx, hlt⟩, heq⟩

theorem subVerts_length_le (n : Nat) (P : Fin n → Bool) : (subVerts n P).length ≤ n :=
  nodup_fin_length_le (subVerts_nodup n P)

theorem subVerts_length_lt {n : Nat} {P : Fin n → Bool} {x : Fin n} (hx : P x = false) :
    (subVerts n P).length < n := by
  have hnd := subVerts_nodup n P
  have hnotmem : x ∉ subVerts n P := by
    intro hmem
    have := mem_subVerts.mp hmem
    rw [hx] at this
    cases this
  have hnd' : (x :: subVerts n P).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
  have hle := nodup_fin_length_le hnd'
  simp only [List.length_cons] at hle
  omega

/-- Induced subgraph on vertices satisfying `P`. -/
def inducedSubgraph (G : SimpleGraph n) (P : Fin n → Bool) :
    SimpleGraph (subVerts n P).length where
  adj i j := G.adj (subVerts n P)[i] (subVerts n P)[j]
  symm i j := G.symm _ _
  loopless i := G.loopless _

/-- Lift an edge list from `inducedSubgraph G P` back to `G`. -/
def liftEdges {n : Nat} (P : Fin n → Bool)
    (M : List (Fin (subVerts n P).length × Fin (subVerts n P).length)) :
    List (Fin n × Fin n) :=
  M.map (fun e => ((subVerts n P)[e.1], (subVerts n P)[e.2]))

theorem liftEdges_length {n : Nat} (P : Fin n → Bool)
    (M : List (Fin (subVerts n P).length × Fin (subVerts n P).length)) :
    (liftEdges P M).length = M.length :=
  List.length_map ..

theorem isInducedMatching_lift {G : SimpleGraph n} {P : Fin n → Bool}
    {M : List (Fin (subVerts n P).length × Fin (subVerts n P).length)}
    (hM : IsInducedMatching (inducedSubgraph G P) M) :
    IsInducedMatching G (liftEdges P M) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact hM.1 e' he'
  · rw [liftEdges, List.pairwise_map]
    refine hM.2.imp ?_
    intro e₁ e₂ h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, h5, h6, h7, h8⟩
    · intro heq; exact h1 (subVerts_getElem_inj heq)
    · intro heq; exact h2 (subVerts_getElem_inj heq)
    · intro heq; exact h3 (subVerts_getElem_inj heq)
    · intro heq; exact h4 (subVerts_getElem_inj heq)

theorem inClosedNhd_lift_iff {G : SimpleGraph n} {P : Fin n → Bool}
    {M : List (Fin (subVerts n P).length × Fin (subVerts n P).length)}
    (i : Fin (subVerts n P).length) :
    inClosedNhd G (liftEdges P M) (subVerts n P)[i] ↔
      inClosedNhd (inducedSubgraph G P) M i := by
  constructor
  · rintro ⟨e, he, hor⟩
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    refine ⟨e', he', ?_⟩
    rcases hor with h1 | h2 | h3 | h4
    · exact Or.inl (subVerts_getElem_inj h1)
    · exact Or.inr (Or.inl (subVerts_getElem_inj h2))
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro ⟨e', he', hor⟩
    refine ⟨((subVerts n P)[e'.1], (subVerts n P)[e'.2]), List.mem_map_of_mem he', ?_⟩
    rcases hor with rfl | rfl | h3 | h4
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- Deleting `N[V(M)]` from a well-indumatched graph yields a well-indumatched graph. -/
theorem wellIndumatched_delete_closedNhd (G : SimpleGraph n) (hwi : WellIndumatched G)
    (M : List (Fin n × Fin n)) (hM : IsInducedMatching G M)
    (P : Fin n → Bool) (hP : ∀ x : Fin n, P x = true ↔ ¬ inClosedNhd G M x) :
    WellIndumatched (inducedSubgraph G P) := by
  intro M₁ M₂ hmax₁ hmax₂
  have hlift_max : ∀ M' : List (Fin (subVerts n P).length × Fin (subVerts n P).length),
      IsMaximalIM (inducedSubgraph G P) M' → IsMaximalIM G (liftEdges P M' ++ M) := by
    intro M' hmax'
    have him' : IsInducedMatching G (liftEdges P M' ++ M) := by
      rw [isInducedMatching_append]
      refine ⟨isInducedMatching_lift hmax'.1, hM, ?_⟩
      intro e he
      rcases List.mem_map.mp he with ⟨e', _, rfl⟩
      exact ⟨(hP _).mp (subVerts_getElem_prop e'.1), (hP _).mp (subVerts_getElem_prop e'.2)⟩
    refine ⟨him', ?_⟩
    intro a b hab
    by_cases ha : inClosedNhd G M a
    · exact Or.inl (inClosedNhd_append.mpr (Or.inr ha))
    · by_cases hb : inClosedNhd G M b
      · exact Or.inr (inClosedNhd_append.mpr (Or.inr hb))
      · rcases exists_subVert_of_prop ((hP a).mpr ha) with ⟨ia, hia⟩
        rcases exists_subVert_of_prop ((hP b).mpr hb) with ⟨ib, hib⟩
        have hab' : (inducedSubgraph G P).adj ia ib = true := by
          change G.adj (subVerts n P)[ia] (subVerts n P)[ib] = true
          rw [hia, hib]; exact hab
        rcases hmax'.2 ia ib hab' with ha' | hb'
        · rw [← inClosedNhd_lift_iff, hia] at ha'
          exact Or.inl (inClosedNhd_append.mpr (Or.inl ha'))
        · rw [← inClosedNhd_lift_iff, hib] at hb'
          exact Or.inr (inClosedNhd_append.mpr (Or.inl hb'))
  have heq := hwi _ _ (hlift_max M₁ hmax₁) (hlift_max M₂ hmax₂)
  simp only [List.length_append, liftEdges_length] at heq
  omega

/-- A union of connected components of a well-indumatched graph is well-indumatched. -/
theorem wellIndumatched_component (G : SimpleGraph n) (hwi : WellIndumatched G)
    (P : Fin n → Bool) (hclosed : ∀ u v : Fin n, G.adj u v = true → P u = P v) :
    WellIndumatched (inducedSubgraph G P) := by
  let Q : Fin n → Bool := fun x => !P x
  have hQ_empty_im : IsInducedMatching (inducedSubgraph G Q) [] :=
    ⟨(fun _ h => by cases h), List.Pairwise.nil⟩
  rcases exists_maximal_extension (inducedSubgraph G Q) [] hQ_empty_im with ⟨M_out, hmax_out⟩
  simp only [List.append_nil] at hmax_out
  let M_out_G := liftEdges Q M_out
  have hM_out_im : IsInducedMatching G M_out_G := isInducedMatching_lift hmax_out.1
  intro M₁ M₂ hmax₁ hmax₂
  have hlift_max : ∀ M' : List (Fin (subVerts n P).length × Fin (subVerts n P).length),
      IsMaximalIM (inducedSubgraph G P) M' → IsMaximalIM G (liftEdges P M' ++ M_out_G) := by
    intro M' hmax'
    have hno_cross : ∀ x : Fin n, P x = true → ¬ inClosedNhd G M_out_G x := by
      intro x hx ⟨e, he, hor⟩
      rcases List.mem_map.mp he with ⟨e', _, rfl⟩
      have h1 : Q (subVerts n Q)[e'.1] = true := subVerts_getElem_prop e'.1
      have h2 : Q (subVerts n Q)[e'.2] = true := subVerts_getElem_prop e'.2
      simp only [Q, Bool.not_eq_true'] at h1 h2
      rcases hor with rfl | rfl | hadj1 | hadj2
      · rw [hx] at h1; cases h1
      · rw [hx] at h2; cases h2
      · have := hclosed _ _ hadj1; rw [hx, h1] at this; cases this
      · have := hclosed _ _ hadj2; rw [hx, h2] at this; cases this
    have him' : IsInducedMatching G (liftEdges P M' ++ M_out_G) := by
      rw [isInducedMatching_append]
      refine ⟨isInducedMatching_lift hmax'.1, hM_out_im, ?_⟩
      intro e he
      rcases List.mem_map.mp he with ⟨e', _, rfl⟩
      exact ⟨hno_cross _ (subVerts_getElem_prop e'.1), hno_cross _ (subVerts_getElem_prop e'.2)⟩
    refine ⟨him', ?_⟩
    intro a b hab
    cases hPa : P a
    · have hPb : P b = false := by rw [← hclosed a b hab]; exact hPa
      have hQa : Q a = true := by simp [Q, hPa]
      have hQb : Q b = true := by simp [Q, hPb]
      rcases exists_subVert_of_prop hQa with ⟨ia, hia⟩
      rcases exists_subVert_of_prop hQb with ⟨ib, hib⟩
      have hab' : (inducedSubgraph G Q).adj ia ib = true := by
        change G.adj (subVerts n Q)[ia] (subVerts n Q)[ib] = true
        rw [hia, hib]; exact hab
      rcases hmax_out.2 ia ib hab' with ha' | hb'
      · rw [← inClosedNhd_lift_iff, hia] at ha'
        exact Or.inl (inClosedNhd_append.mpr (Or.inr ha'))
      · rw [← inClosedNhd_lift_iff, hib] at hb'
        exact Or.inr (inClosedNhd_append.mpr (Or.inr hb'))
    · have hPb : P b = true := by rw [← hclosed a b hab]; exact hPa
      rcases exists_subVert_of_prop hPa with ⟨ia, hia⟩
      rcases exists_subVert_of_prop hPb with ⟨ib, hib⟩
      have hab' : (inducedSubgraph G P).adj ia ib = true := by
        change G.adj (subVerts n P)[ia] (subVerts n P)[ib] = true
        rw [hia, hib]; exact hab
      rcases hmax'.2 ia ib hab' with ha' | hb'
      · rw [← inClosedNhd_lift_iff, hia] at ha'
        exact Or.inl (inClosedNhd_append.mpr (Or.inl ha'))
      · rw [← inClosedNhd_lift_iff, hib] at hb'
        exact Or.inr (inClosedNhd_append.mpr (Or.inl hb'))
  have heq := hwi _ _ (hlift_max M₁ hmax₁) (hlift_max M₂ hmax₂)
  simp only [List.length_append, liftEdges_length] at heq
  omega

/-- Induced subgraphs cannot create shorter cycles. -/
theorem inducedSubgraph_no_short_cycle (G : SimpleGraph n) (P : Fin n → Bool)
    (k : Nat) (hk : 3 ≤ k)
    (hno : ¬ ∃ v : Fin k → Fin n, IsCycle G k hk v) :
    ¬ ∃ v : Fin k → Fin (subVerts n P).length, IsCycle (inducedSubgraph G P) k hk v := by
  rintro ⟨v, hinj, hadj⟩
  apply hno
  refine ⟨fun i => (subVerts n P)[v i], ?_, ?_⟩
  · intro i j heq
    exact hinj i j (subVerts_getElem_inj heq)
  · intro i
    exact hadj i

/-- If `G` has girth 11 and an 11-cycle lies in `P`, then `inducedSubgraph G P` has girth 11. -/
theorem inducedSubgraph_hasGirth11 (G : SimpleGraph n) (hg : HasGirth11 G)
    (P : Fin n → Bool) (v : Fin 11 → Fin n) (hv : IsCycle G 11 (by omega) v)
    (hvP : ∀ i : Fin 11, P (v i) = true) :
    HasGirth11 (inducedSubgraph G P) := by
  refine ⟨?_, ?_⟩
  · let w : Fin 11 → Fin (subVerts n P).length :=
      fun i => Classical.choose (exists_subVert_of_prop (hvP i))
    have hw : ∀ i : Fin 11, (subVerts n P)[w i] = v i :=
      fun i => Classical.choose_spec (exists_subVert_of_prop (hvP i))
    refine ⟨w, ?_, ?_⟩
    · intro i j heq
      apply hv.1 i j
      rw [← hw i, ← hw j]
      exact congrArg (fun k : Fin (subVerts n P).length => (subVerts n P)[k]) heq
    · intro i
      change G.adj (subVerts n P)[w i] (subVerts n P)[w ⟨(i.val + 1) % 11, _⟩] = true
      rw [hw i, hw ⟨(i.val + 1) % 11, _⟩]
      exact hv.2 i
  · intro k hk hlt
    exact inducedSubgraph_no_short_cycle G P k hk (hg.2 k hk hlt)

/-- Connectedness of a single connected component induced subgraph. -/
theorem inducedSubgraph_component_connected (G : SimpleGraph n) (r : Fin n)
    (P : Fin n → Bool) (hP : ∀ x : Fin n, P x = true ↔ Reachable G r x) :
    Connected (inducedSubgraph G P) := by
  have hreach_lift : ∀ {x y : Fin n}, Reachable G r x → Reachable G x y →
      ∀ (ix iy : Fin (subVerts n P).length),
        (subVerts n P)[ix] = x → (subVerts n P)[iy] = y →
        Reachable (inducedSubgraph G P) ix iy := by
    intro x y hrx hxy
    induction hxy with
    | refl u =>
      intro ix iy hix hiy
      have : ix = iy := subVerts_getElem_inj (hix.trans hiy.symm)
      subst this
      exact Reachable.refl _
    | @step a b c hab _ ih =>
      intro ia ic hia hic
      have hrb : Reachable G r b := hrx.trans (Reachable.step hab (Reachable.refl _))
      rcases exists_subVert_of_prop ((hP b).mpr hrb) with ⟨ib, hib⟩
      have hab' : (inducedSubgraph G P).adj ia ib = true := by
        change G.adj (subVerts n P)[ia] (subVerts n P)[ib] = true
        rw [hia, hib]; exact hab
      exact Reachable.step hab' (ih hrb ib ic hib hic)
  intro iu iv
  have hru : Reachable G r (subVerts n P)[iu] := (hP _).mp (subVerts_getElem_prop iu)
  have hrv : Reachable G r (subVerts n P)[iv] := (hP _).mp (subVerts_getElem_prop iv)
  exact hreach_lift hru (hru.symm.trans hrv) iu iv rfl rfl

end SimpleGraph
end WellIndumatchedGirth11
