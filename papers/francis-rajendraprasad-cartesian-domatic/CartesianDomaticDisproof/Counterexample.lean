import CartesianDomaticDisproof.Basic

namespace CartesianDomaticDisproof

/-- A cell `(i, j)` in the `3 × 3` Rook's graph `K_3 □ K_3`. -/
abbrev Cell := Fin 3 × Fin 3

/-- Vertex type of `G_r = (K_3 □ K_3)[K_r]`. -/
abbrev V_G (r : Nat) := Cell × Fin r

/-- Vertex type of `H_r = G_r □ K_2`. -/
abbrev V_H (r : Nat) := V_G r × Bool

/-! ### Elementary `Fin 3` Avoidance Helpers -/

def fin3_avoid2 (a b : Fin 3) : Fin 3 :=
  if a.val ≠ 0 ∧ b.val ≠ 0 then ⟨0, by omega⟩
  else if a.val ≠ 1 ∧ b.val ≠ 1 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

theorem fin3_avoid2_ne (a b : Fin 3) :
    fin3_avoid2 a b ≠ a ∧ fin3_avoid2 a b ≠ b := by
  unfold fin3_avoid2
  split
  · next h =>
    constructor <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega
  · split
    · next _ h =>
      constructor <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega
    · next h1 h2 =>
      have ha : a.val < 3 := a.isLt
      have hb : b.val < 3 := b.isLt
      constructor <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega

def fin3_step1 (a : Fin 3) : Fin 3 :=
  ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

def fin3_step2 (a : Fin 3) : Fin 3 :=
  ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

theorem fin3_steps_distinct (a : Fin 3) :
    fin3_step1 a ≠ a ∧ fin3_step2 a ≠ a ∧ fin3_step1 a ≠ fin3_step2 a := by
  have ha : a.val < 3 := a.isLt
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
    simp [fin3_step1, fin3_step2] at hv <;> omega

/-! ### Graph Constructions `G_r`, `K_2`, and `H_r` -/

def cellList : List Cell :=
  (List.finRange 3).flatMap (fun i => (List.finRange 3).map (fun j => (i, j)))

theorem cellList_nodup : cellList.Nodup :=
  nodup_flatMap_prod (List.nodup_finRange 3) (List.nodup_finRange 3)

theorem cellList_mem (c : Cell) : c ∈ cellList := by
  rcases c with ⟨i, j⟩
  rw [cellList, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

theorem cellList_length : cellList.length = 9 := by
  rw [cellList, length_flatMap_prod, List.length_finRange]

/-- The clique blow-up `G_r = (K_3 □ K_3)[K_r]` on `9r` vertices.
    When `r = 1`, `G_1 ≅ K_3 □ K_3`. -/
def G_r (r : Nat) (_hr : 1 ≤ r) : SimpleGraph (V_G r) where
  verts := cellList.flatMap (fun c => (List.finRange r).map (fun a => (c, a)))
  verts_nodup := nodup_flatMap_prod cellList_nodup (List.nodup_finRange r)
  verts_mem := fun ⟨c, a⟩ => by
    rw [List.mem_flatMap]
    exact ⟨c, cellList_mem c, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩
  adj := fun ⟨⟨i1, j1⟩, a1⟩ ⟨⟨i2, j2⟩, a2⟩ =>
    if (i1, j1) = (i2, j2) then decide (a1 ≠ a2) else decide (i1 = i2 ∨ j1 = j2)
  symm := fun ⟨⟨i1, j1⟩, a1⟩ ⟨⟨i2, j2⟩, a2⟩ => by
    dsimp only
    by_cases hc : (i1, j1) = (i2, j2)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      simp only [↓reduceIte]
      by_cases ha : a1 = a2
      · subst ha; simp
      · have ha' : a2 ≠ a1 := fun h => ha h.symm
        simp [ha, ha']
    · have hc' : (i2, j2) ≠ (i1, j1) := fun h => hc h.symm
      simp only [hc, ↓reduceIte]
      rw [show (if (i2, j2) = (i1, j1) then decide (a2 ≠ a1) else decide (i2 = i1 ∨ j2 = j1)) = decide (i2 = i1 ∨ j2 = j1) by simp [hc']]
      by_cases hij : i1 = i2 ∨ j1 = j2
      · have hij' : i2 = i1 ∨ j2 = j1 := by
          cases hij with
          | inl h => exact Or.inl h.symm
          | inr h => exact Or.inr h.symm
        simp [hij, hij']
      · have hij' : ¬(i2 = i1 ∨ j2 = j1) := by
          intro h
          apply hij
          cases h with
          | inl hi => exact Or.inl hi.symm
          | inr hj => exact Or.inr hj.symm
        simp [hij, hij']
  loopless := fun ⟨⟨i, j⟩, a⟩ => by simp

theorem G_r_card (r : Nat) (hr : 1 ≤ r) : (G_r r hr).verts.length = 9 * r := by
  change (cellList.flatMap (fun c => (List.finRange r).map (fun a => (c, a)))).length = 9 * r
  rw [length_flatMap_prod, cellList_length, List.length_finRange]

theorem G_r_adj_of_ne_row (r : Nat) (hr : 1 ≤ r) (i1 i2 j : Fin 3) (a1 a2 : Fin r)
    (hi : i1 ≠ i2) :
    (G_r r hr).adj ((i1, j), a1) ((i2, j), a2) = true := by
  have hcell : (i1, j) ≠ (i2, j) := fun h => hi (congrArg Prod.fst h)
  simp only [G_r, hcell, ↓reduceIte, decide_eq_true_eq]
  exact Or.inr trivial

theorem G_r_adj_of_ne_col (r : Nat) (hr : 1 ≤ r) (i j1 j2 : Fin 3) (a1 a2 : Fin r)
    (hj : j1 ≠ j2) :
    (G_r r hr).adj ((i, j1), a1) ((i, j2), a2) = true := by
  have hcell : (i, j1) ≠ (i, j2) := fun h => hj (congrArg Prod.snd h)
  simp only [G_r, hcell, ↓reduceIte, decide_eq_true_eq]
  exact Or.inl trivial

theorem G_r_noIsolated (r : Nat) (hr : 1 ≤ r) : NoIsolated (G_r r hr) := by
  intro ⟨⟨i, j⟩, a⟩
  exact ⟨((fin3_step1 i, j), a), G_r_adj_of_ne_row r hr i (fin3_step1 i) j a a (fin3_steps_distinct i).1.symm⟩

/-- The complete graph `K_2` on `Bool`. -/
def K2 : SimpleGraph Bool where
  verts := [false, true]
  verts_nodup := by decide
  verts_mem := fun b => by cases b <;> simp
  adj := fun b1 b2 => decide (b1 ≠ b2)
  symm := fun b1 b2 => by cases b1 <;> cases b2 <;> decide
  loopless := fun b => by cases b <;> decide

/-- The prism `H_r = G_r □ K_2` on `18r` vertices. -/
def H_r (r : Nat) (hr : 1 ≤ r) : SimpleGraph (V_H r) :=
  cartesianProd (G_r r hr) K2

theorem H_r_card (r : Nat) (hr : 1 ≤ r) : (H_r r hr).verts.length = 18 * r := by
  simp only [H_r, cartesianProd, length_flatMap_prod, G_r_card, K2, List.length_cons, List.length_nil]
  omega

theorem H_r_noIsolated (r : Nat) (hr : 1 ≤ r) : NoIsolated (H_r r hr) := by
  intro ⟨v, b⟩
  refine ⟨(v, !b), ?_⟩
  rw [H_r, cartesianProd_adj_iff]
  left
  refine ⟨rfl, ?_⟩
  cases b <;> decide

/-! ### Exact Upper Bounds on `d(G_r)`, `d_t(G_r)`, `d(H_r)`, `d_t(H_r)` -/

theorem G_r_not_dom_if_cell_disjoint (r : Nat) (hr : 1 ≤ r)
    (i j i' j' : Fin 3) (a a' : Fin r) (hi : i' ≠ i) (hj : j' ≠ j) :
    ¬(((i, j), a) = ((i', j'), a') ∨ (G_r r hr).adj ((i', j'), a') ((i, j), a) = true) := by
  intro h
  cases h with
  | inl heq =>
    have h1 := congrArg (fun x : V_G r => x.1.1) heq
    exact hi h1.symm
  | inr hadj =>
    have hcell : (i', j') ≠ (i, j) := fun hc => hi (congrArg Prod.fst hc)
    simp only [G_r, hcell, ↓reduceIte, decide_eq_true_eq] at hadj
    cases hadj with
    | inl h1 => exact hi h1
    | inr h2 => exact hj h2

/-- Every dominating set of `G_r` has size at least `3`. -/
theorem G_r_domSet_ge_three (r : Nat) (hr : 1 ≤ r) (S : List (V_G r))
    (hdom : IsDominatingSet (G_r r hr) (fun v => v ∈ S)) :
    3 ≤ S.length := by
  rcases S with _ | ⟨⟨⟨i1, j1⟩, a1⟩, _ | ⟨⟨⟨i2, j2⟩, a2⟩, _ | ⟨u3, rest⟩⟩⟩
  · exfalso
    have hv := hdom ((⟨0, by omega⟩, ⟨0, by omega⟩), ⟨0, hr⟩)
    cases hv with
    | inl h => simp at h
    | inr h => obtain ⟨_, _, hu⟩ := h; simp at hu
  · exfalso
    let i' := fin3_step1 i1
    let j' := fin3_step1 j1
    have hi : i' ≠ i1 := (fin3_steps_distinct i1).1
    have hj : j' ≠ j1 := (fin3_steps_distinct j1).1
    have hv := hdom ((i', j'), ⟨0, hr⟩)
    cases hv with
    | inl hmem =>
      simp only [List.mem_singleton] at hmem
      exact G_r_not_dom_if_cell_disjoint r hr i1 j1 i' j' a1 ⟨0, hr⟩ hi hj (Or.inl hmem.symm)
    | inr hex =>
      obtain ⟨u, hadj, hu⟩ := hex
      simp only [List.mem_singleton] at hu
      subst hu
      exact G_r_not_dom_if_cell_disjoint r hr i1 j1 i' j' a1 ⟨0, hr⟩ hi hj (Or.inr hadj)
  · exfalso
    let i' := fin3_avoid2 i1 i2
    let j' := fin3_avoid2 j1 j2
    have ⟨hi1, hi2⟩ := fin3_avoid2_ne i1 i2
    have ⟨hj1, hj2⟩ := fin3_avoid2_ne j1 j2
    have hv := hdom ((i', j'), ⟨0, hr⟩)
    cases hv with
    | inl hmem =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      cases hmem with
      | inl h1 =>
        exact G_r_not_dom_if_cell_disjoint r hr i1 j1 i' j' a1 ⟨0, hr⟩ hi1 hj1 (Or.inl h1.symm)
      | inr h2 =>
        exact G_r_not_dom_if_cell_disjoint r hr i2 j2 i' j' a2 ⟨0, hr⟩ hi2 hj2 (Or.inl h2.symm)
    | inr hex =>
      obtain ⟨u, hadj, hu⟩ := hex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      cases hu with
      | inl h1 =>
        subst h1
        exact G_r_not_dom_if_cell_disjoint r hr i1 j1 i' j' a1 ⟨0, hr⟩ hi1 hj1 (Or.inr hadj)
      | inr h2 =>
        subst h2
        exact G_r_not_dom_if_cell_disjoint r hr i2 j2 i' j' a2 ⟨0, hr⟩ hi2 hj2 (Or.inr hadj)
  · simp

theorem G_r_domatic_le (r : Nat) (hr : 1 ≤ r) (k : Nat) (col : V_G r → Fin k)
    (hcol : IsDomaticColoring (G_r r hr) k col) :
    k ≤ 3 * r := by
  have hmul : k * 3 ≤ (G_r r hr).verts.length := by
    apply domatic_mul_le_card (G_r r hr) k 3 col
    intro c
    apply G_r_domSet_ge_three r hr
    intro v
    have hdom := colorClass_isDominatingSet hcol c v
    cases hdom with
    | inl hv =>
      left
      dsimp only
      rw [List.mem_filter]
      exact ⟨(G_r r hr).verts_mem v, by simp [hv]⟩
    | inr hex =>
      obtain ⟨u, hadj, hu⟩ := hex
      right
      refine ⟨u, hadj, ?_⟩
      dsimp only
      rw [List.mem_filter]
      exact ⟨(G_r r hr).verts_mem u, by simp [hu]⟩
  rw [G_r_card] at hmul
  omega

theorem G_r_totalDomatic_le (r : Nat) (hr : 1 ≤ r) (k : Nat) (col : V_G r → Fin k)
    (hcol : IsTotalDomaticColoring (G_r r hr) k col) :
    k ≤ 3 * r :=
  G_r_domatic_le r hr k col (isTotalDomaticColoring_implies_isDomaticColoring hcol)

/-- If a cell `(i', j')` shares neither row nor column with any vertex of `S` in layer `b`,
    then every vertex `(((i', j'), a), !b)` in the opposite layer must belong to `S`. -/
theorem H_r_forced_opposite_layer (r : Nat) (hr : 1 ≤ r) (S : List (V_H r))
    (hdom : IsDominatingSet (H_r r hr) (fun v => v ∈ S))
    (b : Bool) (i' j' : Fin 3)
    (hmiss : ∀ u ∈ S, u.2 = b → i' ≠ u.1.1.1 ∧ j' ≠ u.1.1.2)
    (a : Fin r) :
    (((i', j'), a), !b) ∈ S := by
  have hv := hdom (((i', j'), a), b)
  cases hv with
  | inl hmem =>
    have ⟨hi, _⟩ := hmiss (((i', j'), a), b) hmem rfl
    exact absurd rfl hi
  | inr hex =>
    obtain ⟨⟨⟨⟨iu, ju⟩, au⟩, bu⟩, hadj, hmem⟩ := hex
    rw [H_r, cartesianProd_adj_iff] at hadj
    cases hadj with
    | inl hsame =>
      obtain ⟨heq, hk2⟩ := hsame
      cases heq
      have hbu : bu = !b := by
        simp only [K2, decide_eq_true_eq] at hk2
        cases b <;> cases bu <;> simp_all
      subst hbu
      exact hmem
    | inr hlayer =>
      obtain ⟨hg, hbu⟩ := hlayer
      have ⟨hi, hj⟩ := hmiss (((iu, ju), au), bu) hmem hbu.symm
      exact absurd (Or.inr hg) (G_r_not_dom_if_cell_disjoint r hr iu ju i' j' au a hi hj)

theorem length_filter_bool_split {α : Type} (l : List α) (f : α → Bool) :
    (l.filter (fun x => decide (f x = false))).length +
    (l.filter (fun x => decide (f x = true))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hfx : f x
    · simp only [Bool.false_eq_true, decide_true, decide_false, ↓reduceIte, List.length_cons]
      omega
    · simp only [Bool.true_eq_false, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte, List.length_cons]
      omega

theorem nodup_map_cell_fiber (r : Nat) (c : Cell) (b : Bool) :
    ((List.finRange r).map (fun a : Fin r => ((c, a), b))).Nodup := by
  have hnd := List.nodup_finRange r
  generalize List.finRange r = l at hnd ⊢
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨a', ha', heq⟩ := hmem
      cases heq
      exact hnd.1 ha'
    · exact ih hnd.2

theorem H_r_layer_bound (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) (S : List (V_H r))
    (hdom : IsDominatingSet (H_r r hr) (fun v => v ∈ S))
    (b : Bool)
    (hle : (S.filter (fun v => decide (v.2 = b))).length ≤ 2) :
    6 ≤ S.length := by
  have hsplit : (S.filter (fun v => decide (v.2 = b))).length +
                (S.filter (fun v => decide (v.2 = !b))).length = S.length := by
    cases b
    · simpa using length_filter_bool_split S (fun v => v.2)
    · have h := length_filter_bool_split S (fun v => v.2)
      simp only [Bool.not_true]
      omega
  generalize hSb_eq : S.filter (fun v => decide (v.2 = b)) = Sb at hle hsplit
  let Snb := S.filter (fun v => decide (v.2 = !b))
  have hSb_mem : ∀ u, u ∈ Sb ↔ u ∈ S ∧ u.2 = b := by
    intro u; rw [← hSb_eq]; simp
  rcases Sb with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, rest⟩⟩⟩
  · let c0 : Cell := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let c1 : Cell := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let A1 := (List.finRange r).map (fun a : Fin r => ((c0, a), !b))
    let A2 := (List.finRange r).map (fun a : Fin r => ((c1, a), !b))
    have hnd : (A1 ++ A2).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_map_cell_fiber r c0 !b, nodup_map_cell_fiber r c1 !b, ?_⟩
      intro x hx y hy heq
      subst heq
      rw [List.mem_map] at hx hy
      obtain ⟨a1, _, rfl⟩ := hx
      obtain ⟨a2, _, heq'⟩ := hy
      have h01 := congrArg (fun v : V_H r => v.1.1.1.val) heq'
      simp [c0, c1] at h01
    have hsub : ∀ x ∈ A1 ++ A2, x ∈ Snb := by
      intro x hx
      rw [List.mem_append] at hx
      have hmiss : ∀ i' j' : Fin 3, ∀ u ∈ S, u.2 = b → i' ≠ u.1.1.1 ∧ j' ≠ u.1.1.2 := by
        intro _ _ u hu hub
        have : u ∈ ([] : List (V_H r)) := (hSb_mem u).mpr ⟨hu, hub⟩
        simp at this
      cases hx with
      | inl h1 =>
        rw [List.mem_map] at h1
        obtain ⟨a, _, rfl⟩ := h1
        simp only [Snb, List.mem_filter, decide_true, and_true]
        exact H_r_forced_opposite_layer r hr S hdom b c0.1 c0.2 (hmiss c0.1 c0.2) a
      | inr h2 =>
        rw [List.mem_map] at h2
        obtain ⟨a, _, rfl⟩ := h2
        simp only [Snb, List.mem_filter, decide_true, and_true]
        exact H_r_forced_opposite_layer r hr S hdom b c1.1 c1.2 (hmiss c1.1 c1.2) a
    have hcard := length_le_of_subset_nodup hnd hsub
    simp only [A1, A2, List.length_append, List.length_map, List.length_finRange] at hcard
    change 0 + Snb.length = S.length at hsplit
    omega
  · let i1 := u1.1.1.1
    let j1 := u1.1.1.2
    let i'1 := fin3_step1 i1
    let i'2 := fin3_step2 i1
    let j' := fin3_step1 j1
    have ⟨hi1, hi2, hi12⟩ := fin3_steps_distinct i1
    have hj1 : j' ≠ j1 := (fin3_steps_distinct j1).1
    let A1 := (List.finRange r).map (fun a : Fin r => (((i'1, j'), a), !b))
    let A2 := (List.finRange r).map (fun a : Fin r => (((i'2, j'), a), !b))
    have hnd : (A1 ++ A2).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_map_cell_fiber r (i'1, j') !b, nodup_map_cell_fiber r (i'2, j') !b, ?_⟩
      intro x hx y hy heq
      subst heq
      rw [List.mem_map] at hx hy
      obtain ⟨a1, _, rfl⟩ := hx
      obtain ⟨a2, _, heq'⟩ := hy
      have hEq := congrArg (fun v : V_H r => v.1.1.1) heq'
      exact hi12 hEq.symm
    have hsub : ∀ x ∈ A1 ++ A2, x ∈ Snb := by
      intro x hx
      rw [List.mem_append] at hx
      cases hx with
      | inl h1 =>
        rw [List.mem_map] at h1
        obtain ⟨a, _, rfl⟩ := h1
        simp only [Snb, List.mem_filter, decide_true, and_true]
        apply H_r_forced_opposite_layer r hr S hdom b i'1 j'
        intro u hu hub
        have huSb : u ∈ [u1] := (hSb_mem u).mpr ⟨hu, hub⟩
        rw [List.mem_singleton] at huSb
        subst huSb
        exact ⟨hi1, hj1⟩
      | inr h2 =>
        rw [List.mem_map] at h2
        obtain ⟨a, _, rfl⟩ := h2
        simp only [Snb, List.mem_filter, decide_true, and_true]
        apply H_r_forced_opposite_layer r hr S hdom b i'2 j'
        intro u hu hub
        have huSb : u ∈ [u1] := (hSb_mem u).mpr ⟨hu, hub⟩
        rw [List.mem_singleton] at huSb
        subst huSb
        exact ⟨hi2, hj1⟩
    have hcard := length_le_of_subset_nodup hnd hsub
    simp only [A1, A2, List.length_append, List.length_map, List.length_finRange] at hcard
    change 1 + Snb.length = S.length at hsplit
    omega
  · let i' := fin3_avoid2 u1.1.1.1 u2.1.1.1
    let j' := fin3_avoid2 u1.1.1.2 u2.1.1.2
    have ⟨hi1, hi2⟩ := fin3_avoid2_ne u1.1.1.1 u2.1.1.1
    have ⟨hj1, hj2⟩ := fin3_avoid2_ne u1.1.1.2 u2.1.1.2
    let A := (List.finRange r).map (fun a : Fin r => (((i', j'), a), !b))
    have hnd : A.Nodup := nodup_map_cell_fiber r (i', j') !b
    have hsub : ∀ x ∈ A, x ∈ Snb := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      simp only [Snb, List.mem_filter, decide_true, and_true]
      apply H_r_forced_opposite_layer r hr S hdom b i' j'
      intro u hu hub
      have huSb : u ∈ [u1, u2] := (hSb_mem u).mpr ⟨hu, hub⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at huSb
      cases huSb with
      | inl h1 => subst h1; exact ⟨hi1, hj1⟩
      | inr h2 => subst h2; exact ⟨hi2, hj2⟩
    have hcard := length_le_of_subset_nodup hnd hsub
    simp only [A, List.length_map, List.length_finRange] at hcard
    change 2 + Snb.length = S.length at hsplit
    omega
  · simp at hle

/-- For every `r ≥ 4`, every dominating set of `H_r = G_r □ K_2` has size at least `6`. -/
theorem H_r_domSet_ge_six (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) (S : List (V_H r))
    (hdom : IsDominatingSet (H_r r hr) (fun v => v ∈ S)) :
    6 ≤ S.length := by
  have hsplit := length_filter_bool_split S (fun v => v.2)
  by_cases h0 : (S.filter (fun v => decide (v.2 = false))).length ≤ 2
  · exact H_r_layer_bound r hr hr4 S hdom false h0
  · by_cases h1 : (S.filter (fun v => decide (v.2 = true))).length ≤ 2
    · exact H_r_layer_bound r hr hr4 S hdom true h1
    · omega

theorem H_r_domatic_le (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) (k : Nat) (col : V_H r → Fin k)
    (hcol : IsDomaticColoring (H_r r hr) k col) :
    k ≤ 3 * r := by
  have hmul : k * 6 ≤ (H_r r hr).verts.length := by
    apply domatic_mul_le_card (H_r r hr) k 6 col
    intro c
    apply H_r_domSet_ge_six r hr hr4
    intro v
    have hdom := colorClass_isDominatingSet hcol c v
    cases hdom with
    | inl hv =>
      left
      dsimp only
      rw [List.mem_filter]
      exact ⟨(H_r r hr).verts_mem v, by simp [hv]⟩
    | inr hex =>
      obtain ⟨u, hadj, hu⟩ := hex
      right
      refine ⟨u, hadj, ?_⟩
      dsimp only
      rw [List.mem_filter]
      exact ⟨(H_r r hr).verts_mem u, by simp [hu]⟩
  rw [H_r_card] at hmul
  omega

theorem H_r_totalDomatic_le (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) (k : Nat) (col : V_H r → Fin k)
    (hcol : IsTotalDomaticColoring (H_r r hr) k col) :
    k ≤ 3 * r :=
  H_r_domatic_le r hr hr4 k col (isTotalDomaticColoring_implies_isDomaticColoring hcol)

/-! ### Matching `3r`-Colorings for `G_r` (Domatic) and `H_r` (Total Domatic) -/

def colG (r : Nat) (_hr : 1 ≤ r) : V_G r → Fin (3 * r)
  | ((i, j), a) =>
    ⟨((i.val + j.val) % 3) * r + a.val, by
      have hm : (i.val + j.val) % 3 ≤ 2 := by omega
      have ha : a.val < r := a.isLt
      have hmul : ((i.val + j.val) % 3) * r ≤ 2 * r := Nat.mul_le_mul_right r hm
      omega⟩

theorem colG_isDomatic (r : Nat) (hr : 1 ≤ r) :
    IsDomaticColoring (G_r r hr) (3 * r) (colG r hr) := by
  intro ⟨⟨i, j⟩, a⟩ c
  have hrpos : 0 < r := by omega
  let q : Nat := c.val / r
  let b : Nat := c.val % r
  have hq_lt : q < 3 := by
    have hc : c.val < 3 * r := c.isLt
    exact (Nat.div_lt_iff_lt_mul hrpos).mpr (by omega)
  have hb_lt : b < r := Nat.mod_lt c.val hrpos
  have hdivmod : q * r + b = c.val := by
    have := Nat.div_add_mod c.val r
    rw [Nat.mul_comm] at this
    exact this
  let bFin : Fin r := ⟨b, hb_lt⟩
  by_cases hsame : (i.val + j.val) % 3 = q
  · by_cases ha : a.val = b
    · refine ⟨((i, j), a), Or.inl rfl, ?_⟩
      apply Fin.ext
      simp only [colG, hsame, ha]
      exact hdivmod
    · refine ⟨((i, j), bFin), Or.inr ?_, ?_⟩
      · simp only [G_r, ↓reduceIte, decide_eq_true_eq]
        intro h
        exact ha (congrArg Fin.val h)
      · apply Fin.ext
        simp only [colG, bFin, hsame]
        exact hdivmod
  · let i' : Nat := (q + 3 - j.val) % 3
    have hi'_lt : i' < 3 := Nat.mod_lt _ (by omega)
    have hsum : (i' + j.val) % 3 = q := by
      have hmod : ∀ q0 j0 : Nat, q0 < 3 → j0 < 3 → ((q0 + 3 - j0) % 3 + j0) % 3 = q0 := by
        intro q0 j0 _ _; omega
      exact hmod q j.val hq_lt j.isLt
    have hi'_ne : i ≠ ⟨i', hi'_lt⟩ := by
      intro h
      have hv : i.val = i' := congrArg Fin.val h
      rw [← hv] at hsum
      exact hsame hsum
    refine ⟨((⟨i', hi'_lt⟩, j), bFin), Or.inr ?_, ?_⟩
    · exact G_r_adj_of_ne_row r hr i ⟨i', hi'_lt⟩ j a bFin hi'_ne
    · apply Fin.ext
      simp only [colG, bFin, hsum]
      exact hdivmod

theorem G_r_domatic_exact (r : Nat) (hr : 1 ≤ r) :
    HasDomaticExact (G_r r hr) (3 * r) :=
  ⟨⟨colG r hr, colG_isDomatic r hr⟩, fun k col hcol => G_r_domatic_le r hr k col hcol⟩

def colH (r : Nat) (hr : 1 ≤ r) : V_H r → Fin (3 * r) :=
  fun (v, _) => colG r hr v

theorem colH_isTotalDomatic (r : Nat) (hr : 1 ≤ r) :
    IsTotalDomaticColoring (H_r r hr) (3 * r) (colH r hr) := by
  intro ⟨v, bit⟩ c
  obtain ⟨u, huv, hcol⟩ := colG_isDomatic r hr v c
  cases huv with
  | inl heq =>
    subst heq
    refine ⟨(u, !bit), ?_, hcol⟩
    rw [H_r, cartesianProd_adj_iff]
    left
    refine ⟨rfl, ?_⟩
    cases bit <;> decide
  | inr hadj =>
    refine ⟨(u, bit), ?_, hcol⟩
    rw [H_r, cartesianProd_adj_iff]
    right
    exact ⟨hadj, rfl⟩

theorem H_r_totalDomatic_exact (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) :
    HasTotalDomaticExact (H_r r hr) (3 * r) :=
  ⟨⟨colH r hr, colH_isTotalDomatic r hr⟩, fun k col hcol => H_r_totalDomatic_le r hr hr4 k col hcol⟩

theorem H_r_domatic_exact (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) :
    HasDomaticExact (H_r r hr) (3 * r) :=
  ⟨⟨colH r hr, isTotalDomaticColoring_implies_isDomaticColoring (colH_isTotalDomatic r hr)⟩,
   fun k col hcol => H_r_domatic_le r hr hr4 k col hcol⟩

/-! ### Ternary Hamming `[4, 2, 3]_3` Coloring of `G_r □ G_r` and `G_r □ H_r` -/

/-- Parity-check map of the ternary Hamming `[4, 2, 3]_3` code:
    `φ((x1, x2), (y1, y2)) = ((x1 + x2 + y1) mod 3, (x1 + 2*x2 + y2) mod 3)`. -/
def phiHamming (x y : Cell) : Cell :=
  (⟨(x.1.val + x.2.val + y.1.val) % 3, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.1.val + 2 * x.2.val + y.2.val) % 3, Nat.mod_lt _ (by omega)⟩)

/-- Explicit domatic `9r`-coloring of `G_r □ G_r`. -/
def colGG (r : Nat) (hr : 1 ≤ r) : (V_G r × V_G r) → Fin (9 * r)
  | ((x, a), (y, b)) =>
    let p := phiHamming x y
    ⟨(p.1.val * 3 + p.2.val) * r + (a.val + b.val) % r, by
      have hp1 : p.1.val ≤ 2 := by omega
      have hp2 : p.2.val ≤ 2 := by omega
      have hp : p.1.val * 3 + p.2.val ≤ 8 := by omega
      have hmul : (p.1.val * 3 + p.2.val) * r ≤ 8 * r := Nat.mul_le_mul_right r hp
      have hmod : (a.val + b.val) % r < r := Nat.mod_lt _ (by omega)
      omega⟩

/-- Explicit total domatic `9r`-coloring of `G_r □ H_r`. -/
def colGH (r : Nat) (hr : 1 ≤ r) : (V_G r × V_H r) → Fin (9 * r)
  | (u, (v, _)) => colGG r hr (u, v)

theorem mod_sub_add_cancel (r t s : Nat) (hr : 0 < r) (ht : t < r) (hs : s < r) :
    ((t + r - s) % r + s) % r = t := by
  by_cases h : s ≤ t
  · have h1 : (t + r - s) % r = t - s := by
      have : t + r - s = (t - s) + r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : t - s + s = t := by omega
    rw [this, Nat.mod_eq_of_lt ht]
  · have h1 : (t + r - s) % r = t + r - s := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : t + r - s + s = t + r := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

theorem mod_add_sub_cancel (r t s : Nat) (hr : 0 < r) (ht : t < r) (hs : s < r) :
    (s + (t + r - s) % r) % r = t := by
  rw [Nat.add_comm]
  exact mod_sub_add_cancel r t s hr ht hs

theorem colGG_isDomatic (r : Nat) (hr : 1 ≤ r) :
    IsDomaticColoring (cartesianProd (G_r r hr) (G_r r hr)) (9 * r) (colGG r hr) := by
  intro ⟨⟨⟨x1, x2⟩, a⟩, ⟨⟨y1, y2⟩, b⟩⟩ c
  have hrpos : 0 < r := by omega
  let q : Nat := c.val / r
  let t : Nat := c.val % r
  have hq_lt : q < 9 := (Nat.div_lt_iff_lt_mul hrpos).mpr (by have := c.isLt; omega)
  have ht_lt : t < r := Nat.mod_lt c.val hrpos
  have hdivmod : q * r + t = c.val := by
    have := Nat.div_add_mod c.val r
    rw [Nat.mul_comm] at this
    exact this
  let c1 : Nat := q / 3
  let c2 : Nat := q % 3
  have hc1_lt : c1 < 3 := by omega
  have hc2_lt : c2 < 3 := by omega
  have hq_eq : c1 * 3 + c2 = q := by omega
  let p1 : Nat := (x1.val + x2.val + y1.val) % 3
  let p2 : Nat := (x1.val + 2 * x2.val + y2.val) % 3
  let d1 : Nat := (c1 + 3 - p1) % 3
  let d2 : Nat := (c2 + 3 - p2) % 3
  let a' : Fin r := ⟨(t + r - b.val) % r, Nat.mod_lt _ hrpos⟩
  let b' : Fin r := ⟨(t + r - a.val) % r, Nat.mod_lt _ hrpos⟩
  have ha'_sum : (a'.val + b.val) % r = t := mod_sub_add_cancel r t b.val hrpos ht_lt b.isLt
  have hb'_sum : (a.val + b'.val) % r = t := mod_add_sub_cancel r t a.val hrpos ht_lt a.isLt
  have hx1 : x1.val < 3 := x1.isLt
  have hx2 : x2.val < 3 := x2.isLt
  have hy1 : y1.val < 3 := y1.isLt
  have hy2 : y2.val < 3 := y2.isLt
  -- Case split on the syndrome difference `(d1, d2) ∈ {0,1,2}²`
  by_cases h00 : d1 = 0 ∧ d2 = 0
  · -- Same Hamming coset: adjust `a` inside the `K_r` clique if needed
    have hp1c1 : p1 = c1 := by dsimp [d1] at h00; omega
    have hp2c2 : p2 = c2 := by dsimp [d2] at h00; omega
    by_cases hab : (a.val + b.val) % r = t
    · refine ⟨(((x1, x2), a), ((y1, y2), b)), Or.inl rfl, ?_⟩
      apply Fin.ext
      simp only [colGG, phiHamming]
      change (p1 * 3 + p2) * r + (a.val + b.val) % r = c.val
      rw [hp1c1, hp2c2, hq_eq, hab]
      exact hdivmod
    · refine ⟨(((x1, x2), a'), ((y1, y2), b)), Or.inr ?_, ?_⟩
      · rw [cartesianProd_adj_iff]
        right
        refine ⟨?_, rfl⟩
        simp only [G_r, ↓reduceIte, decide_eq_true_eq]
        intro h
        have hv : a.val = a'.val := congrArg Fin.val h
        rw [hv] at hab
        exact hab ha'_sum
      · apply Fin.ext
        simp only [colGG, phiHamming]
        change (p1 * 3 + p2) * r + (a'.val + b.val) % r = c.val
        rw [hp1c1, hp2c2, hq_eq, ha'_sum]
        exact hdivmod
  · by_cases h11 : d1 = d2
    · -- `(d1, d2) ∈ {(1,1), (2,2)}`: shift `x1` by `d1` (column `(1, 1)`)
      have hd1_ne : d1 ≠ 0 := by omega
      let x1' : Fin 3 := ⟨(x1.val + d1) % 3, Nat.mod_lt _ (by omega)⟩
      have hx1'_ne : x1 ≠ x1' := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [x1'] at hv
        have hd1_lt : d1 < 3 := Nat.mod_lt _ (by omega)
        omega
      refine ⟨(((x1', x2), a'), ((y1, y2), b)), Or.inr ?_, ?_⟩
      · rw [cartesianProd_adj_iff]
        right
        exact ⟨G_r_adj_of_ne_row r hr x1 x1' x2 a a' hx1'_ne, rfl⟩
      · apply Fin.ext
        simp only [colGG, phiHamming]
        have heq1 : (x1'.val + x2.val + y1.val) % 3 = c1 := by
          dsimp [x1', d1, p1]; omega
        have heq2 : (x1'.val + 2 * x2.val + y2.val) % 3 = c2 := by
          dsimp [x1']; rw [h11]; dsimp [d2, p2]; omega
        rw [heq1, heq2, hq_eq, ha'_sum]
        exact hdivmod
    · by_cases h12 : (d1 + d2) % 3 = 0
      · -- `(d1, d2) ∈ {(1,2), (2,1)}`: shift `x2` by `d1` (column `(1, 2)`)
        have hd1_ne : d1 ≠ 0 := by
          have hd1_lt : d1 < 3 := Nat.mod_lt _ (by omega)
          have hd2_lt : d2 < 3 := Nat.mod_lt _ (by omega)
          omega
        let x2' : Fin 3 := ⟨(x2.val + d1) % 3, Nat.mod_lt _ (by omega)⟩
        have hx2'_ne : x2 ≠ x2' := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [x2'] at hv
          have hd1_lt : d1 < 3 := Nat.mod_lt _ (by omega)
          omega
        refine ⟨(((x1, x2'), a'), ((y1, y2), b)), Or.inr ?_, ?_⟩
        · rw [cartesianProd_adj_iff]
          right
          exact ⟨G_r_adj_of_ne_col r hr x1 x2 x2' a a' hx2'_ne, rfl⟩
        · apply Fin.ext
          simp only [colGG, phiHamming]
          have hd1_lt : d1 < 3 := Nat.mod_lt _ (by omega)
          have hd2_lt : d2 < 3 := Nat.mod_lt _ (by omega)
          have heq1 : (x1.val + x2'.val + y1.val) % 3 = c1 := by
            dsimp [x2', d1, p1]; omega
          have heq2 : (x1.val + 2 * x2'.val + y2.val) % 3 = c2 := by
            have h2d1 : (2 * d1) % 3 = d2 := by omega
            dsimp [x2']
            have : (x1.val + 2 * ((x2.val + d1) % 3) + y2.val) % 3 = (p2 + d2) % 3 := by
              dsimp [p2]; omega
            rw [this]; dsimp [d2]; omega
          rw [heq1, heq2, hq_eq, ha'_sum]
          exact hdivmod
      · by_cases h10 : d2 = 0
        · -- `(d1, d2) ∈ {(1,0), (2,0)}`: shift `y1` by `d1` (column `(1, 0)`)
          have hd1_ne : d1 ≠ 0 := by omega
          let y1' : Fin 3 := ⟨(y1.val + d1) % 3, Nat.mod_lt _ (by omega)⟩
          have hy1'_ne : y1 ≠ y1' := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [y1'] at hv
            have hd1_lt : d1 < 3 := Nat.mod_lt _ (by omega)
            omega
          refine ⟨(((x1, x2), a), ((y1', y2), b')), Or.inr ?_, ?_⟩
          · rw [cartesianProd_adj_iff]
            left
            exact ⟨rfl, G_r_adj_of_ne_row r hr y1 y1' y2 b b' hy1'_ne⟩
          · apply Fin.ext
            simp only [colGG, phiHamming]
            have heq1 : (x1.val + x2.val + y1'.val) % 3 = c1 := by
              dsimp [y1', d1, p1]; omega
            have heq2 : (x1.val + 2 * x2.val + y2.val) % 3 = c2 := by
              dsimp [d2, p2] at h10; omega
            rw [heq1, heq2, hq_eq, hb'_sum]
            exact hdivmod
        · -- Remaining case: `d1 = 0` and `d2 ∈ {1, 2}`: shift `y2` by `d2` (column `(0, 1)`)
          have hd1_lt : d1 < 3 := Nat.mod_lt _ (by omega)
          have hd2_lt : d2 < 3 := Nat.mod_lt _ (by omega)
          have hd1_zero : d1 = 0 := by omega
          have hd2_ne : d2 ≠ 0 := h10
          let y2' : Fin 3 := ⟨(y2.val + d2) % 3, Nat.mod_lt _ (by omega)⟩
          have hy2'_ne : y2 ≠ y2' := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [y2'] at hv
            omega
          refine ⟨(((x1, x2), a), ((y1, y2'), b')), Or.inr ?_, ?_⟩
          · rw [cartesianProd_adj_iff]
            left
            exact ⟨rfl, G_r_adj_of_ne_col r hr y1 y2 y2' b b' hy2'_ne⟩
          · apply Fin.ext
            simp only [colGG, phiHamming]
            have heq1 : (x1.val + x2.val + y1.val) % 3 = c1 := by
              dsimp [d1, p1] at hd1_zero; omega
            have heq2 : (x1.val + 2 * x2.val + y2'.val) % 3 = c2 := by
              dsimp [y2', d2, p2]; omega
            rw [heq1, heq2, hq_eq, hb'_sum]
            exact hdivmod

theorem colGH_isTotalDomatic (r : Nat) (hr : 1 ≤ r) :
    IsTotalDomaticColoring (cartesianProd (G_r r hr) (H_r r hr)) (9 * r) (colGH r hr) := by
  intro ⟨u, ⟨v, bit⟩⟩ c
  obtain ⟨⟨u', v'⟩, huv, hcol⟩ := colGG_isDomatic r hr (u, v) c
  cases huv with
  | inl heq =>
    cases heq
    refine ⟨(u, (v, !bit)), ?_, hcol⟩
    rw [cartesianProd_adj_iff]
    left
    refine ⟨rfl, ?_⟩
    rw [H_r, cartesianProd_adj_iff]
    left
    refine ⟨rfl, ?_⟩
    cases bit <;> decide
  | inr hadj =>
    rw [cartesianProd_adj_iff] at hadj
    cases hadj with
    | inl hright =>
      obtain ⟨hu_eq, hv_adj⟩ := hright
      subst hu_eq
      refine ⟨(u, (v', bit)), ?_, hcol⟩
      rw [cartesianProd_adj_iff]
      left
      refine ⟨rfl, ?_⟩
      rw [H_r, cartesianProd_adj_iff]
      right
      exact ⟨hv_adj, rfl⟩
    | inr hleft =>
      obtain ⟨hu_adj, hv_eq⟩ := hleft
      subst hv_eq
      refine ⟨(u', (v, bit)), ?_, hcol⟩
      rw [cartesianProd_adj_iff]
      right
      exact ⟨hu_adj, rfl⟩

/-! ### Main Disproof Theorems -/

/-- Base counterexample (`r = 1`, `G = H = K_3 □ K_3`, order `9`) disproving
    Francis–Rajendraprasad Conjecture 6.2 (MathDB `#350145`):
    `d(G) = d(H) = 3`, while `d(G □ H) ≥ 9 > 7 = 2 * max(d(G), d(H)) + 1`. -/
theorem conjecture_6_2_disproof_base :
    let G := G_r 1 (by omega)
    NoIsolated G ∧
    HasDomaticExact G 3 ∧
    (∃ col : (V_G 1 × V_G 1) → Fin 9, IsDomaticColoring (cartesianProd G G) 9 col) ∧
    9 > 2 * Nat.max 3 3 + 1 := by
  refine ⟨G_r_noIsolated 1 (by omega), G_r_domatic_exact 1 (by omega),
          ⟨colGG 1 (by omega), colGG_isDomatic 1 (by omega)⟩, ?_⟩
  simp only [Nat.max_self]
  omega

/-- Infinite family disproving Francis–Rajendraprasad Conjecture 6.2 (MathDB `#350145`)
    for every `r ≥ 1`, with exact ratio `3` and unbounded additive gap `3r - 1`:
    `d(G_r) = 3r` and `d(G_r □ G_r) ≥ 9r > 6r + 1 = 2 * max(d(G_r), d(G_r)) + 1`. -/
theorem conjecture_6_2_disproof_family (r : Nat) (hr : 1 ≤ r) :
    let G := G_r r hr
    NoIsolated G ∧
    HasDomaticExact G (3 * r) ∧
    (∃ col : (V_G r × V_G r) → Fin (9 * r), IsDomaticColoring (cartesianProd G G) (9 * r) col) ∧
    9 * r > 2 * Nat.max (3 * r) (3 * r) + 1 := by
  refine ⟨G_r_noIsolated r hr, G_r_domatic_exact r hr,
          ⟨colGG r hr, colGG_isDomatic r hr⟩, ?_⟩
  simp only [Nat.max_self]
  omega

/-- Infinite family simultaneously disproving Francis–Rajendraprasad Conjecture 6.1,
    its weaker variant `d_t(G □ H) ≤ 2 max{d(G), d(H)} + 1`, and Conjecture 6.2
    for every `r ≥ 4`, with exact ratio `3` and unbounded additive gap `3r - 1`:
    - `G_r` and `H_r` have no isolated vertices;
    - `d(G_r) = 3r` and `d_t(G_r) ≤ 3r`;
    - `d(H_r) = d_t(H_r) = 3r`;
    - `d(G_r □ H_r) ≥ d_t(G_r □ H_r) ≥ 9r > 6r + 1 = 2 * max(3r, 3r) + 1`. -/
theorem conjectures_6_1_and_6_2_disproof_family (r : Nat) (hr : 1 ≤ r) (hr4 : 4 ≤ r) :
    let G := G_r r hr
    let H := H_r r hr
    NoIsolated G ∧
    NoIsolated H ∧
    HasDomaticExact G (3 * r) ∧
    (∀ k : Nat, ∀ col : V_G r → Fin k, IsTotalDomaticColoring G k col → k ≤ 3 * r) ∧
    HasDomaticExact H (3 * r) ∧
    HasTotalDomaticExact H (3 * r) ∧
    (∃ col : (V_G r × V_H r) → Fin (9 * r),
      IsTotalDomaticColoring (cartesianProd G H) (9 * r) col ∧
      IsDomaticColoring (cartesianProd G H) (9 * r) col) ∧
    9 * r > 2 * Nat.max (3 * r) (3 * r) + 1 := by
  refine ⟨G_r_noIsolated r hr, H_r_noIsolated r hr,
          G_r_domatic_exact r hr,
          fun k col hcol => G_r_totalDomatic_le r hr k col hcol,
          H_r_domatic_exact r hr hr4,
          H_r_totalDomatic_exact r hr hr4,
          ⟨colGH r hr, colGH_isTotalDomatic r hr,
            isTotalDomaticColoring_implies_isDomaticColoring (colGH_isTotalDomatic r hr)⟩,
          ?_⟩
  simp only [Nat.max_self]
  omega

end CartesianDomaticDisproof
