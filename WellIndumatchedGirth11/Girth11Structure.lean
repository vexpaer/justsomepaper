module

/-
  WellIndumatchedGirth11/Girth11Structure.lean

  Structural lemmas for an 11-cycle in a graph of girth 11:
  - Fact 1 (`cycle_induced`): the 11-cycle is induced.
  - Fact 3 (`unique_cycle_neighbor`): every vertex in U has a unique neighbor on C.
  - Fact 4 (`U_independent`): U is an independent set.
  - Fact 5 (`unique_U_neighbor`): every vertex in W has at most one neighbor in U.
  - Fact 6 (`no_xy_two_U_neighbors`): an edge xy inside W cannot have x adjacent to
    u₁ ∈ U and y adjacent to u₂ ∈ U.

  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

public import WellIndumatchedGirth11.Basic

@[expose] public section

namespace WellIndumatchedGirth11
namespace SimpleGraph

variable {n : Nat}

/-- Cyclic addition on `Fin 11`. -/
def cycAdd (i : Fin 11) (k : Nat) : Fin 11 :=
  ⟨(i.val + k) % 11, Nat.mod_lt _ (by omega)⟩

/-- Adjacency relation on the 11-cycle `Fin 11`. -/
def cycAdj (i j : Fin 11) : Prop :=
  (j.val + 11 - i.val) % 11 = 1 ∨ (i.val + 11 - j.val) % 11 = 1

/-- Predicate for lying on the cycle `v : Fin 11 → Fin n`. -/
def onCycle (v : Fin 11 → Fin n) (x : Fin n) : Prop :=
  ∃ i : Fin 11, v i = x

/-- Distance-1 vertices outside `C`. -/
def isU (G : SimpleGraph n) (v : Fin 11 → Fin n) (x : Fin n) : Prop :=
  ¬ onCycle v x ∧ ∃ i : Fin 11, G.adj x (v i) = true

/-- Vertices at distance ≥ 2 from `C`. -/
def isW (G : SimpleGraph n) (v : Fin 11 → Fin n) (x : Fin n) : Prop :=
  ¬ onCycle v x ∧ ∀ i : Fin 11, G.adj x (v i) = false

theorem not_onCycle_U_or_W (G : SimpleGraph n) (v : Fin 11 → Fin n) (x : Fin n)
    (hnc : ¬ onCycle v x) : isU G v x ∨ isW G v x := by
  by_cases h : ∃ i : Fin 11, G.adj x (v i) = true
  · exact Or.inl ⟨hnc, h⟩
  · right
    refine ⟨hnc, fun i => ?_⟩
    cases hadj : G.adj x (v i)
    · rfl
    · exact False.elim (h ⟨i, hadj⟩)

/-- Every pair of indices `i, j : Fin 11` is joined along `C` by a simple path of length `d ≤ 5`. -/
theorem short_cycle_path {G : SimpleGraph n} {v : Fin 11 → Fin n}
    (hv : IsCycle G 11 (by omega) v) (i j : Fin 11) :
    ∃ (d : Nat) (hd : d ≤ 5) (p : Fin (d + 1) → Fin 11),
      (∀ a b : Fin (d + 1), p a = p b → a = b) ∧
      p ⟨0, by omega⟩ = i ∧
      p ⟨d, by omega⟩ = j ∧
      (∀ t : Nat, (ht : t + 1 < d + 1) →
        G.adj (v (p ⟨t, by omega⟩)) (v (p ⟨t + 1, ht⟩)) = true) ∧
      (d = 0 ↔ i = j) ∧
      (d = 1 ↔ cycAdj i j) := by
  let f := (j.val + 11 - i.val) % 11
  by_cases hf : f ≤ 5
  · refine ⟨f, hf, fun t => ⟨(i.val + t.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hval : (i.val + a.val) % 11 = (i.val + b.val) % 11 := congrArg Fin.val hab
      apply Fin.ext
      omega
    · apply Fin.ext; dsimp; omega
    · apply Fin.ext; dsimp [f]; omega
    · intro t ht
      dsimp
      have hnext : (⟨(i.val + (t + 1)) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
          ⟨(((i.val + t) % 11) + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hnext]
      exact hv.2 ⟨(i.val + t) % 11, Nat.mod_lt _ (by omega)⟩
    · constructor
      · intro h0; apply Fin.ext; dsimp [f] at h0; omega
      · intro heq; subst heq; dsimp [f]; omega
    · constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | h2)
        · exact h1
        · dsimp [f] at hf ⊢; omega
  · let b := (i.val + 11 - j.val) % 11
    have hb : b ≤ 5 := by dsimp [f, b] at hf ⊢; omega
    refine ⟨b, hb, fun t => ⟨(i.val + 11 - t.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b' hab
      have hval : (i.val + 11 - a.val) % 11 = (i.val + 11 - b'.val) % 11 := congrArg Fin.val hab
      apply Fin.ext
      omega
    · apply Fin.ext; dsimp; omega
    · apply Fin.ext; dsimp [b]; omega
    · intro t ht
      dsimp
      have hprev : (⟨(i.val + 11 - t) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
          ⟨(((i.val + 11 - (t + 1)) % 11) + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hprev]
      exact G.adj_comm (hv.2 ⟨(i.val + 11 - (t + 1)) % 11, Nat.mod_lt _ (by omega)⟩)
    · constructor
      · intro h0; apply Fin.ext; dsimp [b] at h0; omega
      · intro heq; subst heq; dsimp [b]; omega
    · constructor
      · intro h1; exact Or.inr h1
      · rintro (h1 | h2)
        · dsimp [f, b] at hf h1 ⊢; omega
        · exact h2

/-- Gluing a short cycle arc of length `d ≤ 5` with an external simple path `ext`
    forming a cycle of length `3 ≤ d + 1 + ext.length < 11` contradicts girth 11. -/
private theorem no_cycle_with_ext {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {d : Nat} {p : Fin (d + 1) → Fin 11}
    (hp_inj : ∀ a b : Fin (d + 1), p a = p b → a = b)
    (hp_adj : ∀ t : Nat, (ht : t + 1 < d + 1) →
      G.adj (v (p ⟨t, by omega⟩)) (v (p ⟨t + 1, ht⟩)) = true)
    (ext : List (Fin n))
    (hext_nd : ext.Nodup)
    (hext_disj : ∀ z ∈ ext, ¬ onCycle v z)
    (hk_lo : 3 ≤ d + 1 + ext.length)
    (hk_hi : d + 1 + ext.length < 11)
    (hclose_nil : ext.length = 0 → G.adj (v (p ⟨d, by omega⟩)) (v (p ⟨0, by omega⟩)) = true)
    (hstart : (h : 0 < ext.length) → G.adj (v (p ⟨d, by omega⟩)) ext[0] = true)
    (hmid : ∀ s : Nat, (hs : s + 1 < ext.length) → G.adj ext[s] ext[s + 1] = true)
    (hend : (h : 0 < ext.length) → G.adj ext[ext.length - 1] (v (p ⟨0, by omega⟩)) = true) :
    False := by
  let k := d + 1 + ext.length
  let w : Fin k → Fin n := fun t =>
    if h : t.val < d + 1 then v (p ⟨t.val, h⟩)
    else ext[t.val - (d + 1)]'(by omega)
  apply hg.2 k hk_lo hk_hi
  refine ⟨w, ?_, ?_⟩
  · intro a b hab
    dsimp [w] at hab
    by_cases ha : a.val < d + 1
    · by_cases hb : b.val < d + 1
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hpeq := hv.1 _ _ hab
        have hfeq := hp_inj _ _ hpeq
        exact Fin.ext (by have := congrArg Fin.val hfeq; simpa using this)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem : ext[b.val - (d + 1)]'(by omega) ∈ ext := List.getElem_mem _
        exact False.elim (hext_disj _ hmem ⟨p ⟨a.val, ha⟩, hab⟩)
    · by_cases hb : b.val < d + 1
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem : ext[a.val - (d + 1)]'(by omega) ∈ ext := List.getElem_mem _
        exact False.elim (hext_disj _ hmem ⟨p ⟨b.val, hb⟩, hab.symm⟩)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hidx := nodup_getElem_inj hext_nd (by omega) (by omega) hab
        exact Fin.ext (by omega)
  · intro t
    by_cases h1 : t.val + 1 < d + 1
    · have h0 : t.val < d + 1 := by omega
      have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hnext_lt : (t.val + 1) % k < d + 1 := by omega
      dsimp [w]
      simp only [h0, hnext_lt, ↓reduceDIte]
      have hfin : (⟨(t.val + 1) % k, hnext_lt⟩ : Fin (d + 1)) = ⟨t.val + 1, h1⟩ :=
        Fin.ext hmod
      rw [hfin]
      exact hp_adj t.val h1
    · by_cases h2 : t.val = d
      · have h0 : t.val < d + 1 := by omega
        by_cases hm : ext.length = 0
        · have hmod : (t.val + 1) % k = 0 := by
            have : t.val + 1 = k := by omega
            rw [this, Nat.mod_self]
          have hnext_lt : (t.val + 1) % k < d + 1 := by omega
          dsimp [w]
          simp only [h0, hnext_lt, ↓reduceDIte]
          have hfin1 : (⟨t.val, h0⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext h2
          have hfin2 : (⟨(t.val + 1) % k, hnext_lt⟩ : Fin (d + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [hfin1, hfin2]
          exact hclose_nil hm
        · have hmpos : 0 < ext.length := by omega
          have hmod : (t.val + 1) % k = d + 1 := by
            have : t.val + 1 = d + 1 := by omega
            rw [this]
            exact Nat.mod_eq_of_lt (by omega)
          have hnext_ge : ¬ ((t.val + 1) % k < d + 1) := by omega
          dsimp [w]
          simp only [h0, hnext_ge, ↓reduceDIte]
          have hfin1 : (⟨t.val, h0⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext h2
          rw [hfin1]
          have hidx0 : (t.val + 1) % k - (d + 1) = 0 := by omega
          simp only [hidx0]
          exact hstart hmpos
      · have h0 : ¬ (t.val < d + 1) := by omega
        by_cases h3 : t.val + 1 < k
        · have hmod : (t.val + 1) % k = t.val + 1 := Nat.mod_eq_of_lt h3
          have hnext_ge : ¬ ((t.val + 1) % k < d + 1) := by omega
          dsimp [w]
          simp only [h0, hnext_ge, ↓reduceDIte]
          have hidx : (t.val + 1) % k - (d + 1) = (t.val - (d + 1)) + 1 := by omega
          simp only [hidx]
          exact hmid (t.val - (d + 1)) (by omega)
        · have hlast : t.val + 1 = k := by omega
          have hmpos : 0 < ext.length := by omega
          have hmod : (t.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
          have hnext_lt : (t.val + 1) % k < d + 1 := by omega
          dsimp [w]
          simp only [h0, hnext_lt, ↓reduceDIte]
          have hfin2 : (⟨(t.val + 1) % k, hnext_lt⟩ : Fin (d + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
          rw [hfin2]
          have hidx : t.val - (d + 1) = ext.length - 1 := by omega
          simp only [hidx]
          exact hend hmpos

/-- Fact 1: Every 11-cycle in a graph of girth 11 is induced. -/
theorem cycle_induced {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    (i j : Fin 11) :
    G.adj (v i) (v j) = true ↔ cycAdj i j := by
  constructor
  · intro hadj
    rcases short_cycle_path hv i j with ⟨d, hd, p, hp_inj, hp0, hpd, hp_adj, hd0, hd1⟩
    by_cases h0 : d = 0
    · have hij := hd0.mp h0
      subst hij
      rw [G.loopless] at hadj; cases hadj
    · by_cases h1 : d = 1
      · exact hd1.mp h1
      · exfalso
        exact no_cycle_with_ext hg hv hp_inj hp_adj [] List.nodup_nil
          (fun _ h => by cases h) (by simp; omega) (by simp; omega)
          (fun _ => by rw [hp0, hpd]; exact G.adj_comm hadj)
          (fun h => by simp at h)
          (fun _ hs => by simp at hs)
          (fun h => by simp at h)
  · rintro (h1 | h2)
    · have hnext : j = ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hnext]; exact hv.2 i
    · have hnext : i = ⟨(j.val + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hnext]; exact G.adj_comm (hv.2 j)

/-- Fact 3: Every vertex in `U` has a unique neighbor on `C`. -/
theorem unique_cycle_neighbor {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {u : Fin n} (hnc : ¬ onCycle v u) {i j : Fin 11}
    (hi : G.adj u (v i) = true) (hj : G.adj u (v j) = true) : i = j := by
  rcases short_cycle_path hv i j with ⟨d, hd, p, hp_inj, hp0, hpd, hp_adj, hd0, _⟩
  by_cases h0 : d = 0
  · exact hd0.mp h0
  · exfalso
    exact no_cycle_with_ext hg hv hp_inj hp_adj [u] (by simp)
      (fun z hz => by rw [List.mem_singleton.mp hz]; exact hnc)
      (by simp; omega) (by simp; omega)
      (fun h => by simp at h)
      (fun _ => by rw [hpd]; exact G.adj_comm hj)
      (fun s hs => by simp at hs)
      (fun _ => by rw [hp0]; exact hi)

/-- Fact 4: `U` is an independent set. -/
theorem U_independent {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {u₁ u₂ : Fin n} (hu₁ : isU G v u₁) (hu₂ : isU G v u₂) :
    G.adj u₁ u₂ = false := by
  cases hadj : G.adj u₁ u₂
  · rfl
  · exfalso
    have hne : u₁ ≠ u₂ := G.adj_ne hadj
    rcases hu₁ with ⟨hnc₁, i, hi⟩
    rcases hu₂ with ⟨hnc₂, j, hj⟩
    rcases short_cycle_path hv i j with ⟨d, hd, p, hp_inj, hp0, hpd, hp_adj, _, _⟩
    have hnd : [u₂, u₁].Nodup := by
      simp [hne.symm]
    exact no_cycle_with_ext hg hv hp_inj hp_adj [u₂, u₁] hnd
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hnc₂
        · rw [List.mem_singleton.mp hz']; exact hnc₁)
      (by simp) (by simp; omega)
      (fun h => by simp at h)
      (fun _ => by rw [hpd]; exact G.adj_comm hj)
      (fun s hs => by
        simp at hs
        have : s = 0 := by omega
        subst this
        simp; exact G.adj_comm hadj)
      (fun _ => by rw [hp0]; exact hi)

/-- Fact 5: Every vertex in `W` has at most one neighbor in `U`. -/
theorem unique_U_neighbor {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {w u₁ u₂ : Fin n} (hw : isW G v w) (hu₁ : isU G v u₁) (hu₂ : isU G v u₂)
    (h1 : G.adj w u₁ = true) (h2 : G.adj w u₂ = true) : u₁ = u₂ := by
  apply Classical.byContradiction
  intro hne
  have hwu₁ : w ≠ u₁ := G.adj_ne h1
  have hwu₂ : w ≠ u₂ := G.adj_ne h2
  rcases hu₁ with ⟨hnc₁, i, hi⟩
  rcases hu₂ with ⟨hnc₂, j, hj⟩
  rcases short_cycle_path hv i j with ⟨d, hd, p, hp_inj, hp0, hpd, hp_adj, _, _⟩
  have hnd : [u₂, w, u₁].Nodup := by
    simp [hwu₂.symm, Ne.symm hne, hwu₁]
  exact no_cycle_with_ext hg hv hp_inj hp_adj [u₂, w, u₁] hnd
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz1
      · exact hnc₂
      · rcases List.mem_cons.mp hz1 with rfl | hz2
        · exact hw.1
        · rw [List.mem_singleton.mp hz2]; exact hnc₁)
    (by simp) (by simp; omega)
    (fun h => by simp at h)
    (fun _ => by rw [hpd]; exact G.adj_comm hj)
    (fun s hs => by
      simp at hs
      match s with
      | 0 => simp; exact G.adj_comm h2
      | 1 => simp; exact h1
      | s + 2 => omega)
    (fun _ => by rw [hp0]; exact hi)

/-- Fact 6: If `x, y ∈ W` are adjacent, they cannot have `x ~ u₁ ∈ U` and `y ~ u₂ ∈ U`. -/
theorem no_xy_two_U_neighbors {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {x y u₁ u₂ : Fin n} (hx : isW G v x) (hy : isW G v y)
    (hxy : G.adj x y = true)
    (hu₁ : isU G v u₁) (hu₂ : isU G v u₂)
    (h1 : G.adj x u₁ = true) (h2 : G.adj y u₂ = true) : False := by
  have hne_xy : x ≠ y := G.adj_ne hxy
  have hne_xu1 : x ≠ u₁ := G.adj_ne h1
  have hne_yu2 : y ≠ u₂ := G.adj_ne h2
  by_cases hu_eq : u₁ = u₂
  · subst hu_eq
    apply hg.2 3 (by omega) (by omega)
    let c3 : Fin 3 → Fin n := fun t =>
      match t.val with
      | 0 => u₁
      | 1 => x
      | _ => y
    refine ⟨c3, ?_, ?_⟩
    · intro a b hab
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      match a, b with
      | 0, 0 => rfl
      | 0, 1 => exact False.elim (hne_xu1 hab.symm)
      | 0, 2 => exact False.elim (hne_yu2 hab.symm)
      | 1, 0 => exact False.elim (hne_xu1 hab)
      | 1, 1 => rfl
      | 1, 2 => exact False.elim (hne_xy hab)
      | 2, 0 => exact False.elim (hne_yu2 hab)
      | 2, 1 => exact False.elim (hne_xy hab.symm)
      | 2, 2 => rfl
      | _ + 3, _ => omega
      | _, _ + 3 => omega
    · intro t
      rcases t with ⟨t, ht⟩
      match t with
      | 0 => exact G.adj_comm h1
      | 1 => exact hxy
      | 2 => simpa [c3] using h2
      | _ + 3 => omega
  · have hne_xu2 : x ≠ u₂ := by
      intro heq; subst heq
      rcases hu₂ with ⟨_, k, hk⟩
      rw [hx.2 k] at hk; cases hk
    have hne_yu1 : y ≠ u₁ := by
      intro heq; subst heq
      rcases hu₁ with ⟨_, k, hk⟩
      rw [hy.2 k] at hk; cases hk
    rcases hu₁ with ⟨hnc₁, i, hi⟩
    rcases hu₂ with ⟨hnc₂, j, hj⟩
    rcases short_cycle_path hv i j with ⟨d, hd, p, hp_inj, hp0, hpd, hp_adj, _, _⟩
    have hnd : [u₂, y, x, u₁].Nodup := by
      simp [hne_yu2.symm, hne_xu2.symm, Ne.symm hu_eq, hne_xy.symm, hne_yu1, hne_xu1]
    exact no_cycle_with_ext hg hv hp_inj hp_adj [u₂, y, x, u₁] hnd
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hnc₂
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact hy.1
          · rcases List.mem_cons.mp hz2 with rfl | hz3
            · exact hx.1
            · rw [List.mem_singleton.mp hz3]; exact hnc₁)
      (by simp) (by simp; omega)
      (fun h => by simp at h)
      (fun _ => by rw [hpd]; exact G.adj_comm hj)
      (fun s hs => by
        simp at hs
        match s with
        | 0 => simp; exact G.adj_comm h2
        | 1 => simp; exact G.adj_comm hxy
        | 2 => simp; exact h1
        | s + 3 => omega)
      (fun _ => by rw [hp0]; exact hi)

end SimpleGraph
end WellIndumatchedGirth11
