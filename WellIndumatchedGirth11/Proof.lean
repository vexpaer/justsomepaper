module

/-
  WellIndumatchedGirth11/Proof.lean

  Complete formal proof of Conjecture 4.1 of S. Akbari, T. Ekim, A. H. Ghodrati,
  and S. Zare (arXiv:1903.03197, Australas. J. Combin. 85(1) (2023), 61–81):
  The cycle C₁₁ is the unique connected well-indumatched graph of girth 11.

  Pure Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

public import WellIndumatchedGirth11.C11

@[expose] public section

namespace WellIndumatchedGirth11
namespace SimpleGraph

variable {n : Nat}

/-! ### General Helpers -/

/-- An injective map `Fin m → Fin m` is surjective. -/
theorem fin_surj_of_inj {m : Nat} {f : Fin m → Fin m}
    (hinj : ∀ i j : Fin m, f i = f j → i = j) :
    ∀ y : Fin m, ∃ x : Fin m, f x = y := by
  intro y
  let L := (List.finRange m).map f
  have hnd : L.Nodup := by
    have hfin := List.nodup_finRange m
    have hmap : ∀ {A : List (Fin m)}, A.Nodup → (A.map f).Nodup := by
      intro A hA
      induction A with
      | nil => exact List.nodup_nil
      | cons a rest ih =>
        rw [List.nodup_cons] at hA
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hA.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
        exact hA.1 (hinj b a hfb ▸ hb)
    exact hmap hfin
  have hlen : L.length = m := by simp [L, List.length_finRange]
  apply Classical.byContradiction
  intro hno
  have hnotmem : y ∉ L := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, _, hfx⟩
    exact hno ⟨x, hfx⟩
  have hnd' : (y :: L).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
  have hle := nodup_fin_length_le hnd'
  simp only [List.length_cons, hlen] at hle
  omega

/-- Shifting an 11-cycle by `s : Fin 11` preserves `IsCycle`, `onCycle`, `isU`, `isW`. -/
def shiftCycle (v : Fin 11 → Fin n) (s : Fin 11) : Fin 11 → Fin n :=
  fun i => v (cycAdd s i.val)

theorem shiftCycle_isCycle {G : SimpleGraph n} {v : Fin 11 → Fin n}
    (hv : IsCycle G 11 (by omega) v) (s : Fin 11) :
    IsCycle G 11 (by omega) (shiftCycle v s) := by
  refine ⟨?_, ?_⟩
  · intro i j heq
    have h1 := hv.1 _ _ heq
    have h2 := congrArg Fin.val h1
    dsimp [cycAdd] at h2
    exact Fin.ext (by omega)
  · intro i
    dsimp [shiftCycle, cycAdd]
    have hnext : (⟨(s.val + (i.val + 1) % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) =
        ⟨(((s.val + i.val) % 11) + 1) % 11, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp; try omega
    rw [hnext]
    exact hv.2 ⟨(s.val + i.val) % 11, Nat.mod_lt _ (by omega)⟩

theorem shiftCycle_onCycle_iff {v : Fin 11 → Fin n} (s : Fin 11) (x : Fin n) :
    onCycle (shiftCycle v s) x ↔ onCycle v x := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨cycAdd s i.val, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨(i.val + 11 - s.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp [shiftCycle, cycAdd]
    have : (⟨(s.val + (i.val + 11 - s.val) % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i := by
      apply Fin.ext; simp; try omega
    rw [this]; exact hi

theorem shiftCycle_isU_iff {G : SimpleGraph n} {v : Fin 11 → Fin n} (s : Fin 11) (x : Fin n) :
    isU G (shiftCycle v s) x ↔ isU G v x := by
  constructor
  · rintro ⟨hnc, i, hi⟩
    exact ⟨fun h => hnc ((shiftCycle_onCycle_iff s x).mpr h), cycAdd s i.val, hi⟩
  · rintro ⟨hnc, i, hi⟩
    refine ⟨fun h => hnc ((shiftCycle_onCycle_iff s x).mp h),
      ⟨(i.val + 11 - s.val) % 11, Nat.mod_lt _ (by omega)⟩, ?_⟩
    dsimp [shiftCycle, cycAdd]
    have : (⟨(s.val + (i.val + 11 - s.val) % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i := by
      apply Fin.ext; simp; try omega
    rw [this]; exact hi

theorem shiftCycle_isW_iff {G : SimpleGraph n} {v : Fin 11 → Fin n} (s : Fin 11) (x : Fin n) :
    isW G (shiftCycle v s) x ↔ isW G v x := by
  constructor
  · rintro ⟨hnc, hall⟩
    refine ⟨fun h => hnc ((shiftCycle_onCycle_iff s x).mpr h), fun i => ?_⟩
    have h := hall ⟨(i.val + 11 - s.val) % 11, Nat.mod_lt _ (by omega)⟩
    dsimp [shiftCycle, cycAdd] at h
    have heq : (⟨(s.val + (i.val + 11 - s.val) % 11) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i := by
      apply Fin.ext; simp; try omega
    rw [heq] at h; exact h
  · rintro ⟨hnc, hall⟩
    exact ⟨fun h => hnc ((shiftCycle_onCycle_iff s x).mp h), fun i => hall (cycAdd s i.val)⟩

/-- If `G` is connected and some vertex does not lie on `C`, then `U` is nonempty. -/
theorem exists_U_of_not_onCycle {G : SimpleGraph n} (hconn : Connected G)
    {v : Fin 11 → Fin n} {x : Fin n} (hnc : ¬ onCycle v x) :
    ∃ u : Fin n, isU G v u := by
  have hreach : Reachable G x (v ⟨0, by omega⟩) := hconn x (v ⟨0, by omega⟩)
  generalize hy : v ⟨0, by omega⟩ = y at hreach
  induction hreach with
  | refl a => exact False.elim (hnc ⟨⟨0, by omega⟩, hy⟩)
  | @step a b c hab _ ih =>
    by_cases hb : onCycle v b
    · rcases hb with ⟨i, rfl⟩
      exact ⟨a, hnc, i, hab⟩
    · exact ih hb hy

/-- Non-adjacency helper along an induced 11-cycle. -/
private theorem cyc_adj_false {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {i j : Fin 11} (h : ¬ cycAdj i j) : G.adj (v i) (v j) = false := by
  cases hadj : G.adj (v i) (v j)
  · rfl
  · exact False.elim (h ((cycle_induced hg hv i j).mp hadj))

/-- Non-adjacency helper between `u ∈ U_i` and `v j` for `j ≠ i`. -/
private theorem u_adj_cycle_false {G : SimpleGraph n} (hg : HasGirth11 G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    {u : Fin n} (hnc : ¬ onCycle v u) {i j : Fin 11}
    (hi : G.adj u (v i) = true) (hne : j ≠ i) : G.adj u (v j) = false := by
  cases hadj : G.adj u (v j)
  · rfl
  · exact False.elim (hne (unique_cycle_neighbor hg hv hnc hadj hi))

/-- An element `v i` is distinct from `v j` when `i ≠ j`. -/
private theorem cyc_ne {G : SimpleGraph n} {v : Fin 11 → Fin n}
    (hv : IsCycle G 11 (by omega) v) {i j : Fin 11} (h : i ≠ j) : v i ≠ v j :=
  fun heq => h (hv.1 i j heq)

/-- A vertex outside `C` is distinct from every `v i`. -/
private theorem ne_cycle_of_not_onCycle {v : Fin 11 → Fin n} {x : Fin n}
    (hnc : ¬ onCycle v x) (i : Fin 11) : x ≠ v i :=
  fun heq => hnc ⟨i, heq.symm⟩

/-! ### Case 2: There exists an edge `xy` inside `W` -/

theorem case2_contradiction {G : SimpleGraph n}
    (hconn : Connected G) (hg : HasGirth11 G) (hwi : WellIndumatched G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    (ih : ∀ m < n, ∀ H : SimpleGraph m, Connected H → HasGirth11 H → WellIndumatched H → m = 11)
    {x y : Fin n} (hx : isW G v x) (hy : isW G v y) (hxy : G.adj x y = true) :
    False := by
  classical
  -- Step 1: Delete `N[{x, y}]` from `G`.
  let P₁ : Fin n → Bool := fun z => decide (¬ inClosedNhd G [(x, y)] z)
  have hP₁ : ∀ z : Fin n, P₁ z = true ↔ ¬ inClosedNhd G [(x, y)] z := fun z => by
    simp [P₁]
  have hxy_im : IsInducedMatching G [(x, y)] := by
    rw [isInducedMatching_cons]
    refine ⟨hxy, ⟨(fun _ h => by cases h), List.Pairwise.nil⟩,
      (fun ⟨_, h, _⟩ => by cases h), (fun ⟨_, h, _⟩ => by cases h)⟩
  let G₁ := inducedSubgraph G P₁
  have hwi₁ : WellIndumatched G₁ := wellIndumatched_delete_closedNhd G hwi [(x, y)] hxy_im P₁ hP₁
  -- Every `v i` survives in `G₁` because `x, y ∈ W`.
  have hvP₁ : ∀ i : Fin 11, P₁ (v i) = true := by
    intro i
    rw [hP₁]
    rintro ⟨e, he, hor⟩
    rw [List.mem_singleton.mp he] at hor
    rcases hor with h1 | h2 | h3 | h4
    · exact hx.1 ⟨i, h1⟩
    · exact hy.1 ⟨i, h2⟩
    · have := G.adj_comm h3; rw [hx.2 i] at this; cases this
    · have := G.adj_comm h4; rw [hy.2 i] at this; cases this
  have hG₁_girth : HasGirth11 G₁ := inducedSubgraph_hasGirth11 G hg P₁ v hv hvP₁
  let v₁ : Fin 11 → Fin (subVerts n P₁).length :=
    fun i => Classical.choose (exists_subVert_of_prop (hvP₁ i))
  have hv₁_spec : ∀ i : Fin 11, (subVerts n P₁)[v₁ i] = v i :=
    fun i => Classical.choose_spec (exists_subVert_of_prop (hvP₁ i))
  have hv₁_cyc : IsCycle G₁ 11 (by omega) v₁ := by
    refine ⟨?_, ?_⟩
    · intro i j heq
      apply hv.1 i j
      rw [← hv₁_spec i, ← hv₁_spec j]
      exact congrArg (fun k : Fin (subVerts n P₁).length => (subVerts n P₁)[k]) heq
    · intro i
      change G.adj (subVerts n P₁)[v₁ i] (subVerts n P₁)[v₁ ⟨(i.val + 1) % 11, _⟩] = true
      rw [hv₁_spec i, hv₁_spec ⟨(i.val + 1) % 11, _⟩]
      exact hv.2 i
  -- Step 2: Take the connected component `G₂` of `v₁ 0` in `G₁`.
  let P₂ : Fin (subVerts n P₁).length → Bool := fun z => decide (Reachable G₁ (v₁ ⟨0, by omega⟩) z)
  have hP₂ : ∀ z, P₂ z = true ↔ Reachable G₁ (v₁ ⟨0, by omega⟩) z := fun z => by
    simp [P₂]
  have hP₂_closed : ∀ a b, G₁.adj a b = true → P₂ a = P₂ b := by
    intro a b hab
    apply Bool.eq_iff_iff.mpr
    rw [hP₂, hP₂]
    constructor
    · intro ha; exact ha.trans (Reachable.step hab (Reachable.refl _))
    · intro hb; exact hb.trans (Reachable.step (G₁.adj_comm hab) (Reachable.refl _))
  let G₂ := inducedSubgraph G₁ P₂
  have hconn₂ : Connected G₂ :=
    inducedSubgraph_component_connected G₁ (v₁ ⟨0, by omega⟩) P₂ hP₂
  have hwi₂ : WellIndumatched G₂ :=
    wellIndumatched_component G₁ hwi₁ P₂ hP₂_closed
  -- Every `v₁ i` is reachable from `v₁ 0` in `G₁`.
  have hv₁_reach : ∀ k : Nat, (hk : k < 11) → Reachable G₁ (v₁ ⟨0, by omega⟩) (v₁ ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.refl _
    | succ k ihk =>
      intro hk
      have hprev := ihk (by omega)
      have hadj := hv₁_cyc.2 ⟨k, by omega⟩
      have hmod : (k + 1) % 11 = k + 1 := Nat.mod_eq_of_lt hk
      have hfin : (⟨(k + 1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ⟨k + 1, hk⟩ := Fin.ext hmod
      rw [hfin] at hadj
      exact hprev.trans (Reachable.step hadj (Reachable.refl _))
  have hv₁P₂ : ∀ i : Fin 11, P₂ (v₁ i) = true := fun i => (hP₂ _).mpr (hv₁_reach i.val i.isLt)
  have hG₂_girth : HasGirth11 G₂ := inducedSubgraph_hasGirth11 G₁ hG₁_girth P₂ v₁ hv₁_cyc hv₁P₂
  -- Size of `G₂` is strictly less than `n` because `P₁ x = false`.
  have hP₁x : P₁ x = false := by
    cases h : P₁ x
    · rfl
    · exfalso
      exact ((hP₁ x).mp h) ⟨(x, y), List.mem_cons_self .., Or.inl rfl⟩
  have hlt : (subVerts (subVerts n P₁).length P₂).length < n :=
    Nat.lt_of_le_of_lt (subVerts_length_le _ P₂) (subVerts_length_lt hP₁x)
  -- Step 3: By induction hypothesis, `|V(G₂)| = 11`.
  have hm₂ : (subVerts (subVerts n P₁).length P₂).length = 11 :=
    ih _ hlt G₂ hconn₂ hG₂_girth hwi₂
  -- Step 4: Every `u ∈ U` must be deleted by `P₁`, hence `u ∈ N[{x, y}]`.
  have hU_in_Nxy : ∀ u : Fin n, isU G v u → G.adj u x = true ∨ G.adj u y = true := by
    intro u hu
    have hP₁u_false : P₁ u = false := by
      cases hpu : P₁ u
      · rfl
      · exfalso
        rcases exists_subVert_of_prop hpu with ⟨iu, hiu⟩
        rcases hu with ⟨hncu, i, hi⟩
        have hadj₁ : G₁.adj (v₁ i) iu = true := by
          change G.adj (subVerts n P₁)[v₁ i] (subVerts n P₁)[iu] = true
          rw [hv₁_spec i, hiu]; exact G.adj_comm hi
        have hreach_u : Reachable G₁ (v₁ ⟨0, by omega⟩) iu :=
          (hv₁_reach i.val i.isLt).trans (Reachable.step hadj₁ (Reachable.refl _))
        have hP₂u : P₂ iu = true := (hP₂ iu).mpr hreach_u
        rcases exists_subVert_of_prop hP₂u with ⟨iu₂, hiu₂⟩
        -- Map `Fin 11 → Fin m₂` via `v₁` lifted to `G₂`, which is injective, hence surjective!
        let v₂ : Fin 11 → Fin (subVerts (subVerts n P₁).length P₂).length :=
          fun j => Classical.choose (exists_subVert_of_prop (hv₁P₂ j))
        have hv₂_spec : ∀ j : Fin 11, (subVerts _ P₂)[v₂ j] = v₁ j :=
          fun j => Classical.choose_spec (exists_subVert_of_prop (hv₁P₂ j))
        let castFin : Fin (subVerts (subVerts n P₁).length P₂).length → Fin 11 :=
          fun k => ⟨k.val, hm₂ ▸ k.isLt⟩
        have hbij := fin_surj_of_inj (f := fun j : Fin 11 => castFin (v₂ j)) (by
          intro a b hab
          have hv2eq : v₂ a = v₂ b := Fin.ext (by simpa [castFin] using congrArg Fin.val hab)
          apply hv₁_cyc.1 a b
          rw [← hv₂_spec a, ← hv₂_spec b]
          exact congrArg (fun k => (subVerts _ P₂)[k]) hv2eq)
        rcases hbij (castFin iu₂) with ⟨j, hj⟩
        have hiu₂_eq : v₂ j = iu₂ := Fin.ext (by simpa [castFin] using congrArg Fin.val hj)
        have h1 : (subVerts _ P₂)[v₂ j] = (subVerts _ P₂)[iu₂] :=
          congrArg (fun k => (subVerts _ P₂)[k]) hiu₂_eq
        rw [hv₂_spec j, hiu₂] at h1
        have h2 : (subVerts n P₁)[v₁ j] = (subVerts n P₁)[iu] :=
          congrArg (fun k => (subVerts n P₁)[k]) h1
        rw [hv₁_spec j, hiu] at h2
        exact hncu ⟨j, h2⟩
    have hcov : inClosedNhd G [(x, y)] u := by
      apply Classical.byContradiction
      intro hnot
      have := (hP₁ u).mpr hnot
      rw [hP₁u_false] at this; cases this
    rcases hcov with ⟨e, he, hor⟩
    rw [List.mem_singleton.mp he] at hor
    rcases hor with rfl | rfl | hux | huy
    · rcases hu with ⟨_, k, hk⟩; rw [hx.2 k] at hk; cases hk
    · rcases hu with ⟨_, k, hk⟩; rw [hy.2 k] at hk; cases hk
    · exact Or.inl hux
    · exact Or.inr huy
  -- Step 5: `|U| = 1`: all vertices in `U` are equal.
  have hU_unique : ∀ u₁ u₂ : Fin n, isU G v u₁ → isU G v u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂
    rcases hU_in_Nxy u₁ hu₁ with h1x | h1y <;> rcases hU_in_Nxy u₂ hu₂ with h2x | h2y
    · exact unique_U_neighbor hg hv hx hu₁ hu₂ (G.adj_comm h1x) (G.adj_comm h2x)
    · exact False.elim (no_xy_two_U_neighbors hg hv hx hy hxy hu₁ hu₂ (G.adj_comm h1x) (G.adj_comm h2y))
    · exact False.elim (no_xy_two_U_neighbors hg hv hx hy hxy hu₂ hu₁ (G.adj_comm h2x) (G.adj_comm h1y))
    · exact unique_U_neighbor hg hv hy hu₁ hu₂ (G.adj_comm h1y) (G.adj_comm h2y)
  -- Pick the unique `u₀ ∈ U` and shift the cycle so `u₀ ~ v 0`.
  rcases exists_U_of_not_onCycle hconn hx.1 with ⟨u₀, hu₀⟩
  rcases hu₀ with ⟨hnc₀, i₀, hi₀⟩
  let vs := shiftCycle v i₀
  have hvs : IsCycle G 11 (by omega) vs := shiftCycle_isCycle hv i₀
  have hnc₀' : ¬ onCycle vs u₀ := fun h => hnc₀ ((shiftCycle_onCycle_iff i₀ u₀).mp h)
  have hu₀_adj0 : G.adj u₀ (vs ⟨0, by omega⟩) = true := by
    dsimp [vs, shiftCycle, cycAdd]
    have : (⟨i₀.val % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = i₀ := by
      apply Fin.ext; simp; try omega
    rw [this]; exact hi₀
  have hU_eq_u₀ : ∀ u : Fin n, isU G vs u → u = u₀ := by
    intro u hu
    exact hU_unique u u₀ ((shiftCycle_isU_iff i₀ u).mp hu) ⟨hnc₀, i₀, hi₀⟩
  -- Step 6: Build `M₁` (size 4) and `M₂` (size 3) with identical closed neighborhoods!
  let M₁ : List (Fin n × Fin n) :=
    [(vs ⟨0, by omega⟩, u₀),
     (vs ⟨2, by omega⟩, vs ⟨3, by omega⟩),
     (vs ⟨5, by omega⟩, vs ⟨6, by omega⟩),
     (vs ⟨8, by omega⟩, vs ⟨9, by omega⟩)]
  let M₂ : List (Fin n × Fin n) :=
    [(vs ⟨0, by omega⟩, u₀),
     (vs ⟨3, by omega⟩, vs ⟨4, by omega⟩),
     (vs ⟨7, by omega⟩, vs ⟨8, by omega⟩)]
  have hadj_cyc : ∀ i : Nat, (hi : i < 10) →
      G.adj (vs ⟨i, by omega⟩) (vs ⟨i + 1, by omega⟩) = true := by
    intro i hi
    exact (cycle_induced hg hvs ⟨i, by omega⟩ ⟨i + 1, by omega⟩).mpr (Or.inl (by dsimp; omega))
  have hna_cyc : ∀ i j : Nat, (hi : i < 11) → (hj : j < 11) →
      ¬ cycAdj ⟨i, hi⟩ ⟨j, hj⟩ → G.adj (vs ⟨i, hi⟩) (vs ⟨j, hj⟩) = false :=
    fun i j hi hj h => cyc_adj_false hg hvs h
  have hna_u : ∀ j : Nat, (hj : j < 11) → j ≠ 0 → G.adj u₀ (vs ⟨j, hj⟩) = false := by
    intro j hj hne
    exact u_adj_cycle_false hg hvs hnc₀' hu₀_adj0 (fun h => hne (congrArg Fin.val h))
  -- Helper to verify `EdgeDisjointNonAdj` for pairs of edges in `M₁` and `M₂`.
  have hcc : ∀ a b c d : Nat, (ha : a < 11) → (hb : b < 11) → (hc : c < 11) → (hd : d < 11) →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ¬ cycAdj ⟨a, ha⟩ ⟨c, hc⟩ → ¬ cycAdj ⟨a, ha⟩ ⟨d, hd⟩ →
      ¬ cycAdj ⟨b, hb⟩ ⟨c, hc⟩ → ¬ cycAdj ⟨b, hb⟩ ⟨d, hd⟩ →
      EdgeDisjointNonAdj G (vs ⟨a, ha⟩, vs ⟨b, hb⟩) (vs ⟨c, hc⟩, vs ⟨d, hd⟩) := by
    intro a b c d ha hb hc hd n1 n2 n3 n4 f1 f2 f3 f4
    exact ⟨cyc_ne hvs (fun h => n1 (congrArg Fin.val h)),
      cyc_ne hvs (fun h => n2 (congrArg Fin.val h)),
      cyc_ne hvs (fun h => n3 (congrArg Fin.val h)),
      cyc_ne hvs (fun h => n4 (congrArg Fin.val h)),
      hna_cyc a c ha hc f1, hna_cyc a d ha hd f2,
      hna_cyc b c hb hc f3, hna_cyc b d hb hd f4⟩
  have hu0c : ∀ c d : Nat, (hc : c < 11) → (hd : d < 11) →
      c ≠ 0 → d ≠ 0 →
      ¬ cycAdj ⟨0, by omega⟩ ⟨c, hc⟩ → ¬ cycAdj ⟨0, by omega⟩ ⟨d, hd⟩ →
      EdgeDisjointNonAdj G (vs ⟨0, by omega⟩, u₀) (vs ⟨c, hc⟩, vs ⟨d, hd⟩) := by
    intro c d hc hd nc nd f1 f2
    exact ⟨cyc_ne hvs (fun h => nc (congrArg Fin.val h).symm),
      cyc_ne hvs (fun h => nd (congrArg Fin.val h).symm),
      ne_cycle_of_not_onCycle hnc₀' ⟨c, hc⟩,
      ne_cycle_of_not_onCycle hnc₀' ⟨d, hd⟩,
      hna_cyc 0 c (by omega) hc f1, hna_cyc 0 d (by omega) hd f2,
      hna_u c hc nc, hna_u d hd nd⟩
  have hM₁ : IsInducedMatching G M₁ := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M₁, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact G.adj_comm hu₀_adj0
      · exact hadj_cyc 2 (by omega)
      · exact hadj_cyc 5 (by omega)
      · exact hadj_cyc 8 (by omega)
    · simp only [M₁, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_, fun _ h => False.elim h⟩
      · rintro e (rfl | rfl | rfl)
        · exact hu0c 2 3 (by omega) (by omega) (by omega) (by omega) (by simp [cycAdj]) (by simp [cycAdj])
        · exact hu0c 5 6 (by omega) (by omega) (by omega) (by omega) (by simp [cycAdj]) (by simp [cycAdj])
        · exact hu0c 8 9 (by omega) (by omega) (by omega) (by omega) (by simp [cycAdj]) (by simp [cycAdj])
      · rintro e (rfl | rfl)
        · exact hcc 2 3 5 6 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
            (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj])
        · exact hcc 2 3 8 9 (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
            (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj])
      · rintro e rfl
        exact hcc 5 6 8 9 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj])
  have hM₂ : IsInducedMatching G M₂ := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M₂, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact G.adj_comm hu₀_adj0
      · exact hadj_cyc 3 (by omega)
      · exact hadj_cyc 7 (by omega)
    · simp only [M₂, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, fun _ h => False.elim h⟩
      · rintro e (rfl | rfl)
        · exact hu0c 3 4 (by omega) (by omega) (by omega) (by omega) (by simp [cycAdj]) (by simp [cycAdj])
        · exact hu0c 7 8 (by omega) (by omega) (by omega) (by omega) (by simp [cycAdj]) (by simp [cycAdj])
      · rintro e rfl
        exact hcc 3 4 7 8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj]) (by simp [cycAdj])
  -- Show `N[V(M₁)] = V(C) ∪ N[u₀] = N[V(M₂)]`.
  have hcov_cyc_M₁ : ∀ k : Fin 11, inClosedNhd G M₁ (vs k) := by
    intro ⟨k, hk⟩
    match k with
    | 0 => exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inl rfl⟩
    | 1 => exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁],
        Or.inr (Or.inr (Or.inl ((cycle_induced hg hvs _ _).mpr (Or.inr (by simp)))))⟩
    | 2 => exact ⟨(vs ⟨2, by omega⟩, vs ⟨3, by omega⟩), by simp [M₁], Or.inl rfl⟩
    | 3 => exact ⟨(vs ⟨2, by omega⟩, vs ⟨3, by omega⟩), by simp [M₁], Or.inr (Or.inl rfl)⟩
    | 4 => exact ⟨(vs ⟨2, by omega⟩, vs ⟨3, by omega⟩), by simp [M₁],
        Or.inr (Or.inr (Or.inr ((cycle_induced hg hvs _ _).mpr (Or.inr (by simp)))))⟩
    | 5 => exact ⟨(vs ⟨5, by omega⟩, vs ⟨6, by omega⟩), by simp [M₁], Or.inl rfl⟩
    | 6 => exact ⟨(vs ⟨5, by omega⟩, vs ⟨6, by omega⟩), by simp [M₁], Or.inr (Or.inl rfl)⟩
    | 7 => exact ⟨(vs ⟨5, by omega⟩, vs ⟨6, by omega⟩), by simp [M₁],
        Or.inr (Or.inr (Or.inr ((cycle_induced hg hvs _ _).mpr (Or.inr (by simp)))))⟩
    | 8 => exact ⟨(vs ⟨8, by omega⟩, vs ⟨9, by omega⟩), by simp [M₁], Or.inl rfl⟩
    | 9 => exact ⟨(vs ⟨8, by omega⟩, vs ⟨9, by omega⟩), by simp [M₁], Or.inr (Or.inl rfl)⟩
    | 10 => exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁],
        Or.inr (Or.inr (Or.inl ((cycle_induced hg hvs _ _).mpr (Or.inl (by simp)))))⟩
    | _ + 11 => omega
  have hcov_cyc_M₂ : ∀ k : Fin 11, inClosedNhd G M₂ (vs k) := by
    intro ⟨k, hk⟩
    match k with
    | 0 => exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inl rfl⟩
    | 1 => exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂],
        Or.inr (Or.inr (Or.inl ((cycle_induced hg hvs _ _).mpr (Or.inr (by simp)))))⟩
    | 2 => exact ⟨(vs ⟨3, by omega⟩, vs ⟨4, by omega⟩), by simp [M₂],
        Or.inr (Or.inr (Or.inl ((cycle_induced hg hvs _ _).mpr (Or.inl (by simp)))))⟩
    | 3 => exact ⟨(vs ⟨3, by omega⟩, vs ⟨4, by omega⟩), by simp [M₂], Or.inl rfl⟩
    | 4 => exact ⟨(vs ⟨3, by omega⟩, vs ⟨4, by omega⟩), by simp [M₂], Or.inr (Or.inl rfl)⟩
    | 5 => exact ⟨(vs ⟨3, by omega⟩, vs ⟨4, by omega⟩), by simp [M₂],
        Or.inr (Or.inr (Or.inr ((cycle_induced hg hvs _ _).mpr (Or.inr (by simp)))))⟩
    | 6 => exact ⟨(vs ⟨7, by omega⟩, vs ⟨8, by omega⟩), by simp [M₂],
        Or.inr (Or.inr (Or.inl ((cycle_induced hg hvs _ _).mpr (Or.inl (by simp)))))⟩
    | 7 => exact ⟨(vs ⟨7, by omega⟩, vs ⟨8, by omega⟩), by simp [M₂], Or.inl rfl⟩
    | 8 => exact ⟨(vs ⟨7, by omega⟩, vs ⟨8, by omega⟩), by simp [M₂], Or.inr (Or.inl rfl)⟩
    | 9 => exact ⟨(vs ⟨7, by omega⟩, vs ⟨8, by omega⟩), by simp [M₂],
        Or.inr (Or.inr (Or.inr ((cycle_induced hg hvs _ _).mpr (Or.inr (by simp)))))⟩
    | 10 => exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂],
        Or.inr (Or.inr (Or.inl ((cycle_induced hg hvs _ _).mpr (Or.inl (by simp)))))⟩
    | _ + 11 => omega
  have hsame : ∀ z : Fin n, inClosedNhd G M₁ z ↔ inClosedNhd G M₂ z := by
    intro z
    by_cases hzc : onCycle vs z
    · rcases hzc with ⟨k, rfl⟩
      exact ⟨fun _ => hcov_cyc_M₂ k, fun _ => hcov_cyc_M₁ k⟩
    · constructor
      · rintro ⟨e, he, hor⟩
        simp only [M₁, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨0, by omega⟩, h1.symm⟩)
          · exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl h2)⟩
          · exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inr (Or.inl h3))⟩
          · exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inr (Or.inr h4))⟩
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨2, by omega⟩, h1.symm⟩)
          · exact False.elim (hzc ⟨⟨3, by omega⟩, h2.symm⟩)
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨2, by omega⟩, h3⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl hzu)⟩
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨3, by omega⟩, h4⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl hzu)⟩
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨5, by omega⟩, h1.symm⟩)
          · exact False.elim (hzc ⟨⟨6, by omega⟩, h2.symm⟩)
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨5, by omega⟩, h3⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl hzu)⟩
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨6, by omega⟩, h4⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl hzu)⟩
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨8, by omega⟩, h1.symm⟩)
          · exact False.elim (hzc ⟨⟨9, by omega⟩, h2.symm⟩)
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨8, by omega⟩, h3⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl hzu)⟩
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨9, by omega⟩, h4⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₂], Or.inr (Or.inl hzu)⟩
      · rintro ⟨e, he, hor⟩
        simp only [M₂, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨0, by omega⟩, h1.symm⟩)
          · exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inl h2)⟩
          · exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inr (Or.inl h3))⟩
          · exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inr (Or.inr h4))⟩
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨3, by omega⟩, h1.symm⟩)
          · exact False.elim (hzc ⟨⟨4, by omega⟩, h2.symm⟩)
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨3, by omega⟩, h3⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inl hzu)⟩
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨4, by omega⟩, h4⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inl hzu)⟩
        · rcases hor with h1 | h2 | h3 | h4
          · exact False.elim (hzc ⟨⟨7, by omega⟩, h1.symm⟩)
          · exact False.elim (hzc ⟨⟨8, by omega⟩, h2.symm⟩)
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨7, by omega⟩, h3⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inl hzu)⟩
          · have hzu := hU_eq_u₀ z ⟨hzc, ⟨8, by omega⟩, h4⟩
            exact ⟨(vs ⟨0, by omega⟩, u₀), by simp [M₁], Or.inr (Or.inl hzu)⟩
  have hlen := eq_length_of_same_closedNhd hwi hM₁ hM₂ hsame
  simp [M₁, M₂] at hlen

/-! ### Case 1: `W` is an independent set -/

theorem case1_contradiction {G : SimpleGraph n}
    (hg : HasGirth11 G) (hwi : WellIndumatched G)
    {v : Fin 11 → Fin n} (hv : IsCycle G 11 (by omega) v)
    (hU_ne : ∃ u : Fin n, isU G v u)
    (hW_ind : ∀ x y : Fin n, isW G v x → isW G v y → G.adj x y = false) :
    False := by
  classical
  -- Deep children of `v i`: vertices `u ∈ U_i` having at least one neighbor in `W`.
  let isDeep : Fin n → Prop := fun u => isU G v u ∧ ∃ w : Fin n, isW G v w ∧ G.adj u w = true
  let wOf : Fin n → Fin n := fun u =>
    if h : ∃ w : Fin n, isW G v w ∧ G.adj u w = true then Classical.choose h else u
  have hwOf_spec : ∀ u : Fin n, isDeep u → isW G v (wOf u) ∧ G.adj u (wOf u) = true := by
    intro u ⟨_, hex⟩
    dsimp [wOf]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let deepList : Fin 11 → List (Fin n) := fun i =>
    (List.finRange n).filter (fun u => decide (isDeep u ∧ G.adj u (v i) = true))
  let t : Fin 11 → Nat := fun i => (deepList i).length
  let deepEdges : Fin 11 → List (Fin n × Fin n) := fun i =>
    (deepList i).map (fun u => (u, wOf u))
  have hmem_deepList : ∀ i : Fin 11, ∀ u : Fin n,
      u ∈ deepList i ↔ isDeep u ∧ G.adj u (v i) = true := by
    intro i u
    simp [deepList, List.mem_filter, List.mem_finRange]
  have hdeepList_nd : ∀ i : Fin 11, (deepList i).Nodup := fun i =>
    (List.nodup_finRange n).filter _
  -- Two distinct deep vertices `u₁ ≠ u₂` produce disjoint non-adjacent edges `(u₁, wOf u₁)` and `(u₂, wOf u₂)`.
  have hdeep_pair : ∀ u₁ u₂ : Fin n, isDeep u₁ → isDeep u₂ → u₁ ≠ u₂ →
      EdgeDisjointNonAdj G (u₁, wOf u₁) (u₂, wOf u₂) := by
    intro u₁ u₂ hd₁ hd₂ hne
    have hw₁ := hwOf_spec u₁ hd₁
    have hw₂ := hwOf_spec u₂ hd₂
    have h12 : G.adj u₁ u₂ = false := U_independent hg hv hd₁.1 hd₂.1
    have hw1_ne_u2 : wOf u₁ ≠ u₂ := by
      intro heq; subst heq; rcases hd₂.1 with ⟨_, k, hk⟩; rw [hw₁.1.2 k] at hk; cases hk
    have hu1_ne_w2 : u₁ ≠ wOf u₂ := by
      intro heq; subst heq; rcases hd₁.1 with ⟨_, k, hk⟩; rw [hw₂.1.2 k] at hk; cases hk
    have hw1_ne_w2 : wOf u₁ ≠ wOf u₂ := by
      intro heq
      have h2' : G.adj (wOf u₁) u₂ = true := by rw [heq]; exact G.adj_comm hw₂.2
      exact hne (unique_U_neighbor hg hv hw₁.1 hd₁.1 hd₂.1 (G.adj_comm hw₁.2) h2')
    have hu1_w2 : G.adj u₁ (wOf u₂) = false := by
      cases h : G.adj u₁ (wOf u₂)
      · rfl
      · exfalso
        exact hne (unique_U_neighbor hg hv hw₂.1 hd₁.1 hd₂.1 (G.adj_comm h) (G.adj_comm hw₂.2))
    have hw1_u2 : G.adj (wOf u₁) u₂ = false := by
      cases h : G.adj (wOf u₁) u₂
      · rfl
      · exfalso
        exact hne (unique_U_neighbor hg hv hw₁.1 hd₁.1 hd₂.1 (G.adj_comm hw₁.2) h)
    have hw1_w2 : G.adj (wOf u₁) (wOf u₂) = false := hW_ind _ _ hw₁.1 hw₂.1
    exact ⟨hne, hu1_ne_w2, hw1_ne_u2, hw1_ne_w2, h12, hu1_w2, hw1_u2, hw1_w2⟩
  -- For any `Nodup` list `S : List (Fin 11)`, `S.flatMap deepEdges` is an induced matching of length `∑_{i ∈ S} t i`.
  have hflat_im : ∀ S : List (Fin 11), S.Nodup → IsInducedMatching G (S.flatMap deepEdges) := by
    intro S hS
    -- First show `(S.flatMap deepList).Nodup`.
    have hverts_nd : (S.flatMap deepList).Nodup := by
      induction S with
      | nil => exact List.nodup_nil
      | cons i rest ihS =>
        rw [List.nodup_cons] at hS
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hdeepList_nd i, ihS hS.2, ?_⟩
        intro u hu u' hu' heq
        subst heq
        rcases List.mem_flatMap.mp hu' with ⟨j, hj, huj⟩
        have hui := (hmem_deepList i u).mp hu
        have huj' := (hmem_deepList j u).mp huj
        have hij : i = j := unique_cycle_neighbor hg hv hui.1.1.1 hui.2 huj'.2
        exact hS.1 (hij ▸ hj)
    have hverts_deep : ∀ u ∈ S.flatMap deepList, isDeep u := by
      intro u hu
      rcases List.mem_flatMap.mp hu with ⟨i, _, hui⟩
      exact ((hmem_deepList i u).mp hui).1
    have hflat_eq : ∀ T : List (Fin 11),
        T.flatMap deepEdges = (T.flatMap deepList).map (fun u => (u, wOf u)) := by
      intro T
      induction T with
      | nil => simp
      | cons i rest ihT => simp [deepEdges, List.flatMap_cons, List.map_append, ihT]
    rw [hflat_eq S]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨u, hu, rfl⟩
      exact (hwOf_spec u (hverts_deep u hu)).2
    · rw [List.pairwise_map]
      have hpw : ∀ L : List (Fin n), L.Nodup → (∀ u ∈ L, isDeep u) →
          L.Pairwise (fun u₁ u₂ => EdgeDisjointNonAdj G (u₁, wOf u₁) (u₂, wOf u₂)) := by
        intro L hL hdeepL
        induction L with
        | nil => exact List.Pairwise.nil
        | cons u rest ihL =>
          rw [List.nodup_cons] at hL
          rw [List.pairwise_cons]
          refine ⟨?_, ihL hL.2 (fun z hz => hdeepL z (List.mem_cons_of_mem _ hz))⟩
          intro u' hu'
          have hne : u ≠ u' := fun heq => hL.1 (heq ▸ hu')
          exact hdeep_pair u u' (hdeepL u (List.mem_cons_self ..))
            (hdeepL u' (List.mem_cons_of_mem _ hu')) hne
      exact hpw _ hverts_nd hverts_deep
  -- Unified maximality theorem for `M_C ++ S.flatMap deepEdges`.
  have hmax_union : ∀ (M_C : List (Fin n × Fin n)) (S : List (Fin 11)),
      IsInducedMatching G M_C →
      S.Nodup →
      (∀ k : Fin 11, inClosedNhd G M_C (v k)) →
      (∀ i ∈ S, ∀ e ∈ M_C,
        (e.1 ≠ v i ∧ e.2 ≠ v i) ∧
        (∀ u, isU G v u → G.adj u (v i) = true → e.1 ≠ u ∧ e.2 ≠ u) ∧
        (¬ isW G v e.1 ∧ ¬ isW G v e.2)) →
      (∀ k : Fin 11, k ∉ S → ∀ u : Fin n, isU G v u → G.adj u (v k) = true → inClosedNhd G M_C u) →
      IsMaximalIM G (M_C ++ S.flatMap deepEdges) := by
    intro M_C S hMC hSnd hcovC hdisj hcovU
    have him_all : IsInducedMatching G (M_C ++ S.flatMap deepEdges) := by
      rw [isInducedMatching_append]
      refine ⟨hMC, hflat_im S hSnd, ?_⟩
      intro e he
      have hnot : ∀ x : Fin n, (x = e.1 ∨ x = e.2) → ¬ inClosedNhd G (S.flatMap deepEdges) x := by
        intro x hx ⟨e', he', hor⟩
        rcases List.mem_flatMap.mp he' with ⟨i, hiS, he'i⟩
        rcases List.mem_map.mp he'i with ⟨u, hu, rfl⟩
        have hdu := (hmem_deepList i u).mp hu
        have hw := hwOf_spec u hdu.1
        rcases hdisj i hiS e he with ⟨⟨h1v, h2v⟩, hnou, ⟨hnw1, hnw2⟩⟩
        have hne_vi : x ≠ v i := by rcases hx with rfl | rfl; exact h1v; exact h2v
        have hne_u : x ≠ u := by
          rcases hx with rfl | rfl
          · exact (hnou u hdu.1.1 hdu.2).1
          · exact (hnou u hdu.1.1 hdu.2).2
        have hnotW : ¬ isW G v x := by rcases hx with rfl | rfl; exact hnw1; exact hnw2
        rcases hor with rfl | rfl | hxu | hxw
        · exact hne_u rfl
        · exact hnotW hw.1
        · -- `G.adj x u = true`
          by_cases hxc : onCycle v x
          · rcases hxc with ⟨j, rfl⟩
            have hji : j = i := unique_cycle_neighbor hg hv hdu.1.1.1 (G.adj_comm hxu) hdu.2
            exact hne_vi (congrArg v hji)
          · rcases not_onCycle_U_or_W G v x hxc with hxU | hxW
            · have := U_independent hg hv hxU hdu.1.1; rw [hxu] at this; cases this
            · exact hnotW hxW
        · -- `G.adj x (wOf u) = true`
          by_cases hxc : onCycle v x
          · rcases hxc with ⟨j, rfl⟩
            have := G.adj_comm hxw; rw [hw.1.2 j] at this; cases this
          · rcases not_onCycle_U_or_W G v x hxc with hxU | hxW
            · have hxu_eq : x = u :=
                unique_U_neighbor hg hv hw.1 hxU hdu.1.1 (G.adj_comm hxw) (G.adj_comm hw.2)
              exact hne_u hxu_eq
            · exact hnotW hxW
      exact ⟨hnot e.1 (Or.inl rfl), hnot e.2 (Or.inr rfl)⟩
    refine ⟨him_all, ?_⟩
    intro a b hab
    by_cases hac : onCycle v a
    · rcases hac with ⟨k, rfl⟩
      exact Or.inl (inClosedNhd_append.mpr (Or.inl (hcovC k)))
    · by_cases hbc : onCycle v b
      · rcases hbc with ⟨k, rfl⟩
        exact Or.inr (inClosedNhd_append.mpr (Or.inl (hcovC k)))
      · rcases not_onCycle_U_or_W G v a hac with haU | haW <;>
          rcases not_onCycle_U_or_W G v b hbc with hbU | hbW
        · have := U_independent hg hv haU hbU; rw [hab] at this; cases this
        · -- `a ∈ U`, `b ∈ W`, so `a` is deep!
          rcases haU with ⟨hnca, k, hk⟩
          by_cases hkS : k ∈ S
          · left
            apply inClosedNhd_append.mpr; right
            refine ⟨(a, wOf a), ?_, Or.inl rfl⟩
            apply List.mem_flatMap.mpr
            refine ⟨k, hkS, List.mem_map_of_mem ((hmem_deepList k a).mpr ⟨⟨⟨hnca, k, hk⟩, b, hbW, hab⟩, hk⟩)⟩
          · exact Or.inl (inClosedNhd_append.mpr (Or.inl (hcovU k hkS a ⟨hnca, k, hk⟩ hk)))
        · -- `a ∈ W`, `b ∈ U`, so `b` is deep!
          rcases hbU with ⟨hncb, k, hk⟩
          by_cases hkS : k ∈ S
          · right
            apply inClosedNhd_append.mpr; right
            refine ⟨(b, wOf b), ?_, Or.inl rfl⟩
            apply List.mem_flatMap.mpr
            refine ⟨k, hkS, List.mem_map_of_mem ((hmem_deepList k b).mpr ⟨⟨⟨hncb, k, hk⟩, a, haW, G.adj_comm hab⟩, hk⟩)⟩
          · exact Or.inr (inClosedNhd_append.mpr (Or.inl (hcovU k hkS b ⟨hncb, k, hk⟩ hk)))
        · have := hW_ind a b haW hbW; rw [hab] at this; cases this
  -- Helper for cycle-only `M_C` of 3 edges `[(v a₁, v (a₁+1)), (v a₂, v (a₂+1)), (v a₃, v (a₃+1))]`.
  have hcyc_edge : ∀ i : Fin 11, G.adj (v i) (v (cycAdd i 1)) = true := fun i =>
    (cycle_induced hg hv i (cycAdd i 1)).mpr (Or.inl (by dsimp [cycAdd]; omega))
  have hcyc_cc : ∀ a b : Fin 11,
      let d := (b.val + 11 - a.val) % 11
      (3 ≤ d ∧ d ≤ 8) →
      EdgeDisjointNonAdj G (v a, v (cycAdd a 1)) (v b, v (cycAdd b 1)) := by
    intro a b d hd
    have hna : ∀ x y : Fin 11, ¬ cycAdj x y → G.adj (v x) (v y) = false :=
      fun x y h => cyc_adj_false hg hv h
    refine ⟨cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [d] at hd; omega),
      cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd, d] at this hd; omega),
      cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd, d] at this hd; omega),
      cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd, d] at this hd; omega),
      hna _ _ (by dsimp [cycAdj, d] at hd ⊢; omega),
      hna _ _ (by dsimp [cycAdj, cycAdd, d] at hd ⊢; omega),
      hna _ _ (by dsimp [cycAdj, cycAdd, d] at hd ⊢; omega),
      hna _ _ (by dsimp [cycAdj, cycAdd, d] at hd ⊢; omega)⟩
  -- Build `A a` and `B a` for every `a : Fin 11`.
  let MA : Fin 11 → List (Fin n × Fin n) := fun a =>
    [(v a, v (cycAdd a 1)), (v (cycAdd a 4), v (cycAdd a 5)), (v (cycAdd a 8), v (cycAdd a 9))]
  let SA : Fin 11 → List (Fin 11) := fun a =>
    [cycAdd a 2, cycAdd a 3, cycAdd a 6, cycAdd a 7, cycAdd a 10]
  let MB : Fin 11 → List (Fin n × Fin n) := fun a =>
    [(v a, v (cycAdd a 1)), (v (cycAdd a 3), v (cycAdd a 4)), (v (cycAdd a 7), v (cycAdd a 8))]
  let SB : Fin 11 → List (Fin 11) := fun a =>
    [cycAdd a 2, cycAdd a 5, cycAdd a 6, cycAdd a 9, cycAdd a 10]
  have hcyc_add_succ : ∀ (a : Fin 11) (k : Nat), cycAdd (cycAdd a k) 1 = cycAdd a (k + 1) := by
    intro a k; apply Fin.ext; dsimp [cycAdd]; omega
  -- Helper: `A a` is maximal of length `3 + t(a+2) + t(a+3) + t(a+6) + t(a+7) + t(a+10)`.
  have hA_max : ∀ a : Fin 11, IsMaximalIM G (MA a ++ (SA a).flatMap deepEdges) := by
    intro a
    apply hmax_union (MA a) (SA a)
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [MA, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hcyc_edge a
        · rw [← hcyc_add_succ a 4]; exact hcyc_edge (cycAdd a 4)
        · rw [← hcyc_add_succ a 8]; exact hcyc_edge (cycAdd a 8)
      · simp only [MA, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, fun _ h => False.elim h⟩
        · rintro e (rfl | rfl)
          · rw [← hcyc_add_succ a 4]; exact hcyc_cc a (cycAdd a 4) (by dsimp [cycAdd]; omega)
          · rw [← hcyc_add_succ a 8]; exact hcyc_cc a (cycAdd a 8) (by dsimp [cycAdd]; omega)
        · rintro e rfl
          rw [← hcyc_add_succ a 4, ← hcyc_add_succ a 8]
          exact hcyc_cc (cycAdd a 4) (cycAdd a 8) (by dsimp [cycAdd]; omega)
    · simp only [SA, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun h => h⟩⟩ <;>
        (intro h; have := congrArg Fin.val h; dsimp [cycAdd] at this; omega)
    · intro k
      have hk_eq : k = cycAdd a ((k.val + 11 - a.val) % 11) := by
        apply Fin.ext; dsimp [cycAdd]; omega
      rw [hk_eq]
      generalize hrem : (k.val + 11 - a.val) % 11 = r
      have hr : r < 11 := by rw [← hrem]; exact Nat.mod_lt _ (by omega)
      match r with
      | 0 => exact ⟨(v a, v (cycAdd a 1)), by simp [MA], Or.inl (by congr 1; apply Fin.ext; dsimp [cycAdd]; omega)⟩
      | 1 => exact ⟨(v a, v (cycAdd a 1)), by simp [MA], Or.inr (Or.inl rfl)⟩
      | 2 => exact ⟨(v a, v (cycAdd a 1)), by simp [MA], Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by dsimp [cycAdd]; omega)))))⟩
      | 3 => exact ⟨(v (cycAdd a 4), v (cycAdd a 5)), by simp [MA], Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by dsimp [cycAdd]; omega)))))⟩
      | 4 => exact ⟨(v (cycAdd a 4), v (cycAdd a 5)), by simp [MA], Or.inl rfl⟩
      | 5 => exact ⟨(v (cycAdd a 4), v (cycAdd a 5)), by simp [MA], Or.inr (Or.inl rfl)⟩
      | 6 => exact ⟨(v (cycAdd a 4), v (cycAdd a 5)), by simp [MA], Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by dsimp [cycAdd]; omega)))))⟩
      | 7 => exact ⟨(v (cycAdd a 8), v (cycAdd a 9)), by simp [MA], Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by dsimp [cycAdd]; omega)))))⟩
      | 8 => exact ⟨(v (cycAdd a 8), v (cycAdd a 9)), by simp [MA], Or.inl rfl⟩
      | 9 => exact ⟨(v (cycAdd a 8), v (cycAdd a 9)), by simp [MA], Or.inr (Or.inl rfl)⟩
      | 10 => exact ⟨(v a, v (cycAdd a 1)), by simp [MA], Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by dsimp [cycAdd]; omega)))))⟩
      | _ + 11 => omega
    · intro i hiS e he
      simp only [SA, List.mem_cons, List.not_mem_nil, or_false] at hiS
      simp only [MA, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
          fun h => h.1 ⟨a, rfl⟩, fun h => h.1 ⟨cycAdd a 1, rfl⟩⟩ <;>
          (rcases hiS with rfl | rfl | rfl | rfl | rfl <;>
            exact cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega))
      · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
          fun h => h.1 ⟨cycAdd a 4, rfl⟩, fun h => h.1 ⟨cycAdd a 5, rfl⟩⟩ <;>
          (rcases hiS with rfl | rfl | rfl | rfl | rfl <;>
            exact cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega))
      · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
          fun h => h.1 ⟨cycAdd a 8, rfl⟩, fun h => h.1 ⟨cycAdd a 9, rfl⟩⟩ <;>
          (rcases hiS with rfl | rfl | rfl | rfl | rfl <;>
            exact cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega))
    · intro k hkS u _ huk
      have hk_eq : k = cycAdd a ((k.val + 11 - a.val) % 11) := by
        apply Fin.ext; dsimp [cycAdd]; omega
      rw [hk_eq] at hkS huk
      generalize hrem : (k.val + 11 - a.val) % 11 = r at hkS huk
      have hr : r < 11 := by rw [← hrem]; exact Nat.mod_lt _ (by omega)
      match r with
      | 0 =>
        have h0 : cycAdd a 0 = a := by apply Fin.ext; dsimp [cycAdd]; omega
        rw [h0] at huk; exact ⟨(v a, v (cycAdd a 1)), by simp [MA], Or.inr (Or.inr (Or.inl huk))⟩
      | 1 => exact ⟨(v a, v (cycAdd a 1)), by simp [MA], Or.inr (Or.inr (Or.inr huk))⟩
      | 2 => exact False.elim (hkS (by simp [SA]))
      | 3 => exact False.elim (hkS (by simp [SA]))
      | 4 => exact ⟨(v (cycAdd a 4), v (cycAdd a 5)), by simp [MA], Or.inr (Or.inr (Or.inl huk))⟩
      | 5 => exact ⟨(v (cycAdd a 4), v (cycAdd a 5)), by simp [MA], Or.inr (Or.inr (Or.inr huk))⟩
      | 6 => exact False.elim (hkS (by simp [SA]))
      | 7 => exact False.elim (hkS (by simp [SA]))
      | 8 => exact ⟨(v (cycAdd a 8), v (cycAdd a 9)), by simp [MA], Or.inr (Or.inr (Or.inl huk))⟩
      | 9 => exact ⟨(v (cycAdd a 8), v (cycAdd a 9)), by simp [MA], Or.inr (Or.inr (Or.inr huk))⟩
      | 10 => exact False.elim (hkS (by simp [SA]))
      | _ + 11 => omega
  -- Helper: `B a` is maximal of length `3 + t(a+2) + t(a+5) + t(a+6) + t(a+9) + t(a+10)`.
  have hB_max : ∀ a : Fin 11, IsMaximalIM G (MB a ++ (SB a).flatMap deepEdges) := by
    intro a
    apply hmax_union (MB a) (SB a)
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [MB, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact hcyc_edge a
        · rw [← hcyc_add_succ a 3]; exact hcyc_edge (cycAdd a 3)
        · rw [← hcyc_add_succ a 7]; exact hcyc_edge (cycAdd a 7)
      · simp only [MB, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, fun _ h => False.elim h⟩
        · rintro e (rfl | rfl)
          · rw [← hcyc_add_succ a 3]; exact hcyc_cc a (cycAdd a 3) (by dsimp [cycAdd]; omega)
          · rw [← hcyc_add_succ a 7]; exact hcyc_cc a (cycAdd a 7) (by dsimp [cycAdd]; omega)
        · rintro e rfl
          rw [← hcyc_add_succ a 3, ← hcyc_add_succ a 7]
          exact hcyc_cc (cycAdd a 3) (cycAdd a 7) (by dsimp [cycAdd]; omega)
    · simp only [SB, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun h => h⟩⟩ <;>
        (intro h; have := congrArg Fin.val h; dsimp [cycAdd] at this; omega)
    · intro k
      have hk_eq : k = cycAdd a ((k.val + 11 - a.val) % 11) := by
        apply Fin.ext; dsimp [cycAdd]; omega
      rw [hk_eq]
      generalize hrem : (k.val + 11 - a.val) % 11 = r
      have hr : r < 11 := by rw [← hrem]; exact Nat.mod_lt _ (by omega)
      match r with
      | 0 => exact ⟨(v a, v (cycAdd a 1)), by simp [MB], Or.inl (by congr 1; apply Fin.ext; dsimp [cycAdd]; omega)⟩
      | 1 => exact ⟨(v a, v (cycAdd a 1)), by simp [MB], Or.inr (Or.inl rfl)⟩
      | 2 => exact ⟨(v a, v (cycAdd a 1)), by simp [MB], Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by dsimp [cycAdd]; omega)))))⟩
      | 3 => exact ⟨(v (cycAdd a 3), v (cycAdd a 4)), by simp [MB], Or.inl rfl⟩
      | 4 => exact ⟨(v (cycAdd a 3), v (cycAdd a 4)), by simp [MB], Or.inr (Or.inl rfl)⟩
      | 5 => exact ⟨(v (cycAdd a 3), v (cycAdd a 4)), by simp [MB], Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by dsimp [cycAdd]; omega)))))⟩
      | 6 => exact ⟨(v (cycAdd a 7), v (cycAdd a 8)), by simp [MB], Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by dsimp [cycAdd]; omega)))))⟩
      | 7 => exact ⟨(v (cycAdd a 7), v (cycAdd a 8)), by simp [MB], Or.inl rfl⟩
      | 8 => exact ⟨(v (cycAdd a 7), v (cycAdd a 8)), by simp [MB], Or.inr (Or.inl rfl)⟩
      | 9 => exact ⟨(v (cycAdd a 7), v (cycAdd a 8)), by simp [MB], Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by dsimp [cycAdd]; omega)))))⟩
      | 10 => exact ⟨(v a, v (cycAdd a 1)), by simp [MB], Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by dsimp [cycAdd]; omega)))))⟩
      | _ + 11 => omega
    · intro i hiS e he
      simp only [SB, List.mem_cons, List.not_mem_nil, or_false] at hiS
      simp only [MB, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
          fun h => h.1 ⟨a, rfl⟩, fun h => h.1 ⟨cycAdd a 1, rfl⟩⟩ <;>
          (rcases hiS with rfl | rfl | rfl | rfl | rfl <;>
            exact cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega))
      · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
          fun h => h.1 ⟨cycAdd a 3, rfl⟩, fun h => h.1 ⟨cycAdd a 4, rfl⟩⟩ <;>
          (rcases hiS with rfl | rfl | rfl | rfl | rfl <;>
            exact cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega))
      · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
          fun h => h.1 ⟨cycAdd a 7, rfl⟩, fun h => h.1 ⟨cycAdd a 8, rfl⟩⟩ <;>
          (rcases hiS with rfl | rfl | rfl | rfl | rfl <;>
            exact cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega))
    · intro k hkS u _ huk
      have hk_eq : k = cycAdd a ((k.val + 11 - a.val) % 11) := by
        apply Fin.ext; dsimp [cycAdd]; omega
      rw [hk_eq] at hkS huk
      generalize hrem : (k.val + 11 - a.val) % 11 = r at hkS huk
      have hr : r < 11 := by rw [← hrem]; exact Nat.mod_lt _ (by omega)
      match r with
      | 0 =>
        have h0 : cycAdd a 0 = a := by apply Fin.ext; dsimp [cycAdd]; omega
        rw [h0] at huk; exact ⟨(v a, v (cycAdd a 1)), by simp [MB], Or.inr (Or.inr (Or.inl huk))⟩
      | 1 => exact ⟨(v a, v (cycAdd a 1)), by simp [MB], Or.inr (Or.inr (Or.inr huk))⟩
      | 2 => exact False.elim (hkS (by simp [SB]))
      | 3 => exact ⟨(v (cycAdd a 3), v (cycAdd a 4)), by simp [MB], Or.inr (Or.inr (Or.inl huk))⟩
      | 4 => exact ⟨(v (cycAdd a 3), v (cycAdd a 4)), by simp [MB], Or.inr (Or.inr (Or.inr huk))⟩
      | 5 => exact False.elim (hkS (by simp [SB]))
      | 6 => exact False.elim (hkS (by simp [SB]))
      | 7 => exact ⟨(v (cycAdd a 7), v (cycAdd a 8)), by simp [MB], Or.inr (Or.inr (Or.inl huk))⟩
      | 8 => exact ⟨(v (cycAdd a 7), v (cycAdd a 8)), by simp [MB], Or.inr (Or.inr (Or.inr huk))⟩
      | 9 => exact False.elim (hkS (by simp [SB]))
      | 10 => exact False.elim (hkS (by simp [SB]))
      | _ + 11 => omega
  -- Equate `|A a| = |B a|` and `|A a| = |A 0|` to deduce `t i = t 0` for all `i : Fin 11`.
  have hlen_flat : ∀ S : List (Fin 11), (S.flatMap deepEdges).length = (S.map t).sum := by
    intro S
    induction S with
    | nil => simp
    | cons i rest ihS =>
      simp [List.flatMap_cons, List.length_append, deepEdges, t, ihS]
  have hA_len : ∀ a : Fin 11, (MA a ++ (SA a).flatMap deepEdges).length =
      3 + t (cycAdd a 2) + t (cycAdd a 3) + t (cycAdd a 6) + t (cycAdd a 7) + t (cycAdd a 10) := by
    intro a
    rw [List.length_append, hlen_flat]
    simp only [MA, SA, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have hB_len : ∀ a : Fin 11, (MB a ++ (SB a).flatMap deepEdges).length =
      3 + t (cycAdd a 2) + t (cycAdd a 5) + t (cycAdd a 6) + t (cycAdd a 9) + t (cycAdd a 10) := by
    intro a
    rw [List.length_append, hlen_flat]
    simp only [MB, SB, List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have hAB : ∀ a : Fin 11,
      t (cycAdd a 3) + t (cycAdd a 7) = t (cycAdd a 5) + t (cycAdd a 9) := by
    intro a
    have h := hwi _ _ (hA_max a) (hB_max a)
    rw [hA_len a, hB_len a] at h
    omega
  let y : Fin 11 → Nat := fun b => t b + t (cycAdd b 4)
  have hy_step2 : ∀ b : Fin 11, y b = y (cycAdd b 2) := by
    intro b
    let a : Fin 11 := cycAdd b 8
    have h := hAB a
    have h3 : cycAdd a 3 = b := by apply Fin.ext; dsimp [a, cycAdd]; omega
    have h7 : cycAdd a 7 = cycAdd b 4 := by apply Fin.ext; dsimp [a, cycAdd]; omega
    have h5 : cycAdd a 5 = cycAdd b 2 := by apply Fin.ext; dsimp [a, cycAdd]; omega
    have h9 : cycAdd a 9 = cycAdd (cycAdd b 2) 4 := by apply Fin.ext; dsimp [a, cycAdd]; omega
    rw [h3, h7, h5, h9] at h
    exact h
  have hy_const : ∀ b : Fin 11, y b = y ⟨0, by omega⟩ := by
    have h2 : ∀ k : Nat, y ⟨(2 * k) % 11, Nat.mod_lt _ (by omega)⟩ = y ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        have hstep := hy_step2 ⟨(2 * k) % 11, Nat.mod_lt _ (by omega)⟩
        have hnext : cycAdd ⟨(2 * k) % 11, Nat.mod_lt _ (by omega)⟩ 2 =
            ⟨(2 * (k + 1)) % 11, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [cycAdd]; omega
        rw [hnext] at hstep
        exact hstep.symm.trans ihk
    intro b
    have hb : b = ⟨(2 * ((6 * b.val) % 11)) % 11, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp; try omega
    rw [hb]
    exact h2 ((6 * b.val) % 11)
  have ht_const : ∀ i : Fin 11, t i = t ⟨0, by omega⟩ := by
    have hA_eq : ∀ a : Fin 11,
        3 + y (cycAdd a 2) + y (cycAdd a 3) + t (cycAdd a 10) =
        3 + y (cycAdd ⟨0, by omega⟩ 2) + y (cycAdd ⟨0, by omega⟩ 3) + t (cycAdd ⟨0, by omega⟩ 10) := by
      intro a
      have h := hwi _ _ (hA_max a) (hA_max ⟨0, by omega⟩)
      rw [hA_len a, hA_len ⟨0, by omega⟩] at h
      have h6 : ∀ x : Fin 11, cycAdd (cycAdd x 2) 4 = cycAdd x 6 := fun x =>
        Fin.ext (by dsimp [cycAdd]; omega)
      have h7 : ∀ x : Fin 11, cycAdd (cycAdd x 3) 4 = cycAdd x 7 := fun x =>
        Fin.ext (by dsimp [cycAdd]; omega)
      simp only [y, h6, h7]
      omega
    intro i
    have hi := hA_eq (cycAdd i 1)
    have h0 := hA_eq ⟨1, by omega⟩
    rw [hy_const (cycAdd (cycAdd i 1) 2), hy_const (cycAdd (cycAdd i 1) 3),
        hy_const (cycAdd ⟨0, by omega⟩ 2), hy_const (cycAdd ⟨0, by omega⟩ 3)] at hi
    rw [hy_const (cycAdd ⟨1, by omega⟩ 2), hy_const (cycAdd ⟨1, by omega⟩ 3),
        hy_const (cycAdd ⟨0, by omega⟩ 2), hy_const (cycAdd ⟨0, by omega⟩ 3)] at h0
    have h1 : cycAdd (cycAdd i 1) 10 = i := by apply Fin.ext; dsimp [cycAdd]; omega
    have h2 : cycAdd ⟨1, by omega⟩ 10 = ⟨0, by omega⟩ := Fin.ext (by dsimp [cycAdd])
    rw [h1] at hi
    rw [h2] at h0
    omega
  have hc_val : (MA ⟨0, by omega⟩ ++ (SA ⟨0, by omega⟩).flatMap deepEdges).length =
      3 + 5 * t ⟨0, by omega⟩ := by
    rw [hA_len ⟨0, by omega⟩]; simp only [ht_const]
    omega
  -- Split on `t 0 = 0` vs `t 0 ≥ 1`.
  by_cases ht0 : t ⟨0, by omega⟩ = 0
  · -- Subcase `t = 0`: every maximal induced matching has size `3`.
    -- Pick `u₀ ∈ U` (adjacent to `v i₀`) and build an induced matching of size 4!
    rcases hU_ne with ⟨u₀, hnc₀, i₀, hi₀⟩
    let M4 : List (Fin n × Fin n) :=
      [(v i₀, u₀),
       (v (cycAdd i₀ 2), v (cycAdd i₀ 3)),
       (v (cycAdd i₀ 5), v (cycAdd i₀ 6)),
       (v (cycAdd i₀ 8), v (cycAdd i₀ 9))]
    have hu_na : ∀ k : Nat, (hk : k < 11) → k ≠ 0 → G.adj u₀ (v (cycAdd i₀ k)) = false := by
      intro k hk hne
      exact u_adj_cycle_false hg hv hnc₀ hi₀ (fun h => by
        have := congrArg Fin.val h; dsimp [cycAdd] at this; omega)
    have hu0c : ∀ k : Nat, (hk : k + 1 < 11) → k ≠ 0 → k ≠ 1 → k ≠ 10 → k + 1 ≠ 10 →
        EdgeDisjointNonAdj G (v i₀, u₀) (v (cycAdd i₀ k), v (cycAdd i₀ (k + 1))) := by
      intro k hk h1 h2 h3 h4
      exact ⟨cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega),
        cyc_ne hv (fun h => by have := congrArg Fin.val h; dsimp [cycAdd] at this; omega),
        ne_cycle_of_not_onCycle hnc₀ _,
        ne_cycle_of_not_onCycle hnc₀ _,
        cyc_adj_false hg hv (by dsimp [cycAdj, cycAdd]; omega),
        cyc_adj_false hg hv (by dsimp [cycAdj, cycAdd]; omega),
        hu_na k (by omega) h1,
        hu_na (k + 1) hk (by omega)⟩
    have hM4_im : IsInducedMatching G M4 := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [M4, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact G.adj_comm hi₀
        · rw [← hcyc_add_succ i₀ 2]; exact hcyc_edge (cycAdd i₀ 2)
        · rw [← hcyc_add_succ i₀ 5]; exact hcyc_edge (cycAdd i₀ 5)
        · rw [← hcyc_add_succ i₀ 8]; exact hcyc_edge (cycAdd i₀ 8)
      · simp only [M4, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, fun _ h => False.elim h⟩
        · rintro e (rfl | rfl | rfl)
          · exact hu0c 2 (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hu0c 5 (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact hu0c 8 (by omega) (by omega) (by omega) (by omega) (by omega)
        · rintro e (rfl | rfl)
          · rw [← hcyc_add_succ i₀ 2, ← hcyc_add_succ i₀ 5]
            exact hcyc_cc (cycAdd i₀ 2) (cycAdd i₀ 5) (by dsimp [cycAdd]; omega)
          · rw [← hcyc_add_succ i₀ 2, ← hcyc_add_succ i₀ 8]
            exact hcyc_cc (cycAdd i₀ 2) (cycAdd i₀ 8) (by dsimp [cycAdd]; omega)
        · rintro e rfl
          rw [← hcyc_add_succ i₀ 5, ← hcyc_add_succ i₀ 8]
          exact hcyc_cc (cycAdd i₀ 5) (cycAdd i₀ 8) (by dsimp [cycAdd]; omega)
    rcases exists_maximal_extension G M4 hM4_im with ⟨M_ext, hmax4⟩
    have heq := hwi _ _ hmax4 (hA_max ⟨0, by omega⟩)
    rw [hc_val, ht0, List.length_append] at heq
    simp only [M4, List.length_cons, List.length_nil] at heq
    omega
  · -- Subcase `t ≥ 1`: pick `u₀ ∈ deepList 0` and build `M*` of size `3 + 6 * t 0`.
    have ht_pos : 0 < (deepList ⟨0, by omega⟩).length := by change 0 < t ⟨0, by omega⟩; omega
    let u₀ : Fin n := (deepList ⟨0, by omega⟩)[0]'ht_pos
    have hu₀_mem : u₀ ∈ deepList ⟨0, by omega⟩ := List.getElem_mem ht_pos
    have hu₀_deep := (hmem_deepList ⟨0, by omega⟩ u₀).mp hu₀_mem
    let MstarC : List (Fin n × Fin n) :=
      [(v ⟨0, by omega⟩, u₀),
       (v ⟨3, by omega⟩, v ⟨4, by omega⟩),
       (v ⟨7, by omega⟩, v ⟨8, by omega⟩)]
    let Sstar : List (Fin 11) :=
      [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩]
    have hMstarC_im : IsInducedMatching G MstarC := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [MstarC, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact G.adj_comm hu₀_deep.2
        · exact (cycle_induced hg hv _ _).mpr (Or.inl (by simp))
        · exact (cycle_induced hg hv _ _).mpr (Or.inl (by simp))
      · simp only [MstarC, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, fun _ h => False.elim h⟩
        · rintro e (rfl | rfl)
          · exact ⟨cyc_ne hv (by simp), cyc_ne hv (by simp),
              ne_cycle_of_not_onCycle hu₀_deep.1.1.1 _, ne_cycle_of_not_onCycle hu₀_deep.1.1.1 _,
              cyc_adj_false hg hv (by simp [cycAdj]), cyc_adj_false hg hv (by simp [cycAdj]),
              u_adj_cycle_false hg hv hu₀_deep.1.1.1 hu₀_deep.2 (by simp),
              u_adj_cycle_false hg hv hu₀_deep.1.1.1 hu₀_deep.2 (by simp)⟩
          · exact ⟨cyc_ne hv (by simp), cyc_ne hv (by simp),
              ne_cycle_of_not_onCycle hu₀_deep.1.1.1 _, ne_cycle_of_not_onCycle hu₀_deep.1.1.1 _,
              cyc_adj_false hg hv (by simp [cycAdj]), cyc_adj_false hg hv (by simp [cycAdj]),
              u_adj_cycle_false hg hv hu₀_deep.1.1.1 hu₀_deep.2 (by simp),
              u_adj_cycle_false hg hv hu₀_deep.1.1.1 hu₀_deep.2 (by simp)⟩
        · rintro e rfl
          exact ⟨cyc_ne hv (by simp), cyc_ne hv (by simp),
            cyc_ne hv (by simp), cyc_ne hv (by simp),
            cyc_adj_false hg hv (by simp [cycAdj]), cyc_adj_false hg hv (by simp [cycAdj]),
            cyc_adj_false hg hv (by simp [cycAdj]), cyc_adj_false hg hv (by simp [cycAdj])⟩
    have hMstar_max : IsMaximalIM G (MstarC ++ Sstar.flatMap deepEdges) := by
      apply hmax_union MstarC Sstar hMstarC_im
      · simp [Sstar]
      · intro ⟨k, hk⟩
        match k with
        | 0 => exact ⟨(v ⟨0, by omega⟩, u₀), by simp [MstarC], Or.inl rfl⟩
        | 1 => exact ⟨(v ⟨0, by omega⟩, u₀), by simp [MstarC],
            Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inr (by simp)))))⟩
        | 2 => exact ⟨(v ⟨3, by omega⟩, v ⟨4, by omega⟩), by simp [MstarC],
            Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by simp)))))⟩
        | 3 => exact ⟨(v ⟨3, by omega⟩, v ⟨4, by omega⟩), by simp [MstarC], Or.inl rfl⟩
        | 4 => exact ⟨(v ⟨3, by omega⟩, v ⟨4, by omega⟩), by simp [MstarC], Or.inr (Or.inl rfl)⟩
        | 5 => exact ⟨(v ⟨3, by omega⟩, v ⟨4, by omega⟩), by simp [MstarC],
            Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by simp)))))⟩
        | 6 => exact ⟨(v ⟨7, by omega⟩, v ⟨8, by omega⟩), by simp [MstarC],
            Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by simp)))))⟩
        | 7 => exact ⟨(v ⟨7, by omega⟩, v ⟨8, by omega⟩), by simp [MstarC], Or.inl rfl⟩
        | 8 => exact ⟨(v ⟨7, by omega⟩, v ⟨8, by omega⟩), by simp [MstarC], Or.inr (Or.inl rfl)⟩
        | 9 => exact ⟨(v ⟨7, by omega⟩, v ⟨8, by omega⟩), by simp [MstarC],
            Or.inr (Or.inr (Or.inr ((cycle_induced hg hv _ _).mpr (Or.inr (by simp)))))⟩
        | 10 => exact ⟨(v ⟨0, by omega⟩, u₀), by simp [MstarC],
            Or.inr (Or.inr (Or.inl ((cycle_induced hg hv _ _).mpr (Or.inl (by simp)))))⟩
        | _ + 11 => omega
      · intro i hiS e he
        simp only [Sstar, List.mem_cons, List.not_mem_nil, or_false] at hiS
        simp only [MstarC, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · refine ⟨⟨?_, ne_cycle_of_not_onCycle hu₀_deep.1.1.1 i⟩, ?_,
            fun h => h.1 ⟨⟨0, by omega⟩, rfl⟩,
            fun h => by rw [h.2 ⟨0, by omega⟩] at hu₀_deep; cases hu₀_deep.2⟩
          · rcases hiS with rfl | rfl | rfl | rfl | rfl | rfl <;> exact cyc_ne hv (by simp)
          · intro u hu hui
            refine ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, ?_⟩
            intro heq; subst heq
            have h0i := unique_cycle_neighbor hg hv hu.1 hu₀_deep.2 hui
            rcases hiS with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h0i
        · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
            fun h => h.1 ⟨⟨3, by omega⟩, rfl⟩, fun h => h.1 ⟨⟨4, by omega⟩, rfl⟩⟩ <;>
            (rcases hiS with rfl | rfl | rfl | rfl | rfl | rfl <;> exact cyc_ne hv (by simp))
        · refine ⟨⟨?_, ?_⟩, fun u hu _ => ⟨(ne_cycle_of_not_onCycle hu.1 _).symm, (ne_cycle_of_not_onCycle hu.1 _).symm⟩,
            fun h => h.1 ⟨⟨7, by omega⟩, rfl⟩, fun h => h.1 ⟨⟨8, by omega⟩, rfl⟩⟩ <;>
            (rcases hiS with rfl | rfl | rfl | rfl | rfl | rfl <;> exact cyc_ne hv (by simp))
      · intro ⟨k, hk⟩ hkS u _ huk
        match k with
        | 0 => exact ⟨(v ⟨0, by omega⟩, u₀), by simp [MstarC], Or.inr (Or.inr (Or.inl huk))⟩
        | 1 => exact False.elim (hkS (by simp [Sstar]))
        | 2 => exact False.elim (hkS (by simp [Sstar]))
        | 3 => exact ⟨(v ⟨3, by omega⟩, v ⟨4, by omega⟩), by simp [MstarC], Or.inr (Or.inr (Or.inl huk))⟩
        | 4 => exact ⟨(v ⟨3, by omega⟩, v ⟨4, by omega⟩), by simp [MstarC], Or.inr (Or.inr (Or.inr huk))⟩
        | 5 => exact False.elim (hkS (by simp [Sstar]))
        | 6 => exact False.elim (hkS (by simp [Sstar]))
        | 7 => exact ⟨(v ⟨7, by omega⟩, v ⟨8, by omega⟩), by simp [MstarC], Or.inr (Or.inr (Or.inl huk))⟩
        | 8 => exact ⟨(v ⟨7, by omega⟩, v ⟨8, by omega⟩), by simp [MstarC], Or.inr (Or.inr (Or.inr huk))⟩
        | 9 => exact False.elim (hkS (by simp [Sstar]))
        | 10 => exact False.elim (hkS (by simp [Sstar]))
        | _ + 11 => omega
    have heq := hwi _ _ hMstar_max (hA_max ⟨0, by omega⟩)
    rw [hc_val, List.length_append, hlen_flat] at heq
    simp only [MstarC, Sstar, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at heq
    simp only [ht_const] at heq
    omega

/-! ### Main Theorem: Conjecture 4.1 of Akbari–Ekim–Ghodrati–Zare (2019/2023) -/

/-- Strong-induction core: any connected well-indumatched graph of girth 11 has exactly 11 vertices. -/
theorem order_eq_11_of_connected_girth11_wellIndumatched :
    ∀ n : Nat, ∀ G : SimpleGraph n,
      Connected G → HasGirth11 G → WellIndumatched G → n = 11 := by
  intro n
  suffices ∀ m n : Nat, n ≤ m → ∀ G : SimpleGraph n,
      Connected G → HasGirth11 G → WellIndumatched G → n = 11 by
    exact this n n (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro n hle G _ hg _
    have hn0 : n = 0 := by omega
    subst hn0
    rcases hg.1 with ⟨v, _⟩
    exact Fin.elim0 (v ⟨0, by omega⟩)
  | succ m ih =>
    intro n hle G hconn hg hwi
    by_cases hnm : n ≤ m
    · exact ih n hnm G hconn hg hwi
    · have ih_lt : ∀ k < n, ∀ H : SimpleGraph k,
          Connected H → HasGirth11 H → WellIndumatched H → k = 11 := by
        intro k hk
        exact ih k (by omega)
      rcases hg.1 with ⟨v, hv⟩
      -- Since `v : Fin 11 → Fin n` is injective, `11 ≤ n`.
      have hge11 : 11 ≤ n := by
        have hnd : ((List.finRange 11).map v).Nodup := by
          have hmap : ∀ {A : List (Fin 11)}, A.Nodup → (A.map v).Nodup := by
            intro A hA
            induction A with
            | nil => exact List.nodup_nil
            | cons a rest ihA =>
              rw [List.nodup_cons] at hA
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihA hA.2⟩
              intro hmem
              rcases List.mem_map.mp hmem with ⟨b, hb, hvb⟩
              exact hA.1 (hv.1 b a hvb ▸ hb)
          exact hmap (List.nodup_finRange 11)
        have hle' := nodup_fin_length_le hnd
        simp [List.length_finRange] at hle'
        exact hle'
      by_cases hgt : 11 < n
      · exfalso
        -- There exists a vertex outside `C`.
        have hex_out : ∃ x : Fin n, ¬ onCycle v x := by
          apply Classical.byContradiction
          intro hall
          have hsub : ∀ x ∈ List.finRange n, x ∈ (List.finRange 11).map v := by
            intro x _
            have hx : onCycle v x := Classical.byContradiction (fun h => hall ⟨x, h⟩)
            rcases hx with ⟨i, rfl⟩
            exact List.mem_map_of_mem (List.mem_finRange i)
          have hle' := nodup_length_le_of_subset (List.nodup_finRange n) hsub
          simp [List.length_finRange] at hle'
          omega
        rcases hex_out with ⟨x₀, hx₀⟩
        have hU_ne : ∃ u : Fin n, isU G v u := exists_U_of_not_onCycle hconn hx₀
        by_cases hW_edge : ∃ x y : Fin n, isW G v x ∧ isW G v y ∧ G.adj x y = true
        · rcases hW_edge with ⟨x, y, hx, hy, hxy⟩
          exact case2_contradiction hconn hg hwi hv ih_lt hx hy hxy
        · have hW_ind : ∀ x y : Fin n, isW G v x → isW G v y → G.adj x y = false := by
            intro x y hx hy
            cases h : G.adj x y
            · rfl
            · exact False.elim (hW_edge ⟨x, y, hx, hy, h⟩)
          exact case1_contradiction hg hwi hv hU_ne hW_ind
      · omega

/-- **Conjecture 4.1 of Akbari, Ekim, Ghodrati, and Zare (2019 / 2023)** (Proved):
    Every connected well-indumatched graph of girth 11 is isomorphic to `C₁₁`. -/
theorem akbari_conjecture_4_1 {n : Nat} (G : SimpleGraph n)
    (hconn : Connected G) (hg : HasGirth11 G) (hwi : WellIndumatched G) :
    IsIsoToC11 G := by
  have hn : n = 11 := order_eq_11_of_connected_girth11_wellIndumatched n G hconn hg hwi
  refine ⟨hn, ?_⟩
  subst hn
  rcases hg.1 with ⟨v, hv⟩
  refine ⟨v, hv.1, fin_surj_of_inj hv.1, ?_⟩
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [cycle_induced hg hv i j, C11_adj_iff i j]

/-- Any maximal induced matching has cardinal three after transport along a C11 isomorphism. -/
theorem maximal_length_of_iso {n : Nat} (G : SimpleGraph n)
    (hiso : IsIsoToC11 G) (M : List (Fin n × Fin n)) (hM : IsMaximalIM G M) :
    M.length = 3 := by
  rcases hiso with ⟨rfl, v, hinj, hinv, hadj⟩
  let pre : Fin 11 → Fin 11 := fun x => Classical.choose (hinv x)
  have hpre : ∀ x : Fin 11, v (pre x) = x := fun x => Classical.choose_spec (hinv x)
  have hpre_inj : ∀ x y : Fin 11, pre x = pre y → x = y := by
    intro x y h; rw [← hpre x, ← hpre y, h]
  have hpull : ∀ M : List (Fin 11 × Fin 11), IsMaximalIM G M →
      IsMaximalIM C11 (M.map (fun e => (pre e.1, pre e.2))) := by
    intro M ⟨⟨hMadj, hMpw⟩, hMmax⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      have h := hMadj e' he'
      rw [← hpre e'.1, ← hpre e'.2, hadj] at h
      exact h
    · rw [List.pairwise_map]
      refine hMpw.imp ?_
      intro e₁ e₂ ⟨n1, n2, n3, n4, f1, f2, f3, f4⟩
      refine ⟨fun h => n1 (hpre_inj _ _ h), fun h => n2 (hpre_inj _ _ h),
        fun h => n3 (hpre_inj _ _ h), fun h => n4 (hpre_inj _ _ h), ?_, ?_, ?_, ?_⟩
      · rw [← hadj, hpre, hpre]; exact f1
      · rw [← hadj, hpre, hpre]; exact f2
      · rw [← hadj, hpre, hpre]; exact f3
      · rw [← hadj, hpre, hpre]; exact f4
    · intro a b hab
      have habG : G.adj (v a) (v b) = true := by rw [hadj]; exact hab
      have hmap_cov : ∀ x : Fin 11, inClosedNhd G M (v x) →
          inClosedNhd C11 (M.map (fun e => (pre e.1, pre e.2))) x := by
        intro x ⟨e, he, hor⟩
        refine ⟨(pre e.1, pre e.2), List.mem_map_of_mem he, ?_⟩
        rcases hor with h1 | h2 | h3 | h4
        · exact Or.inl (hinj _ _ (by rw [hpre]; exact h1))
        · exact Or.inr (Or.inl (hinj _ _ (by rw [hpre]; exact h2)))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hadj, hpre]; exact h3)))
        · exact Or.inr (Or.inr (Or.inr (by rw [← hadj, hpre]; exact h4)))
      rcases hMmax (v a) (v b) habG with ha | hb
      · exact Or.inl (hmap_cov a ha)
      · exact Or.inr (hmap_cov b hb)
  have h := C11_maximal_im_length (hpull M hM)
  simpa only [List.length_map] using h

/-- Complete characterization: `G` is connected, has girth 11, and is well-indumatched
    if and only if `G` is isomorphic to `C₁₁`. -/
theorem akbari_conjecture_4_1_iff {n : Nat} (G : SimpleGraph n) :
    (Connected G ∧ HasGirth11 G ∧ WellIndumatched G) ↔ IsIsoToC11 G := by
  constructor
  · rintro ⟨hconn, hg, hwi⟩
    exact akbari_conjecture_4_1 G hconn hg hwi
  · rintro ⟨rfl, v, hinj, hsurj, hadj⟩
    have hinv : ∀ x : Fin 11, ∃ i : Fin 11, v i = x := hsurj
    -- Transfer `Connected`, `HasGirth11`, `WellIndumatched` from `C11` via `v`.
    have hconn : Connected G := by
      have hlift : ∀ {a b : Fin 11}, Reachable C11 a b → Reachable G (v a) (v b) := by
        intro a b hr
        induction hr with
        | refl => exact Reachable.refl _
        | step hab _ ih => exact Reachable.step (by rw [hadj]; exact hab) ih
      intro x y
      rcases hinv x with ⟨a, rfl⟩
      rcases hinv y with ⟨b, rfl⟩
      exact hlift (C11_connected a b)
    have hg : HasGirth11 G := by
      refine ⟨⟨v, hinj, fun i => ?_⟩, ?_⟩
      · rw [hadj]; rw [C11_adj_iff]; left; dsimp; omega
      · intro k hk hlt ⟨w, hwinj, hwadj⟩
        let w' : Fin k → Fin 11 := fun t => Classical.choose (hinv (w t))
        have hw' : ∀ t : Fin k, v (w' t) = w t := fun t => Classical.choose_spec (hinv (w t))
        apply C11_hasGirth11.2 k hk hlt
        refine ⟨w', ?_, ?_⟩
        · intro a b hab
          apply hwinj a b
          rw [← hw' a, ← hw' b, hab]
        · intro t
          have h := hwadj t
          rw [← hw' t, ← hw' ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩, hadj] at h
          exact h
    have hwi : WellIndumatched G := by
      have hiso : IsIsoToC11 G := ⟨rfl, v, hinj, hsurj, hadj⟩
      intro M₁ M₂ h₁ h₂
      exact (maximal_length_of_iso G hiso M₁ h₁).trans (maximal_length_of_iso G hiso M₂ h₂).symm
    exact ⟨hconn, hg, hwi⟩

end SimpleGraph
end WellIndumatchedGirth11
