module
public import FormalConjectures.Wikipedia.LinearArboricityConjecture
@[expose] public section

open SimpleGraph LinearArboricityConjecture

theorem fc_maxDegree_le_of_decomposition {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : HasLinearForestDecomposition G k) :
    G.maxDegree ≤ 2 * k := by
  classical
  obtain ⟨D, hd, hc⟩ := h
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  rw [← G.ncard_neighborSet]
  have hsub : G.neighborSet v ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin k)), (D i).neighborSet v := by
    intro w hw
    obtain ⟨i, hi, _⟩ := (hc v w).mp hw
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hi⟩⟩
  calc
    _ ≤ (⋃ i ∈ (Finset.univ : Finset (Fin k)), (D i).neighborSet v).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ∑ i : Fin k, ((D i).neighborSet v).ncard :=
      Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum (fun i _ ↦ (hd i).1.2 v)
    _ = 2 * k := by simp [Nat.mul_comm]

#print axioms fc_maxDegree_le_of_decomposition
theorem from_single_edge_acyclic {V : Type} (e : Sym2 V) :
    (fromEdgeSet {e}).IsAcyclic := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    change (edge u v).IsAcyclic
    by_cases h : u = v
    · subst v
      simp
    · simpa using
        (isAcyclic_bot (V := V)).sup_edge_of_not_reachable
          (not_congr reachable_bot |>.mpr h)

theorem from_single_edge_degree {V : Type} [Fintype V] (e : Sym2 V) (v : V) :
    ((fromEdgeSet {e}).neighborSet v).ncard ≤ 1 := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    change ((edge a b).neighborSet v).ncard ≤ 1
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro x y hx hy
    change (edge a b).Adj v x at hx
    change (edge a b).Adj v y at hy
    rw [edge_adj] at hx hy
    grind


theorem fc_decomposition_exists {V : Type} [Fintype V]
    (G : SimpleGraph V) : ∃ k, HasLinearForestDecomposition G k := by
  classical
  let e := (Fintype.equivFin G.edgeSet).symm
  let D : Fin (Fintype.card G.edgeSet) → SimpleGraph V :=
    fun i ↦ fromEdgeSet {(e i).val}
  refine ⟨_, D, ?_, ?_⟩
  · intro i
    refine ⟨⟨from_single_edge_acyclic _, fun v ↦ (from_single_edge_degree _ v).trans (by decide)⟩, ?_⟩
    intro u v h
    change (fromEdgeSet {(e i).val}).Adj u v at h
    rw [fromEdgeSet_adj, Set.mem_singleton_iff] at h
    change s(u, v) ∈ G.edgeSet
    rw [h.1]
    exact (e i).property
  · intro u v
    constructor
    · intro h
      let z : G.edgeSet := ⟨s(u, v), h⟩
      refine ⟨e.symm z, ?_, ?_⟩
      · change (fromEdgeSet {(e (e.symm z)).val}).Adj u v
        rw [fromEdgeSet_adj, Set.mem_singleton_iff, e.apply_symm_apply]
        exact ⟨rfl, h.ne⟩
      · intro j hj
        change (fromEdgeSet {(e j).val}).Adj u v at hj
        rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hj
        apply e.injective
        apply Subtype.ext
        simpa [z] using hj.1.symm
    · rintro ⟨i, hi, _⟩
      change (fromEdgeSet {(e i).val}).Adj u v at hi
      rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hi
      change s(u, v) ∈ G.edgeSet
      rw [hi.1]
      exact (e i).property

theorem fc_linearArboricity_lower {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree + 1) / 2 ≤ linearArboricity G := by
  have hn : {k | HasLinearForestDecomposition G k}.Nonempty := fc_decomposition_exists G
  have hm : HasLinearForestDecomposition G (linearArboricity G) := Nat.sInf_mem hn
  have h := fc_maxDegree_le_of_decomposition G (linearArboricity G) hm
  omega

#print axioms fc_decomposition_exists
#print axioms fc_linearArboricity_lower


theorem prism_maxDegree {V : Type} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) [DecidableRel T.Adj] [DecidableEq V]
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).boxProd T).Adj] :
    ((⊤ : SimpleGraph (Fin 2)).boxProd T).maxDegree = T.maxDegree + 1 := by
  let G := (⊤ : SimpleGraph (Fin 2)).boxProd T
  let _ : DecidableRel G.Adj := inferInstanceAs (DecidableRel ((⊤ : SimpleGraph (Fin 2)).boxProd T).Adj)
  have h0 (x : Fin 2 × V) : G.degree x = 1 + T.degree x.2 := by
    change ((⊤ : SimpleGraph (Fin 2)).boxProd T).degree x = _
    rw [SimpleGraph.degree_boxProd]
    simp [SimpleGraph.complete_graph_degree]
  have h (x : Fin 2 × V) : (G.neighborSet x).ncard = 1 + (T.neighborSet x.2).ncard := by
    simpa only [← SimpleGraph.ncard_neighborSet] using h0 x
  change G.maxDegree = T.maxDegree + 1
  apply le_antisymm
  · apply G.maxDegree_le_of_forall_degree_le
    intro x
    simp only [← SimpleGraph.ncard_neighborSet] at ⊢
    rw [h]
    have hh := T.degree_le_maxDegree x.2
    simp only [← SimpleGraph.ncard_neighborSet] at hh
    omega
  · obtain ⟨v, hv⟩ := T.exists_maximal_degree_vertex
    have hh := G.degree_le_maxDegree (0, v)
    simp only [← SimpleGraph.ncard_neighborSet] at hh hv
    rw [h (0, v), ← hv] at hh
    omega

#print axioms prism_maxDegree


open scoped SimpleGraph

theorem matching_isLinearForest {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ∀ v, (G.neighborSet v).ncard ≤ 1) : IsLinearForest G := by
  constructor
  · intro v p hp
    have hs : p.snd ∈ G.neighborSet v := p.adj_snd hp.not_nil
    have ht : p.penultimate ∈ G.neighborSet v := (p.adj_penultimate hp.not_nil).symm
    exact hp.snd_ne_penultimate ((Set.ncard_le_one_iff (Set.toFinite _)).mp (h v) hs ht)
  · intro v
    exact (h v).trans (by decide)

theorem linearForest_upper_one {V : Type} (G : SimpleGraph V)
    (h : IsLinearForest G) : linearArboricity G ≤ 1 := by
  have h' : HasLinearForestDecomposition G 1 := by
    refine ⟨fun _ ↦ G, fun _ ↦ ⟨h, le_rfl⟩, ?_⟩
    intro u v
    constructor
    · intro huv
      exact ⟨0, huv, fun i _ ↦ Subsingleton.elim i 0⟩
    · rintro ⟨_, h, _⟩
      exact h
  exact Nat.sInf_le h'

theorem isAcyclic_of_le_one_la {V : Type} (G : SimpleGraph V)
    (hm : HasLinearForestDecomposition G (linearArboricity G))
    (h : linearArboricity G ≤ 1) : G.IsAcyclic := by
  obtain ⟨D, hd, hc⟩ := hm
  by_cases hz : linearArboricity G = 0
  · have hg : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      obtain ⟨i, _, _⟩ := (hc u v).mp huv
      have hi := i.isLt
      omega
    simp [hg]
  · have hpos : 0 < linearArboricity G := Nat.pos_of_ne_zero hz
    let i : Fin (linearArboricity G) := ⟨0,hpos⟩
    have hg : G ≤ D i := by
      intro u v huv
      obtain ⟨j,hj,_⟩ := (hc u v).mp huv
      have heq : j = i := by
        apply Fin.ext
        change j.val = 0
        omega
      simpa [heq] using hj
    exact IsAcyclic.anti hg (hd i).1.1

theorem prism_decomp_two {V : Type} [Fintype V] (T : SimpleGraph V)
    (hd : ∀ v, (T.neighborSet v).ncard ≤ 1) :
    HasLinearForestDecomposition ((⊤ : SimpleGraph (Fin 2)).boxProd T) 2 := by
  let A := (⊤ : SimpleGraph (Fin 2)).boxProd (⊥ : SimpleGraph V)
  let B := (⊥ : SimpleGraph (Fin 2)).boxProd T
  have ha : ∀ v, (A.neighborSet v).ncard ≤ 1 := by
    intro v
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro x y hx hy
    change A.Adj v x at hx
    change A.Adj v y at hy
    simp [A, boxProd_adj] at hx hy
    apply Prod.ext
    · have : x.1 = y.1 := by omega
      exact this
    · exact hx.2.symm.trans hy.2
  have hb : ∀ v, (B.neighborSet v).ncard ≤ 1 := by
    intro v
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro x y hx hy
    change B.Adj v x at hx
    change B.Adj v y at hy
    simp [B, boxProd_adj] at hx hy
    apply Prod.ext
    · exact hx.2.symm.trans hy.2
    · exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (hd v.2) hx.1 hy.1
  let D : Fin 2 → SimpleGraph (Fin 2 × V) := fun i ↦ if i = 0 then A else B
  refine ⟨D, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨matching_isLinearForest A ha, ?_⟩
      intro u v h
      simp [D, A, boxProd_adj] at h ⊢
      exact Or.inl h
    · refine ⟨matching_isLinearForest B hb, ?_⟩
      intro u v h
      simp [D, B, boxProd_adj] at h ⊢
      exact Or.inr h
  · intro u v
    simp only [boxProd_adj]
    constructor
    · rintro (h | h)
      · refine ⟨0, ?_, ?_⟩
        · simpa [D,A,boxProd_adj] using h
        · intro i hi
          fin_cases i
          · rfl
          · simp [D,B,boxProd_adj,h.2] at hi
      · refine ⟨1, ?_, ?_⟩
        · simpa [D,B,boxProd_adj] using h
        · intro i hi
          fin_cases i
          · simp [D,A,boxProd_adj,h.2] at hi
          · rfl
    · rintro ⟨i,hi,_⟩
      fin_cases i
      · exact Or.inl (by simpa [D,A,boxProd_adj] using hi)
      · exact Or.inr (by simpa [D,B,boxProd_adj] using hi)

theorem prism_not_acyclic_of_adj {V : Type} (T : SimpleGraph V)
    {u v : V} (huv : T.Adj u v) :
    ¬ ((⊤ : SimpleGraph (Fin 2)).boxProd T).IsAcyclic := by
  let G := (⊤ : SimpleGraph (Fin 2)).boxProd T
  have a : G.Adj (0,u) (1,u) := by simp [G]
  have b : G.Adj (1,u) (1,v) := by simpa [G] using huv
  have c : G.Adj (1,v) (0,v) := by simp [G]
  have d : G.Adj (0,v) (0,u) := by simpa [G] using huv.symm
  let w : G.Walk (0,u) (0,u) := .cons a (.cons b (.cons c (.cons d .nil)))
  intro h
  apply h w
  rw [Walk.isCycle_def]
  simp only [w, Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil, Walk.support_cons,
    Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, and_true, or_false, ne_eq]
  have hn := huv.ne
  grind

#print axioms matching_isLinearForest
#print axioms linearForest_upper_one
#print axioms isAcyclic_of_le_one_la
#print axioms prism_decomp_two
#print axioms prism_not_acyclic_of_adj

theorem prism_degree_zero_acyclic {V : Type} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (h : T.maxDegree = 0) :
    IsLinearForest ((⊤ : SimpleGraph (Fin 2)).boxProd T) := by
  rw [SimpleGraph.maxDegree_eq_zero_iff] at h
  rw [h]
  apply matching_isLinearForest
  intro v
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  intro x y hx hy
  change ((⊤ : SimpleGraph (Fin 2)).boxProd (⊥ : SimpleGraph V)).Adj v x at hx
  change ((⊤ : SimpleGraph (Fin 2)).boxProd (⊥ : SimpleGraph V)).Adj v y at hy
  simp [boxProd_adj] at hx hy
  apply Prod.ext
  · omega
  · exact hx.2.symm.trans hy.2

theorem prism_degree_one_has_edge {V : Type} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (h : T.maxDegree = 1) : ∃ u v, T.Adj u v := by
  classical
  by_contra hn
  have he : T = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact hn ⟨u,v,huv⟩
  have hz := (SimpleGraph.maxDegree_eq_zero_iff (G := T)).2 he
  omega

#print axioms prism_degree_zero_acyclic
#print axioms prism_degree_one_has_edge

theorem prism_linearArboricity_degree_zero_or_one {V : Type} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) [DecidableRel T.Adj] [DecidableEq V]
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).boxProd T).Adj] (hd : T.maxDegree ≤ 1) :
    linearArboricity ((⊤ : SimpleGraph (Fin 2)).boxProd T) =
      if T.maxDegree = 1 then 2 else (T.maxDegree + 2) / 2 := by
  let G := (⊤ : SimpleGraph (Fin 2)).boxProd T
  let _ : DecidableRel G.Adj := inferInstanceAs
    (DecidableRel ((⊤ : SimpleGraph (Fin 2)).boxProd T).Adj)
  have hn : {k | HasLinearForestDecomposition G k}.Nonempty := fc_decomposition_exists G
  have hm : HasLinearForestDecomposition G (linearArboricity G) := Nat.sInf_mem hn
  change linearArboricity G = _
  by_cases h : T.maxDegree = 1
  · rw [ite_eq_left h]
    apply le_antisymm
    · apply Nat.sInf_le
      apply prism_decomp_two
      intro v
      rw [T.ncard_neighborSet]
      exact (T.degree_le_maxDegree v).trans (le_of_eq h)
    · by_contra hn
      have hl : linearArboricity G ≤ 1 := by omega
      obtain ⟨u,v,huv⟩ := prism_degree_one_has_edge T h
      exact prism_not_acyclic_of_adj T huv (isAcyclic_of_le_one_la G hm hl)
  · have hz : T.maxDegree = 0 := by omega
    rw [ite_eq_right h,hz]
    change linearArboricity G = 1
    apply le_antisymm
    · exact linearForest_upper_one G (prism_degree_zero_acyclic T hz)
    · have hh := fc_linearArboricity_lower G
      have hg := prism_maxDegree T
      change G.maxDegree = T.maxDegree + 1 at hg
      rw [hg,hz] at hh
      omega
#print axioms prism_linearArboricity_degree_zero_or_one
theorem fc_linearArboricity_zero_iff_bot {V : Type} [Fintype V] (G : SimpleGraph V) :
    linearArboricity G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    have hnon : {k | HasLinearForestDecomposition G k}.Nonempty := fc_decomposition_exists G
    have hm : HasLinearForestDecomposition G (linearArboricity G) := Nat.sInf_mem hnon
    obtain ⟨D,hd,hc⟩ := hm
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    obtain ⟨i,_,_⟩ := (hc u v).mp huv
    have hi := i.isLt
    omega
  · rintro rfl
    exact linear_arboricity_conjecture.variants.bot

theorem fc_linearArboricity_le_one_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : linearArboricity G ≤ 1 ↔ IsLinearForest G := by
  constructor
  · intro h
    have hnon : {k | HasLinearForestDecomposition G k}.Nonempty := fc_decomposition_exists G
    have hm : HasLinearForestDecomposition G (linearArboricity G) := Nat.sInf_mem hnon
    refine ⟨isAcyclic_of_le_one_la G hm h, ?_⟩
    intro v
    rw [G.ncard_neighborSet]
    have hb := fc_maxDegree_le_of_decomposition G _ hm
    have hv := G.degree_le_maxDegree v
    omega
  · exact linearForest_upper_one G

theorem fc_linearArboricity_eq_one_iff {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : linearArboricity G = 1 ↔ IsLinearForest G ∧ G ≠ ⊥ := by
  constructor
  · intro h
    refine ⟨(fc_linearArboricity_le_one_iff G).mp (le_of_eq h), ?_⟩
    intro he
    have hz := (fc_linearArboricity_zero_iff_bot G).mpr he
    omega
  · rintro ⟨h,hne⟩
    have hb := (fc_linearArboricity_le_one_iff G).mpr h
    have hn : linearArboricity G ≠ 0 := fun hz ↦ hne ((fc_linearArboricity_zero_iff_bot G).mp hz)
    omega
#print axioms fc_linearArboricity_zero_iff_bot
#print axioms fc_linearArboricity_le_one_iff
#print axioms fc_linearArboricity_eq_one_iff
