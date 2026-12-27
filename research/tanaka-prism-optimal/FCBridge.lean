import FormalConjectures.Wikipedia.LinearArboricityConjecture
import FCPrismLow
import TanakaLinearArboricity.PrismAll

/-! # Exact forest-prism linear arboricity in the DeepMind API

A checked equivalence between the original finite-graph model and Mathlib
transfers the constructive all-degree result to the upstream definitions.
This is a formalization of a known graph-theoretic theorem.
-/

namespace PrismBridge
open SimpleGraph LinearArboricityConjecture
open scoped SimpleGraph
abbrev TGraph := TanakaLinearArboricity.SimpleGraph

theorem cycle_list_to_walk {V : Type} (G : SimpleGraph V) (L : List V)
    (hlen : 3 ≤ L.length) (hnd : L.Nodup)
    (hadj : ∀ i : Fin L.length, G.Adj (L[i.val]) (L[(i.val+1)%L.length]'(Nat.mod_lt _ (by omega)))) :
    ¬ G.IsAcyclic := by
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  let v := L.head hne
  let M := L ++ [v]
  have hm : M ≠ [] := by simp [M]
  have hc : M.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i < L.length := by simp [M] at hi; omega
    have h := hadj ⟨i,hi'⟩
    rw [show M[i] = L[i] by simp [M,List.getElem_append_left,hi']]
    by_cases hlt : i+1 < L.length
    · rw [show M[i+1] = L[i+1] by simp [M,List.getElem_append_left,hlt]]
      simpa [Nat.mod_eq_of_lt hlt] using h
    · have he : i+1 = L.length := by omega
      have hmod : (i+1)%L.length = 0 := by rw [he,Nat.mod_self]
      have hlast : M[i+1] = v := by
        simp [M,List.getElem_append_right,he]
      rw [hlast]
      simpa [hmod,v,List.head_eq_getElem] using h
  let p := Walk.ofSupport (G:=G) M hm hc
  have hfirst : M.head hm = v := by simp [M,v,hne]
  have hlast : M.getLast hm = v := by simp [M]
  let q := p.copy hfirst hlast
  have hs : q.support = M := by simp [q,p]
  have hq : 3 ≤ q.length := by
    have h := q.length_support
    rw [hs] at h
    simp [M] at h
    omega
  have hcyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    refine ⟨?_,hq⟩
    rw [Walk.isPath_def, Walk.support_dropLast (by intro h; have := Walk.length_eq_zero_iff.mpr h; omega),hs]
    simpa [M] using hnd
  intro h
  exact h q hcyc

theorem acyclic_transfer {V W : Type} (A : TGraph V) (B : SimpleGraph W)
    (e : V ≃ W) (he : ∀ x y, A.adj x y ↔ B.Adj (e x) (e y)) :
    TanakaLinearArboricity.Acyclic A ↔ B.IsAcyclic := by
  constructor
  · intro ha w p hp
    let L := p.support.dropLast.map e.symm
    have hl : L.length = p.length := by simp [L,p.length_support]
    apply ha L
    refine ⟨by rw [hl]; exact hp.three_le_length, ?_, ?_⟩
    · exact TanakaLinearArboricity.nodup_map_of_inj hp.nodup_dropLast_support (fun x _ y _ h => e.symm.injective h)
    · intro i
      apply (he _ _).mpr
      simp only [L,List.getElem_map,List.getElem_dropLast,Equiv.apply_symm_apply]
      have hi : i.val < p.length := by rw [←hl]; exact i.isLt
      have hh := p.adj_getVert_succ hi
      rw [p.getVert_eq_support_getElem (by omega),p.getVert_eq_support_getElem (by omega)] at hh
      by_cases hlt : i.val+1 < p.length
      · simpa [hl,Nat.mod_eq_of_lt hlt] using hh
      · have hlast : i.val+1 = p.length := by omega
        have hmod : (i.val+1)%L.length = 0 := by
          have he : i.val+1 = L.length := hlast.trans hl.symm
          rw [he,Nat.mod_self]
        simp only [L,List.length_map] at hmod
        simp only [List.length_map,hmod,Walk.support_getElem_zero]
        have h1 : p.support[i.val+1]'(by rw [p.length_support]; omega) = w := by
          simp [hlast]
        rw [h1] at hh
        exact hh
  · intro hb L hL
    obtain ⟨hl,hn,hadj⟩ := hL
    let M := L.map e
    have hm : M.length = L.length := by simp [M]
    apply cycle_list_to_walk B M (by rw [hm]; exact hl)
      (TanakaLinearArboricity.nodup_map_of_inj hn (fun x _ y _ h => e.injective h)) ?_ hb
    intro i
    have j : i.val < L.length := by rw [← hm]; exact i.isLt
    have h := (he _ _).mp (hadj ⟨i.val,j⟩)
    simpa [M] using h

theorem degree_transfer {N : ℕ} {W : Type} [Fintype W]
    (A : TGraph (Fin N)) [DecidableRel A.adj] (B : SimpleGraph W)
    (e : Fin N ≃ W) (he : ∀ x y, A.adj x y ↔ B.Adj (e x) (e y))
    (v : Fin N) : TanakaLinearArboricity.deg A v = (B.neighborSet (e v)).ncard := by
  classical
  let L := (List.finRange N).filter (fun y => decide (A.adj v y))
  have hn : L.Nodup := TanakaLinearArboricity.nodup_filter _ (List.nodup_finRange N)
  have hset : (L.toFinset.map e.toEmbedding : Finset W) = (B.neighborSet (e v)).toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hw
      have h : A.adj v y := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
      exact Set.mem_toFinset.mpr ((he _ _).mp h)
    · intro hw
      refine Finset.mem_map.mpr ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
      apply (he _ _).mpr
      simpa using (Set.mem_toFinset.mp hw : w ∈ B.neighborSet (e v))
  rw [Set.ncard_eq_toFinset_card', ←hset,Finset.card_map,List.toFinset_card_of_nodup hn]
  rfl

theorem maxDegree_transfer {N : ℕ} (_hN : 0 < N) {W : Type} [Fintype W]
    (A : TGraph (Fin N)) [DecidableRel A.adj] (B : SimpleGraph W) [DecidableRel B.Adj]
    (e : Fin N ≃ W) (he : ∀ x y, A.adj x y ↔ B.Adj (e x) (e y)) :
    TanakaLinearArboricity.maxDeg A = B.maxDegree := by
  classical
  apply le_antisymm
  · apply (TanakaLinearArboricity.maxDeg_le_iff A _).mpr
    intro v
    rw [degree_transfer A B e he]
    rw [B.ncard_neighborSet]; exact B.degree_le_maxDegree (e v)
  · apply B.maxDegree_le_of_forall_degree_le
    intro v
    rw [← B.ncard_neighborSet, ← e.apply_symm_apply v, ←degree_transfer A B e he]
    exact TanakaLinearArboricity.deg_le_maxDeg A _

theorem decomp_transfer {N : ℕ} {W : Type} [Fintype W]
    (A : TGraph (Fin N)) [DecidableRel A.adj] (B : SimpleGraph W)
    (e : Fin N ≃ W) (he : ∀ x y, A.adj x y ↔ B.Adj (e x) (e y)) (k : ℕ)
    (hf : TanakaLinearArboricity.HasLinearForestDecomp A k) :
    HasLinearForestDecomposition B k := by
  classical
  obtain ⟨c,hc,h⟩ := hf
  let D : Fin k → SimpleGraph W := fun t =>
    { Adj := fun x y => B.Adj x y ∧ c (e.symm x) (e.symm y) = t
      symm := ⟨fun x y hxy => ⟨hxy.1.symm, by rw [hc]; exact hxy.2⟩⟩
      loopless := ⟨fun x hxx => B.loopless.irrefl x hxx.1⟩ }
  have hd (t : Fin k) (x y : Fin N) :
    (TanakaLinearArboricity.colorGraph A c hc t).adj x y ↔ (D t).Adj (e x) (e y) := by
      simp [TanakaLinearArboricity.colorGraph,D,he]
  refine ⟨D,?_,?_⟩
  · intro t
    refine ⟨⟨(acyclic_transfer _ _ e (hd t)).mp (h t).2, ?_⟩, fun _ _ hh => hh.1⟩
    intro w
    have hh := (h t).1 (e.symm w)
    rw [degree_transfer _ _ e (hd t),e.apply_symm_apply] at hh
    exact hh
  · intro x y
    constructor
    · intro hxy
      refine ⟨c (e.symm x) (e.symm y), ⟨hxy,rfl⟩,?_⟩
      intro j hj
      exact hj.2.symm
    · rintro ⟨t,ht,_⟩
      exact ht.1

end PrismBridge

namespace PrismBridge
open SimpleGraph LinearArboricityConjecture
open scoped SimpleGraph

theorem prism_decomp_all {V : Type} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    HasLinearForestDecomposition ((⊤ : SimpleGraph (Fin 2)).boxProd T)
      (if T.maxDegree = 1 then 2 else (T.maxDegree + 2)/2) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let A : TGraph (Fin n) :=
    { adj := fun x y => T.Adj (e x) (e y)
      symm := fun h => h.symm
      loopless := fun v h => T.loopless.irrefl (e v) h }
  let _ : DecidableRel A.adj := fun x y => inferInstanceAs (Decidable (T.Adj (e x) (e y)))
  have ha : ∀ x y, A.adj x y ↔ T.Adj (e x) (e y) := fun _ _ => Iff.rfl
  have hacyc := (acyclic_transfer A T e ha).mpr hT
  have hm := maxDegree_transfer hn A T e ha
  let F : TGraph (Fin (2*n)) := TanakaLinearArboricity.cartProd hn (TanakaLinearArboricity.pathGraph 2) A
  let E : Fin (2*n) ≃ Fin 2 × V :=
    { toFun := fun x => (TanakaLinearArboricity.fstOf hn x, e (TanakaLinearArboricity.sndOf hn x))
      invFun := fun x => TanakaLinearArboricity.enc x.1 (e.symm x.2)
      left_inv := by intro x; simp [TanakaLinearArboricity.enc_fst_snd]
      right_inv := by intro x; simp [TanakaLinearArboricity.fstOf_enc,TanakaLinearArboricity.sndOf_enc] }
  have hE (x y : Fin (2*n)) : F.adj x y ↔ ((⊤ : SimpleGraph (Fin 2)).boxProd T).Adj (E x) (E y) := by
    have hh (i j : Fin 2) : (TanakaLinearArboricity.pathGraph 2).adj i j ↔ i ≠ j := by
      unfold TanakaLinearArboricity.pathGraph
      constructor
      · intro h he; subst j; omega
      · intro h
        have hh : i.val ≠ j.val := fun hval => h (Fin.ext hval)
        omega
    simp only [F,TanakaLinearArboricity.cartProd, A, E, Equiv.coe_fn_mk, SimpleGraph.boxProd_adj, SimpleGraph.top_adj, hh, e.injective.eq_iff]
    tauto
  have h := (TanakaLinearArboricity.prism_exact_all hn A hacyc).1
  change TanakaLinearArboricity.HasLinearForestDecomp F _ at h
  rw [hm] at h
  exact decomp_transfer F _ E hE _ h

#print axioms cycle_list_to_walk
#print axioms acyclic_transfer
#print axioms degree_transfer
#print axioms maxDegree_transfer
#print axioms decomp_transfer
#print axioms prism_decomp_all
end PrismBridge

open SimpleGraph LinearArboricityConjecture
theorem fc_prism_exact_all {V : Type} [Fintype V] [Nonempty V]
    (T : SimpleGraph V) [DecidableRel T.Adj] [DecidableEq V]
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).boxProd T).Adj] (hT : T.IsAcyclic) :
    linearArboricity ((⊤ : SimpleGraph (Fin 2)).boxProd T) =
    if T.maxDegree = 1 then 2 else (T.maxDegree+2)/2 := by
  by_cases h : T.maxDegree ≤ 1
  · exact prism_linearArboricity_degree_zero_or_one T h
  have hn : T.maxDegree ≠ 1 := by omega
  rw [ite_eq_right hn]
  apply le_antisymm
  · apply Nat.sInf_le
    simpa [hn] using PrismBridge.prism_decomp_all T hT
  · have hb := fc_linearArboricity_lower ((⊤ : SimpleGraph (Fin 2)).boxProd T)
    rw [prism_maxDegree T] at hb
    simpa [Nat.add_assoc] using hb

#print axioms fc_prism_exact_all
