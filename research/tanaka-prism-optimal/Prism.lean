import TanakaLinearArboricity.Problem42

namespace TanakaLinearArboricity

private theorem cycle_two_neighbors {V : Type} {G : SimpleGraph V} {L : List V}
    (h : IsCycle G L) {x : V} (hx : x ∈ L) :
    ∃ y ∈ L, ∃ z ∈ L, y ≠ z ∧ G.adj x y ∧ G.adj x z := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  rcases h with ⟨hlen,hnd,hadj⟩
  let pIdx : Fin L.length := ⟨(i + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
  let nIdx : Fin L.length := ⟨(i + 1) % L.length, Nat.mod_lt _ (by omega)⟩
  have hp_succ : (pIdx.val + 1) % L.length = i := by
    dsimp [pIdx]
    by_cases hi0 : i = 0
    · rw [hi0, show (0 + L.length - 1) % L.length = L.length - 1 by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)]
      rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    · rw [show i + L.length - 1 = (i - 1) + L.length by omega, Nat.add_mod_right]
      rw [Nat.mod_eq_of_lt (by omega : i - 1 < L.length)]
      rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  have hp := hadj pIdx
  simp only [hp_succ] at hp
  have hn := hadj ⟨i,hi⟩
  refine ⟨L[pIdx.val], List.getElem_mem _, L[nIdx.val], List.getElem_mem _, ?_, ?_, ?_⟩
  · exact cycle_prev_ne_next hlen hnd ⟨i,hi⟩
  · rw [← hix]; exact G.symm hp
  · rw [← hix]; exact hn

private theorem degIn_le_one_unique {N : Nat} (T : SimpleGraph (Fin N))
    [DecidableRel T.adj] {S : List (Fin N)} {v a b : Fin N}
    (hle : degIn T S v ≤ 1) (ha : a ∈ S) (hb : b ∈ S)
    (hva : T.adj v a) (hvb : T.adj v b) : a = b := by
  let F := S.filter (fun w => decide (T.adj v w))
  have ha' : a ∈ F := List.mem_filter.mpr ⟨ha, decide_eq_true hva⟩
  have hb' : b ∈ F := List.mem_filter.mpr ⟨hb, decide_eq_true hvb⟩
  have hlen : F.length ≤ 1 := hle
  cases hF : F with
  | nil => simp [hF] at ha'
  | cons w ws =>
    rw [hF] at hlen
    have hwlen : ws.length + 1 ≤ 1 := hlen
    have hw : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hF,hw] at ha' hb'
    exact ha'.trans hb'.symm

/-- A lifted matching plus vertical edges is acyclic when base edges are not duplicated. -/
theorem prism_matching_acyclic {N V : Nat} (T : SimpleGraph (Fin V))
    [DecidableRel T.adj] (hT : Acyclic T) (H : SimpleGraph (Fin N))
    (p : Fin N → Fin V)
    (hproj : ∀ x y, H.adj x y → p x ≠ p y → T.adj (p x) (p y))
    (hvert : ∀ x y z, H.adj x y → H.adj x z → p x = p y → p x = p z → y = z)
    (hhor : ∀ x y z, H.adj x y → H.adj x z → p x ≠ p y → p x ≠ p z → y = z)
    (hlift : ∀ x y a b, H.adj x a → H.adj y b → p x = p y → p a = p b →
      p x ≠ p a → x = y) : Acyclic H := by
  intro L hL
  have split : ∀ x ∈ L, ∃ y ∈ L, ∃ a ∈ L,
      H.adj x y ∧ H.adj x a ∧ p x = p y ∧ p x ≠ p a := by
    intro x hx
    obtain ⟨y,hy,z,hz,hne,hxy,hxz⟩ := cycle_two_neighbors hL hx
    by_cases h1 : p x = p y <;> by_cases h2 : p x = p z
    · exact False.elim (hne (hvert _ _ _ hxy hxz h1 h2))
    · exact ⟨y,hy,z,hz,hxy,hxz,h1,h2⟩
    · exact ⟨z,hz,y,hy,hxz,hxy,h2,h1⟩
    · exact False.elim (hne (hhor _ _ _ hxy hxz h1 h2))
  let S := (List.finRange V).filter (fun v => decide (v ∈ L.map p))
  have hmem : ∀ v, v ∈ S ↔ v ∈ L.map p := by
    intro v; simp [S, List.mem_finRange]
  have hne : S ≠ [] := by
    have hlen := hL.1
    have hx : L[0] ∈ L := List.getElem_mem _
    have hs := (hmem (p L[0])).2 (List.mem_map.mpr ⟨L[0],hx,rfl⟩)
    intro he; simp [he] at hs
  obtain ⟨v,hv,hdeg⟩ := exists_leaf_in_acyclic T hT S
    (nodup_filter _ (List.nodup_finRange V)) hne
  obtain ⟨x,hx,hpx⟩ := List.mem_map.mp ((hmem v).1 hv)
  obtain ⟨y,hy,a,ha,hxy,hxa,hp,hpa⟩ := split x hx
  obtain ⟨z,hz,b,hb,hyz,hyb,hpy,hpb⟩ := split y hy
  have hxa' := hproj _ _ hxa hpa
  have hyb' := hproj _ _ hyb hpb
  have haS := (hmem (p a)).2 (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hbS := (hmem (p b)).2 (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hpab : p a = p b := degIn_le_one_unique T hdeg haS hbS
    (hpx ▸ hxa') ((hp.symm.trans hpx) ▸ hyb')
  exact H.loopless x ((hlift _ _ _ _ hxa hyb hp hpab hpa) ▸ hxy)


private def prismColor (i c : Nat) : Nat :=
  if c = 0 then 1 else if c = 1 then i else if c = 2 then 1 - i else (c + 1) / 2

private theorem prism_color_zero (i c : Nat) (hi : i < 2) :
    prismColor i c = 0 ↔ c = i + 1 := by
  by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> by_cases h2 : c = 2 <;>
    simp [prismColor,h0,h1,h2] <;> omega

private theorem prism_color_pos (i c t : Nat) (hi : i < 2) (ht : 0 < t)
    (h : prismColor i c = t) :
    c = (if t = 1 then 0 else 2*t-1) ∨
    c = (if t = 1 then 2-i else 2*t) := by
  by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> by_cases h2 : c = 2 <;> by_cases ht1 : t = 1 <;>
    simp [prismColor,h0,h1,h2,ht1] at h ⊢ <;> omega

/-- Sharp tree-prism bound, with every rung placed in the same forest. -/
theorem problem42a_two_single_rung_color {V k : Nat} (hV : 0 < V) (hk : 1 ≤ k)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    (hacyc : Acyclic T) (hΔ : maxDeg T = 2*k+1) :
    maxDeg (cartProd hV (pathGraph 2) T) = 2*k+2 ∧
    (∃ (c : Fin (2*V) → Fin (2*V) → Fin (k+1)) (hc : ∀ u v, c u v = c v u),
      (∀ v : Fin V, (c (enc (0 : Fin 2) v) (enc (1 : Fin 2) v)).val = 0) ∧
      ∀ t : Fin (k+1), IsLinearForest (colorGraph (cartProd hV (pathGraph 2) T) c hc t)) ∧
    (∀ m : Nat, HasLinearForestDecomp (cartProd hV (pathGraph 2) T) m → k+1 ≤ m) := by
  have hmax : maxDeg (cartProd hV (pathGraph 2) T) = 2*k+2 := by
    rw [maxDeg_cartProd_two hV T,hΔ]
  refine ⟨hmax, ?_, fun m hm => ?_⟩
  · obtain ⟨_,χ,_,hsym,hprop⟩ := forest_bipartition_and_edge_coloring T hacyc (by omega)
    let i : Fin (2*V) → Fin 2 := fstOf hV
    let p : Fin (2*V) → Fin V := sndOf hV
    let c : Fin (2*V) → Fin (2*V) → Fin (k+1) := fun x y =>
      if i x = i y then ⟨prismColor (i x).val (χ (p x) (p y)).val, by
        have h1 := (i x).isLt
        have h2 := (χ (p x) (p y)).isLt
        by_cases h0 : (χ (p x) (p y)).val = 0 <;>
          by_cases h1' : (χ (p x) (p y)).val = 1 <;>
          by_cases h2' : (χ (p x) (p y)).val = 2 <;>
          simp [prismColor,h0,h1',h2'] <;> omega⟩
      else ⟨0, by omega⟩
    have hc : ∀ x y, c x y = c y x := by
      intro x y
      by_cases he : i x = i y
      · simp [c,he,hsym (p y) (p x)]
      · simp [c,he,Ne.symm he]
    refine ⟨c,hc,by intro v; simp [c,i,fstOf_enc hV],fun t => ?_⟩
    let H := colorGraph (cartProd hV (pathGraph 2) T) c hc t
    have hclass : ∀ x y, H.adj x y →
        (i x = i y ∧ T.adj (p x) (p y) ∧ prismColor (i x).val (χ (p x) (p y)).val = t.val) ∨
        (i x ≠ i y ∧ p x = p y ∧ t.val = 0) := by
      intro x y ⟨hadj,hcol⟩
      rcases hadj with ⟨he,hT⟩ | ⟨hP,hp⟩
      · change i x = i y at he
        exact Or.inl ⟨he,hT,by simpa [c,he] using congrArg Fin.val hcol⟩
      · change (pathGraph 2).adj (i x) (i y) at hP
        have hn : i x ≠ i y := fun he => (pathGraph 2).loopless _ (he ▸ hP)
        exact Or.inr ⟨hn,hp,by simpa [c,hn] using (congrArg Fin.val hcol).symm⟩
    have hcoord : ∀ x y, i x = i y → p x = p y → x = y :=
      fun x y hi hp => eq_of_fst_snd hV hi hp
    have hor_unique : ∀ x y z, i x = i y → i x = i z →
        T.adj (p x) (p y) → T.adj (p x) (p z) →
        (χ (p x) (p y)).val = (χ (p x) (p z)).val → y = z :=
      fun x y z hy hz hay haz hχ => hcoord _ _ (hy.symm.trans hz)
        (hprop _ _ _ hay haz (Fin.ext hχ))
    have vert_unique : ∀ x y z, i x ≠ i y → i x ≠ i z → p x = p y → p x = p z → y = z := by
      intro x y z hy hz hpy hpz
      have hix := (i x).isLt; have hiy := (i y).isLt; have hiz := (i z).isLt
      have hy' : (i x).val ≠ (i y).val := fun he => hy (Fin.ext he)
      have hz' : (i x).val ≠ (i z).val := fun he => hz (Fin.ext he)
      exact hcoord _ _ (Fin.ext (by omega)) (hpy.symm.trans hpz)
    by_cases ht : t.val = 0
    · have hb : ∀ x y, H.adj x y →
          (i x = i y ∧ T.adj (p x) (p y) ∧ (χ (p x) (p y)).val = (i x).val+1) ∨
          (i x ≠ i y ∧ p x = p y) := by
        intro x y h
        rcases hclass _ _ h with ⟨he,ha,hh⟩ | ⟨hn,hp,_⟩
        · exact Or.inl ⟨he,ha,(prism_color_zero _ _ (i x).isLt).mp (hh.trans ht)⟩
        · exact Or.inr ⟨hn,hp⟩
      refine ⟨fun x => deg_le_two_of_two_unique H x
        (fun y => i x = i y ∧ T.adj (p x) (p y) ∧ (χ (p x) (p y)).val = (i x).val+1)
        (fun y => i x ≠ i y ∧ p x = p y)
        (hb x) ?_ ?_, ?_⟩
      · intro y z hy hz
        exact hor_unique _ _ _ hy.1 hz.1 hy.2.1 hz.2.1 (hy.2.2.trans hz.2.2.symm)
      · intro y z hy hz; exact vert_unique _ _ _ hy.1 hz.1 hy.2 hz.2
      · refine prism_matching_acyclic T hacyc H p ?_ ?_ ?_ ?_
        · intro x y ha hn
          rcases hb _ _ ha with h | h
          · exact h.2.1
          · exact False.elim (hn h.2)
        · intro x y z hy hz hpy hpz
          rcases hb _ _ hy with hy' | hy' <;> rcases hb _ _ hz with hz' | hz'
          · exact False.elim (T.loopless _ (hpy ▸ hy'.2.1))
          · exact False.elim (T.loopless _ (hpy ▸ hy'.2.1))
          · exact False.elim (T.loopless _ (hpz ▸ hz'.2.1))
          · exact vert_unique _ _ _ hy'.1 hz'.1 hpy hpz
        · intro x y z hy hz hpy hpz
          rcases hb _ _ hy with hy' | hy' <;> rcases hb _ _ hz with hz' | hz'
          · exact hor_unique _ _ _ hy'.1 hz'.1 hy'.2.1 hz'.2.1 (hy'.2.2.trans hz'.2.2.symm)
          · exact False.elim (hpz hz'.2)
          · exact False.elim (hpy hy'.2)
          · exact False.elim (hpy hy'.2)
        · intro x y a b ha hb' he hab hn
          rcases hb _ _ ha with ha' | ha'
          · rcases hb _ _ hb' with hb'' | hb''
            · have hh := ha'.2.2
              have hh' := hb''.2.2
              rw [← he,← hab,hh] at hh'
              exact hcoord _ _ (Fin.ext (by omega)) he
            · exact False.elim (hn (he.trans (hb''.2.trans hab.symm)))
          · exact False.elim (hn ha'.2)
    · have hp : ∀ x y, H.adj x y → i x = i y ∧ T.adj (p x) (p y) ∧
          ((χ (p x) (p y)).val = (if t.val = 1 then 0 else 2*t.val-1) ∨
           (χ (p x) (p y)).val = (if t.val = 1 then 2-(i x).val else 2*t.val)) := by
        intro x y h
        rcases hclass _ _ h with ⟨he,hT,hc⟩ | ⟨_,_,h0⟩
        · exact ⟨he,hT,prism_color_pos _ _ _ (i x).isLt (by omega) hc⟩
        · exact False.elim (ht h0)
      refine ⟨fun x => deg_le_two_of_two_unique H x
        (fun y => i x = i y ∧ T.adj (p x) (p y) ∧ (χ (p x) (p y)).val = (if t.val = 1 then 0 else 2*t.val-1))
        (fun y => i x = i y ∧ T.adj (p x) (p y) ∧ (χ (p x) (p y)).val = (if t.val = 1 then 2-(i x).val else 2*t.val))
        ?_ ?_ ?_, ?_⟩
      · intro y hy
        obtain ⟨he,ha,hc⟩ := hp _ _ hy
        exact hc.imp (fun h => ⟨he,ha,h⟩) (fun h => ⟨he,ha,h⟩)
      · intro y z hy hz
        exact hor_unique _ _ _ hy.1 hz.1 hy.2.1 hz.2.1 (hy.2.2.trans hz.2.2.symm)
      · intro y z hy hz
        exact hor_unique _ _ _ hy.1 hz.1 hy.2.1 hz.2.1 (hy.2.2.trans hz.2.2.symm)
      · exact acyclic_of_hom_with_inv H T hacyc p i
          (fun x y h => (hp _ _ h).2.1) (fun x y h => (hp _ _ h).1)
          (fun x y h1 h2 => hcoord _ _ h2 h1)
  · have hm' := maxDeg_le_two_mul_of_decomp hm
    rw [hmax] at hm'; omega

theorem problem42a_two_exact_odd {V k : Nat} (hV : 0 < V) (hk : 1 ≤ k)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    (hacyc : Acyclic T) (hΔ : maxDeg T = 2*k+1) :
    maxDeg (cartProd hV (pathGraph 2) T) = 2*k+2 ∧
    HasLinearForestDecomp (cartProd hV (pathGraph 2) T) (k+1) ∧
    (∀ m : Nat, HasLinearForestDecomp (cartProd hV (pathGraph 2) T) m → k+1 ≤ m) := by
  obtain ⟨hmax, ⟨c,hc,_,hforest⟩, hlo⟩ := problem42a_two_single_rung_color hV hk T hacyc hΔ
  exact ⟨hmax,⟨c,hc,hforest⟩,hlo⟩

#print axioms prism_matching_acyclic
#print axioms problem42a_two_single_rung_color
#print axioms problem42a_two_exact_odd

end TanakaLinearArboricity
