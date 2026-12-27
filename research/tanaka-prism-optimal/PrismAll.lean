/- Complete forest-prism supplement to the Ximing Wang manuscript. December 22, 2026. -/
import TanakaLinearArboricity.Prism

namespace TanakaLinearArboricity

theorem problem42a_upper_even {n V k : Nat} (_hn : 2 ≤ n) (hV : 0 < V)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    (hacyc : Acyclic T) (hpos : 0 < maxDeg T) (hΔ : maxDeg T ≤ 2 * k) :
    HasLinearForestDecomp (cartProd hV (pathGraph n) T) (k + 1) := by
  obtain ⟨_, χ, _, hsym, hprop⟩ :=
    forest_bipartition_and_edge_coloring T hacyc (by omega)
  let c : Fin (n * V) → Fin (n * V) → Fin (k + 1) := fun x y =>
    if fstOf hV x = fstOf hV y then
      ⟨(χ (sndOf hV x) (sndOf hV y)).val / 2, by
        have := (χ (sndOf hV x) (sndOf hV y)).isLt; omega⟩
    else ⟨k, by omega⟩
  have hc : ∀ x y, c x y = c y x := by
    intro x y
    dsimp [c]
    split <;> split
    · apply Fin.ext; dsimp; rw [hsym]
    · exact absurd ‹fstOf hV x = fstOf hV y›.symm ‹_›
    · exact absurd ‹fstOf hV y = fstOf hV x›.symm ‹_›
    · rfl
  refine ⟨c, hc, fun t => ⟨?_, ?_⟩⟩
  · -- Max degree <= 2 in color class `t`
    intro x
    by_cases ht : t.val < k
    · -- Horizontal color `t`: pairs of matchings `2t` and `2t + 1`
      refine deg_le_two_of_two_unique _ x
        (fun y => fstOf hV x = fstOf hV y ∧ T.adj (sndOf hV x) (sndOf hV y) ∧ (χ (sndOf hV x) (sndOf hV y)).val = 2 * t.val)
        (fun y => fstOf hV x = fstOf hV y ∧ T.adj (sndOf hV x) (sndOf hV y) ∧ (χ (sndOf hV x) (sndOf hV y)).val = 2 * t.val + 1)
        ?_ ?_ ?_
      · intro y ⟨hadj, hcol⟩
        rcases hadj with ⟨hfst, hT⟩ | ⟨hP, _⟩
        · dsimp [c] at hcol
          simp only [hfst, ↓reduceIte] at hcol
          have hv : (χ (sndOf hV x) (sndOf hV y)).val / 2 = t.val := congrArg Fin.val hcol
          by_cases hpar : (χ (sndOf hV x) (sndOf hV y)).val = 2 * t.val
          · exact Or.inl ⟨hfst, hT, hpar⟩
          · exact Or.inr ⟨hfst, hT, by omega⟩
        · have hne : fstOf hV x ≠ fstOf hV y := fun e => (pathGraph n).loopless _ (e ▸ hP)
          dsimp [c] at hcol; simp only [hne, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv; omega
      · intro y₁ y₂ h1 h2
        have hs := hprop _ _ _ h1.2.1 h2.2.1 (Fin.ext (h1.2.2.trans h2.2.2.symm))
        exact eq_of_fst_snd hV (h1.1.symm.trans h2.1) hs
      · intro y₁ y₂ h1 h2
        have hs := hprop _ _ _ h1.2.1 h2.2.1 (Fin.ext (h1.2.2.trans h2.2.2.symm))
        exact eq_of_fst_snd hV (h1.1.symm.trans h2.1) hs
    · -- Vertical color `t = k`: `P_n`-fibers
      refine deg_le_two_of_two_unique _ x
        (fun y => sndOf hV x = sndOf hV y ∧ (fstOf hV x).val + 1 = (fstOf hV y).val)
        (fun y => sndOf hV x = sndOf hV y ∧ (fstOf hV y).val + 1 = (fstOf hV x).val)
        ?_ ?_ ?_
      · intro y ⟨hadj, hcol⟩
        rcases hadj with ⟨hfst, _⟩ | ⟨hP, hsnd⟩
        · dsimp [c] at hcol; simp only [hfst, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv
          have hlt := (χ (sndOf hV x) (sndOf hV y)).isLt; omega
        · rcases hP with h1 | h2
          · exact Or.inl ⟨hsnd, h1⟩
          · exact Or.inr ⟨hsnd, h2⟩
      · intro y₁ y₂ h1 h2
        exact eq_of_fst_snd hV (Fin.ext (by omega)) (h1.1.symm.trans h2.1)
      · intro y₁ y₂ h1 h2
        exact eq_of_fst_snd hV (Fin.ext (by omega)) (h1.1.symm.trans h2.1)
  · -- Acyclicity of color class `t`
    by_cases ht : t.val < k
    · -- Horizontal: projects to `T` with invariant `fstOf`
      refine acyclic_of_hom_with_inv _ T hacyc (sndOf hV) (fstOf hV) ?_ ?_ (fun u v h1 h2 => eq_of_fst_snd hV h2 h1)
      · intro x y ⟨hadj, hcol⟩
        rcases hadj with ⟨_, hT⟩ | ⟨hP, _⟩
        · exact hT
        · have hne : fstOf hV x ≠ fstOf hV y := fun e => (pathGraph n).loopless _ (e ▸ hP)
          dsimp [c] at hcol; simp only [hne, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv; omega
      · intro x y ⟨hadj, hcol⟩
        rcases hadj with ⟨hfst, _⟩ | ⟨hP, _⟩
        · exact hfst
        · have hne : fstOf hV x ≠ fstOf hV y := fun e => (pathGraph n).loopless _ (e ▸ hP)
          dsimp [c] at hcol; simp only [hne, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv; omega
    · -- Vertical: projects to `pathGraph n` with invariant `sndOf`
      refine acyclic_of_hom_with_inv _ (pathGraph n) (pathGraph_acyclic n) (fstOf hV) (sndOf hV) ?_ ?_
        (fun u v h1 h2 => eq_of_fst_snd hV h1 h2)
      · intro x y ⟨hadj, hcol⟩
        rcases hadj with ⟨hfst, _⟩ | ⟨hP, _⟩
        · dsimp [c] at hcol; simp only [hfst, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv
          have hlt := (χ (sndOf hV x) (sndOf hV y)).isLt; omega
        · exact hP
      · intro x y ⟨hadj, hcol⟩
        rcases hadj with ⟨hfst, _⟩ | ⟨_, hsnd⟩
        · dsimp [c] at hcol; simp only [hfst, ↓reduceIte] at hcol
          have hv := congrArg Fin.val hcol; dsimp at hv
          have hlt := (χ (sndOf hV x) (sndOf hV y)).isLt; omega
        · exact hsnd


theorem prism_exact_even_pos {V k : Nat} (hV : 0 < V) (hk : 0 < k)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    (hacyc : Acyclic T) (hΔ : maxDeg T = 2 * k) :
    HasLinearForestDecomp (cartProd hV (pathGraph 2) T) (k+1) ∧
    (∀ m, HasLinearForestDecomp (cartProd hV (pathGraph 2) T) m → k+1 ≤ m) := by
  refine ⟨problem42a_upper_even (by omega) hV T hacyc (by omega) (by omega), ?_⟩
  intro m hm
  have hd := maxDeg_le_two_mul_of_decomp hm
  rw [maxDeg_cartProd_two hV T, hΔ] at hd
  omega

#print axioms problem42a_upper_even
#print axioms prism_exact_even_pos



private theorem adj_implies_pos_deg {V : Nat} (T : SimpleGraph (Fin V))
    [DecidableRel T.adj] {x y : Fin V} (h : T.adj x y) : 0 < deg T x := by
  unfold deg
  have hm : y ∈ (List.finRange V).filter (fun w => decide (T.adj x w)) :=
    List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩
  cases he : (List.finRange V).filter (fun w => decide (T.adj x w)) with
  | nil => simp [he] at hm
  | cons a as => simp

theorem prism_exact_zero {V : Nat} (hV : 0 < V)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    (hΔ : maxDeg T = 0) :
    HasLinearForestDecomp (cartProd hV (pathGraph 2) T) 1 ∧
    (∀ m, HasLinearForestDecomp (cartProd hV (pathGraph 2) T) m → 1 ≤ m) := by
  let G := cartProd hV (pathGraph 2) T
  have hmax : maxDeg G = 1 := by dsimp [G]; rw [maxDeg_cartProd_two hV T,hΔ]
  refine ⟨?_,fun m hm => ?_⟩
  · let c : Fin (2*V) → Fin (2*V) → Fin 1 := fun _ _ => 0
    have hc : ∀ u v, c u v = c v u := by intros; rfl
    refine ⟨c,hc,fun t => ⟨?_,?_⟩⟩
    · intro x
      have ht : t = 0 := Fin.ext (by have := t.isLt; omega)
      subst t
      have h : deg (colorGraph G c hc 0) x = deg G x := by
        simp [deg, colorGraph, c]
      rw [h]
      have := deg_le_maxDeg G x
      omega
    · refine acyclic_of_hom_with_inv _ (pathGraph 2) (pathGraph_acyclic 2)
        (fstOf hV) (sndOf hV) ?_ ?_ (fun u v h1 h2 => eq_of_fst_snd hV h1 h2)
      · intro x y h
        rcases h.1 with h | h
        · have := adj_implies_pos_deg T h.2
          have := deg_le_maxDeg T (sndOf hV x)
          omega
        · exact h.1
      · intro x y h
        rcases h.1 with h | h
        · have := adj_implies_pos_deg T h.2
          have := deg_le_maxDeg T (sndOf hV x)
          omega
        · exact h.2
  · have := maxDeg_le_two_mul_of_decomp hm
    change maxDeg G ≤ 2*m at this
    omega

private theorem enc_injective_pair {V : Nat} (hV : 0 < V)
    {i j : Fin 2} {u v : Fin V} (h : enc i u = enc j v) : i=j ∧ u=v := by
  exact ⟨by simpa only [fstOf_enc] using congrArg (fstOf hV) h,
    by simpa only [sndOf_enc] using congrArg (sndOf hV) h⟩

theorem prism_edge_no_one {V : Nat} (hV : 0 < V)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    {u v : Fin V} (h : T.adj u v) :
    ¬ HasLinearForestDecomp (cartProd hV (pathGraph 2) T) 1 := by
  intro ⟨c,hc,hf⟩
  have huv : u ≠ v := fun e => T.loopless u (e ▸ h)
  let L := [enc (0 : Fin 2) u, enc (0 : Fin 2) v, enc (1 : Fin 2) v, enc (1 : Fin 2) u]
  have hnd : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    repeat' apply And.intro
    all_goals first | trivial | (intro e; obtain ⟨hi,hv⟩ := enc_injective_pair hV e; first | exact huv hv | exact huv hv.symm | have hval := congrArg Fin.val hi; simp at hval)
  have hcycle : IsCycle (colorGraph (cartProd hV (pathGraph 2) T) c hc 0) L := by
    refine ⟨by simp [L],hnd,?_⟩
    intro i
    have hi : i.val < 4 := by exact i.isLt
    have hcol : ∀ x y, c x y = 0 := fun x y => Fin.ext (by have := (c x y).isLt; omega)
    have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases hcases with he|he|he|he <;>
      simp [L,he,colorGraph,cartProd,fstOf_enc,sndOf_enc,hcol,pathGraph,h,T.symm h]
  exact (hf 0).2 L hcycle

theorem prism_exact_one {V : Nat} (hV : 0 < V)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj]
    (hacyc : Acyclic T) (hΔ : maxDeg T = 1) :
    HasLinearForestDecomp (cartProd hV (pathGraph 2) T) 2 ∧
    (∀ m, HasLinearForestDecomp (cartProd hV (pathGraph 2) T) m → 2 ≤ m) := by
  refine ⟨problem42a_upper (by omega) hV T hacyc (k:=0) (by omega),?_⟩
  intro m hm
  have hd := maxDeg_le_two_mul_of_decomp hm
  rw [maxDeg_cartProd_two hV T,hΔ] at hd
  by_cases hn : 2 ≤ m
  · exact hn
  exfalso
  have he : m = 1 := by omega
  subst m
  obtain ⟨u,hu⟩ := exists_vertex_maxDeg hV T
  have hpos : 0 < deg T u := by omega
  unfold deg at hpos
  cases hF : (List.finRange V).filter (fun w => decide (T.adj u w)) with
  | nil => simp [hF] at hpos
  | cons v vs =>
    have hv : v ∈ (List.finRange V).filter (fun w => decide (T.adj u w)) := by simp [hF]
    exact prism_edge_no_one hV T (of_decide_eq_true (List.mem_filter.mp hv).2) hm

#print axioms prism_exact_zero
#print axioms prism_edge_no_one
#print axioms prism_exact_one


/-- Exact minimum number of linear forests for the prism of any nonempty finite
forest, including the isolated-vertex and degree-one exceptions. -/
theorem prism_exact_all {V : Nat} (hV : 0 < V)
    (T : SimpleGraph (Fin V)) [DecidableRel T.adj] (hacyc : Acyclic T) :
    let a := if maxDeg T = 1 then 2 else (maxDeg T + 2) / 2
    HasLinearForestDecomp (cartProd hV (pathGraph 2) T) a ∧
    (∀ m, HasLinearForestDecomp (cartProd hV (pathGraph 2) T) m → a ≤ m) := by
  dsimp
  by_cases h1 : maxDeg T = 1
  · simpa [h1] using prism_exact_one hV T hacyc h1
  by_cases h0 : maxDeg T = 0
  · simpa [h0] using prism_exact_zero hV T h0
  simp only [h1, ↓reduceIte]
  let k := maxDeg T / 2
  have hk : 0 < k := by dsimp [k]; omega
  by_cases he : maxDeg T = 2*k
  · have hnum : (maxDeg T + 2)/2 = k+1 := by omega
    rw [hnum]
    exact prism_exact_even_pos hV hk T hacyc he
  · have ho : maxDeg T = 2*k+1 := by dsimp [k] at *; omega
    have hnum : (maxDeg T + 2)/2 = k+1 := by omega
    rw [hnum]
    exact (problem42a_two_exact_odd hV (by omega : 1 ≤ k) T hacyc ho).2

#print axioms prism_exact_all

end TanakaLinearArboricity
