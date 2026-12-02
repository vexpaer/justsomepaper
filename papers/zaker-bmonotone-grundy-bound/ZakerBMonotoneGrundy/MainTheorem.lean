import ZakerBMonotoneGrundy.Basic
import ZakerBMonotoneGrundy.Ramsey

namespace ZakerBMonotoneGrundy

/-! ### Explicit Bound Function -/

/-- Recursive threshold `N_p(h, l)` for the Heavy/Light Dichotomy Lemma. -/
def dichotBound (p : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | 1, _ => 1
  | _, 0 => p
  | h + 2, l + 1 =>
    let D := dichotBound p (h + 1) (l + 1)
    let Q := dichotBound p (h + 2) l
    1 + D * ramseyBound D Q

/-- Explicit computable upper bound `F(p)` on `Γ(G)` for every graph `G` with
    hereditary `b`-chromatic number at most `p` (in particular, every `b`-monotone
    graph with `b(G) = p`). -/
def zakerBound (p : Nat) : Nat :=
  let h2 := p + 1
  let M2 := dichotBound p h2 p
  let h1 := 1 + ramseyBound (p + 1) M2
  let M1 := dichotBound p h1 p
  ramseyBound (p + 1) M1

/-! ### List Utility Lemmas -/

theorem pairwise_sublist {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (hsub : List.Sublist l1 l2) (hp : l2.Pairwise R) : l1.Pairwise R := by
  induction hsub with
  | slnil => exact List.Pairwise.nil
  | cons a _ ih => exact ih (List.pairwise_cons.mp hp).2
  | cons_cons a hsub' ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    exact List.Pairwise.cons (fun b hb => hhead b (hsub'.subset hb)) (ih htail)

theorem pairwise_imp_mem_ne {α : Type} {R : α → α → Prop}
    (hirr : ∀ x, ¬R x x) :
    ∀ {l : List α}, l.Pairwise R → l.Nodup := by
  intro l hp
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    rw [List.nodup_cons]
    exact ⟨fun hmem => hirr x (hhead x hmem), ih htail⟩

theorem mem_of_getElem_fin {α : Type} (l : List α) (n : Nat) (hlen : l.length = n)
    (i : Fin n) : l[i.val]'(by omega) ∈ l :=
  List.getElem_mem (by omega)

theorem exists_fin_getElem_of_mem {α : Type} :
    ∀ (l : List α) (x : α), x ∈ l → ∃ i : Fin l.length, l[i.val] = x := by
  intro l x hmem
  induction l with
  | nil => simp at hmem
  | cons a as ih =>
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      exact ⟨⟨0, by simp⟩, rfl⟩
    | inr htail =>
      obtain ⟨⟨i, hi⟩, hget⟩ := ih htail
      exact ⟨⟨i + 1, by simp; omega⟩, by simpa using hget⟩

theorem pairwise_getElem_lt {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j → R l[i] l[j] := by
  intro l hp
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a as ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < as.length := by simp at hj; omega
        simpa using hhead as[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simpa using ih htail i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j := by
  intro l hnd
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    intro i j hi hj heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd.2 i' j' (by simp at hi; omega) (by simp at hj; omega) heq
        omega

/-! ### Forbidden Pattern 1: Clique `K_{p+1}` -/

theorem clique_gives_bColoring {V : Type} (G : SimpleGraph V) (p : Nat)
    (L : List V) (hlen : L.length = p + 1) (hclique : L.Pairwise G.adj) :
    ∃ (S : V → Prop) (col : {v : V // S v} → Fin (p + 1)),
      IsBColoring (inducedSubgraph G S) (p + 1) col := by
  have hnd : L.Nodup := pairwise_imp_mem_ne G.loopless hclique
  let S : V → Prop := fun v => v ∈ L
  have hex : ∀ x : {v : V // S v}, ∃ i : Fin (p + 1), L[i.val]'(by omega) = x.val := by
    intro ⟨v, hv⟩
    obtain ⟨⟨i, hi⟩, hget⟩ := exists_fin_getElem_of_mem L v hv
    exact ⟨⟨i, by omega⟩, hget⟩
  let f : {v : V // S v} → Fin (p + 1) := fun x => Classical.choose (hex x)
  have hf_spec : ∀ x : {v : V // S v}, L[(f x).val]'(by omega) = x.val :=
    fun x => Classical.choose_spec (hex x)
  refine ⟨S, f, ?_, ?_⟩
  · -- Proper coloring
    intro u v hadj heq
    change G.adj u.val v.val at hadj
    have huv : u.val = v.val := by
      have hu := hf_spec u
      have hv := hf_spec v
      have hval : (f u).val = (f v).val := congrArg Fin.val heq
      have hget : L[(f u).val]'(by omega) = L[(f v).val]'(by omega) := by simp only [hval]
      exact hu.symm.trans (hget.trans hv)
    exact G.loopless u.val (huv ▸ hadj)
  · -- Color-dominating
    intro c
    let vc : {v : V // S v} := ⟨L[c.val]'(by omega), List.getElem_mem (by omega)⟩
    have hfc : f vc = c := by
      apply Fin.ext
      have h1 := hf_spec vc
      exact nodup_getElem_inj hnd (f vc).val c.val (by omega) (by omega) h1
    refine ⟨vc, hfc, ?_⟩
    intro c' hne
    let vc' : {v : V // S v} := ⟨L[c'.val]'(by omega), List.getElem_mem (by omega)⟩
    have hfc' : f vc' = c' := by
      apply Fin.ext
      have h1 := hf_spec vc'
      exact nodup_getElem_inj hnd (f vc').val c'.val (by omega) (by omega) h1
    refine ⟨vc', ?_, hfc'⟩
    change G.adj L[c.val] L[c'.val]
    have hval_ne : c.val ≠ c'.val := fun h => hne (Fin.ext h).symm
    by_cases hlt : c.val < c'.val
    · exact pairwise_getElem_lt hclique c.val c'.val (by omega) (by omega) hlt
    · exact G.symm _ _ (pairwise_getElem_lt hclique c'.val c.val (by omega) (by omega) (by omega))

theorem no_clique_of_hereditaryBBound {V : Type} {G : SimpleGraph V} {p : Nat}
    (hb : HasHereditaryBBound G p) (L : List V) (hlen : L.length = p + 1)
    (hclique : L.Pairwise G.adj) : False := by
  obtain ⟨S, col, hcol⟩ := clique_gives_bColoring G p L hlen hclique
  have hle := hb S (p + 1) col hcol
  omega

/-! ### Forbidden Pattern 2: Colored Double Half-Graph -/

theorem doubleHalfGraph_gives_bColoring {V : Type} (G : SimpleGraph V) (k p : Nat)
    (gcol : V → Fin k) (hproper : IsProperColoring G k gcol)
    (cs : Fin (p + 1) → Fin k)
    (hcs_inj : ∀ i j : Fin (p + 1), cs i = cs j → i = j)
    (a b b' : Fin (p + 1) → V)
    (hcol_a : ∀ i, gcol (a i) = cs i)
    (hcol_b : ∀ i, gcol (b i) = cs i)
    (hcol_b' : ∀ i, gcol (b' i) = cs i)
    (hab : ∀ i j : Fin (p + 1), i.val < j.val → G.adj (a i) (b j))
    (hab' : ∀ i j : Fin (p + 1), j.val < i.val → G.adj (a i) (b' j)) :
    ∃ (S : V → Prop) (col : {v : V // S v} → Fin (p + 1)),
      IsBColoring (inducedSubgraph G S) (p + 1) col := by
  let S : V → Prop := fun v => ∃ i : Fin (p + 1), v = a i ∨ v = b i ∨ v = b' i
  let f : {v : V // S v} → Fin (p + 1) := fun x => Classical.choose x.property
  have hf_gcol : ∀ x : {v : V // S v}, gcol x.val = cs (f x) := by
    intro x
    have hspec := Classical.choose_spec x.property
    rcases hspec with h | h | h
    · rw [h]; exact hcol_a (f x)
    · rw [h]; exact hcol_b (f x)
    · rw [h]; exact hcol_b' (f x)
  have hf_eq : ∀ (x : {v : V // S v}) (i : Fin (p + 1)), gcol x.val = cs i → f x = i := by
    intro x i h
    apply hcs_inj
    rw [← hf_gcol x, h]
  refine ⟨S, f, ?_, ?_⟩
  · -- Proper coloring
    intro u v hadj heq
    have hne : gcol u.val ≠ gcol v.val := hproper u.val v.val hadj
    rw [hf_gcol u, hf_gcol v, heq] at hne
    exact hne rfl
  · -- Color-dominating
    intro i
    let ai : {v : V // S v} := ⟨a i, ⟨i, Or.inl rfl⟩⟩
    have hfai : f ai = i := hf_eq ai i (hcol_a i)
    refine ⟨ai, hfai, ?_⟩
    intro j hne
    have hval_ne : j.val ≠ i.val := fun h => hne (Fin.ext h)
    by_cases hlt : i.val < j.val
    · let bj : {v : V // S v} := ⟨b j, ⟨j, Or.inr (Or.inl rfl)⟩⟩
      exact ⟨bj, hab i j hlt, hf_eq bj j (hcol_b j)⟩
    · let bpj : {v : V // S v} := ⟨b' j, ⟨j, Or.inr (Or.inr rfl)⟩⟩
      exact ⟨bpj, hab' i j (by omega), hf_eq bpj j (hcol_b' j)⟩

/-! ### Forbidden Pattern 3: Private-Neighbor Star -/

theorem privateStar_gives_bColoring {V : Type} (G : SimpleGraph V) (k p : Nat)
    (gcol : V → Fin k) (hproper : IsProperColoring G k gcol)
    (root : V)
    (x : Fin p → V)
    (rc : Fin p → Fin k)
    (z : Fin p → Fin p → V)
    (hroot_adj : ∀ i : Fin p, G.adj root (x i))
    (hx_lt_root : ∀ i : Fin p, (gcol (x i)).val < (gcol root).val)
    (hrc_lt_x : ∀ c i : Fin p, (rc c).val < (gcol (x i)).val)
    (hrc_inj : ∀ c1 c2 : Fin p, rc c1 = rc c2 → c1 = c2)
    (hx_inj : ∀ i1 i2 : Fin p, gcol (x i1) = gcol (x i2) → i1 = i2)
    (hz_col : ∀ i c : Fin p, gcol (z i c) = rc c)
    (hz_adj : ∀ i c : Fin p, G.adj (x i) (z i c))
    (hz_priv : ∀ i j c : Fin p, i ≠ j → ¬G.adj (x j) (z i c)) :
    ∃ (S : V → Prop) (col : {v : V // S v} → Fin (p + 1)),
      IsBColoring (inducedSubgraph G S) (p + 1) col := by
  let S : V → Prop := fun v =>
    v = root ∨ (∃ i : Fin p, v = x i) ∨ (∃ i c : Fin p, i ≠ c ∧ v = z i c)
  have hcol_of_S : ∀ v : V, S v →
      ∃ m : Fin (p + 1),
        (m.val = p ∧ v = root) ∨
        (∃ h : m.val < p, v = x ⟨m.val, h⟩) ∨
        (∃ h : m.val < p, ∃ i : Fin p, i ≠ ⟨m.val, h⟩ ∧ v = z i ⟨m.val, h⟩) := by
    intro v hv
    rcases hv with rfl | ⟨i, rfl⟩ | ⟨i, c, hic, rfl⟩
    · exact ⟨⟨p, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨i.val, by omega⟩, Or.inr (Or.inl ⟨i.isLt, rfl⟩)⟩
    · exact ⟨⟨c.val, by omega⟩, Or.inr (Or.inr ⟨c.isLt, i, hic, rfl⟩)⟩
  let f : {v : V // S v} → Fin (p + 1) := fun v => Classical.choose (hcol_of_S v.val v.property)
  have hf_spec : ∀ v : {v : V // S v},
      ((f v).val = p ∧ v.val = root) ∨
      (∃ h : (f v).val < p, v.val = x ⟨(f v).val, h⟩) ∨
      (∃ h : (f v).val < p, ∃ i : Fin p, i ≠ ⟨(f v).val, h⟩ ∧ v.val = z i ⟨(f v).val, h⟩) :=
    fun v => Classical.choose_spec (hcol_of_S v.val v.property)
  -- Helper lemmas determining `f` on `root`, `x i`, and `z i c`
  have hf_root : f ⟨root, Or.inl rfl⟩ = ⟨p, by omega⟩ := by
    rcases hf_spec ⟨root, Or.inl rfl⟩ with ⟨hp, _⟩ | ⟨h, hrx⟩ | ⟨h, i, _, hrz⟩
    · exact Fin.ext hp
    · exfalso; have h1 := congrArg (fun v => (gcol v).val) hrx; dsimp only at h1; have h2 := hx_lt_root ⟨_, h⟩; omega
    · exfalso
      have h1 := congrArg (fun v => (gcol v).val) hrz
      dsimp only at h1
      rw [hz_col] at h1
      have h2 := hrc_lt_x ⟨_, h⟩ i
      have h3 := hx_lt_root i
      omega
  have hf_x : ∀ i : Fin p, f ⟨x i, Or.inr (Or.inl ⟨i, rfl⟩)⟩ = ⟨i.val, by omega⟩ := by
    intro i
    rcases hf_spec ⟨x i, Or.inr (Or.inl ⟨i, rfl⟩)⟩ with ⟨_, hxr⟩ | ⟨h, hxx⟩ | ⟨h, j, _, hxz⟩
    · exfalso; have h1 := congrArg (fun v => (gcol v).val) hxr; dsimp only at h1; have h2 := hx_lt_root i; omega
    · have hEq : i = ⟨(f ⟨x i, _⟩).val, h⟩ := hx_inj i _ (congrArg gcol hxx)
      exact Fin.ext (congrArg Fin.val hEq).symm
    · exfalso
      have h1 := congrArg (fun v => (gcol v).val) hxz
      dsimp only at h1
      rw [hz_col] at h1
      have h2 := hrc_lt_x ⟨_, h⟩ i
      omega
  have hf_z : ∀ (i c : Fin p) (hic : i ≠ c),
      f ⟨z i c, Or.inr (Or.inr ⟨i, c, hic, rfl⟩)⟩ = ⟨c.val, by omega⟩ := by
    intro i c hic
    rcases hf_spec ⟨z i c, Or.inr (Or.inr ⟨i, c, hic, rfl⟩)⟩ with ⟨_, hzr⟩ | ⟨h, hzx⟩ | ⟨h, j, _, hzz⟩
    · exfalso
      have h1 := congrArg (fun v => (gcol v).val) hzr
      dsimp only at h1
      rw [hz_col] at h1
      have h2 := hrc_lt_x c i
      have h3 := hx_lt_root i
      omega
    · exfalso
      have h1 := congrArg (fun v => (gcol v).val) hzx
      dsimp only at h1
      rw [hz_col] at h1
      have h2 := hrc_lt_x c ⟨_, h⟩
      omega
    · have h1 := congrArg gcol hzz
      dsimp only at h1
      rw [hz_col, hz_col] at h1
      have hEq := hrc_inj c ⟨_, h⟩ h1
      exact Fin.ext (congrArg Fin.val hEq).symm
  refine ⟨S, f, ?_, ?_⟩
  · -- Proper coloring
    intro u v hadj heq
    change G.adj u.val v.val at hadj
    have hfval : (f u).val = (f v).val := congrArg Fin.val heq
    rcases hf_spec u with ⟨hp1, hu⟩ | ⟨h1, hu⟩ | ⟨h1, i1, hi1, hu⟩ <;>
    rcases hf_spec v with ⟨hp2, hv⟩ | ⟨h2, hv⟩ | ⟨h2, i2, hi2, hv⟩
    · -- both root
      rw [hu, hv] at hadj; exact G.loopless root hadj
    · omega
    · omega
    · omega
    · -- both x
      have hidx : (⟨(f u).val, h1⟩ : Fin p) = ⟨(f v).val, h2⟩ := Fin.ext hfval
      rw [hu, hv, hidx] at hadj; exact G.loopless _ hadj
    · -- u = x c, v = z i2 c
      have hidx : (⟨(f u).val, h1⟩ : Fin p) = ⟨(f v).val, h2⟩ := Fin.ext hfval
      rw [hu, hv, hidx] at hadj
      exact hz_priv i2 ⟨(f v).val, h2⟩ ⟨(f v).val, h2⟩ hi2 hadj
    · omega
    · -- u = z i1 c, v = x c
      have hidx : (⟨(f u).val, h1⟩ : Fin p) = ⟨(f v).val, h2⟩ := Fin.ext hfval
      rw [hu, hv, hidx] at hadj
      exact hz_priv i1 ⟨(f v).val, h2⟩ ⟨(f v).val, h2⟩ (hidx ▸ hi1) (G.symm _ _ hadj)
    · -- both z with same color c -> same Grundy color rc c!
      have hidx : (⟨(f u).val, h1⟩ : Fin p) = ⟨(f v).val, h2⟩ := Fin.ext hfval
      have hne := hproper u.val v.val hadj
      rw [hu, hv, hz_col, hz_col, hidx] at hne
      exact hne rfl
  · -- Color-dominating
    intro c
    by_cases hcp : c.val = p
    · -- Color p: root dominates all c' < p via x c'
      have hc_eq : c = ⟨p, by omega⟩ := Fin.ext hcp
      rw [hc_eq]
      refine ⟨⟨root, Or.inl rfl⟩, hf_root, ?_⟩
      intro c' hne
      have hc'lt : c'.val < p := by
        have := c'.isLt
        have : c'.val ≠ p := fun h => hne (Fin.ext h)
        omega
      let idx : Fin p := ⟨c'.val, hc'lt⟩
      refine ⟨⟨x idx, Or.inr (Or.inl ⟨idx, rfl⟩)⟩, hroot_adj idx, ?_⟩
      rw [hf_x idx]
    · -- Color i < p: x i dominates p via root and c' ≠ i via z i c'
      have hclt : c.val < p := by have := c.isLt; omega
      let i : Fin p := ⟨c.val, hclt⟩
      refine ⟨⟨x i, Or.inr (Or.inl ⟨i, rfl⟩)⟩, by rw [hf_x i], ?_⟩
      intro c' hne
      by_cases hc'p : c'.val = p
      · refine ⟨⟨root, Or.inl rfl⟩, G.symm _ _ (hroot_adj i), ?_⟩
        rw [hf_root]
        exact Fin.ext hc'p.symm
      · have hc'lt : c'.val < p := by have := c'.isLt; omega
        let j : Fin p := ⟨c'.val, hc'lt⟩
        have hij : i ≠ j := fun h => hne (Fin.ext (congrArg Fin.val h).symm)
        refine ⟨⟨z i j, Or.inr (Or.inr ⟨i, j, hij, rfl⟩)⟩, hz_adj i j, ?_⟩
        rw [hf_z i j hij]

/-! ### Greedy Extraction and Heavy/Light Dichotomy Lemma -/

/-- Greedy matching extraction for the Light branch:
    If every vertex in `xs` has a neighbor of color `c0`, and no single vertex of color `c0`
    is adjacent to `D` vertices in `xs`, then for any `m` with `D * m ≤ xs.length` we can
    extract `m` pairs `(u_t, w_t)` with `u_t ∈ xs` in list order, `col w_t = c0`, `u_t ~ w_t`,
    and `¬(u_{t'} ~ w_t)` for all `t' > t`. -/
theorem greedy_extract {V : Type} (G : SimpleGraph V) (k : Nat) (gcol : V → Fin k)
    (c0 : Fin k) (D : Nat) (hD : 1 ≤ D) :
    ∀ (m : Nat) (xs : List V),
      D * m ≤ xs.length →
      (∀ u ∈ xs, ∃ w : V, G.adj u w ∧ gcol w = c0) →
      (∀ a : V, gcol a = c0 → ∀ ys : List V, List.Sublist ys xs → (∀ u ∈ ys, G.adj a u) → ys.length < D) →
      ∃ P : List (V × V),
        P.length = m ∧
        List.Sublist (P.map Prod.fst) xs ∧
        (∀ p ∈ P, gcol p.2 = c0 ∧ G.adj p.1 p.2) ∧
        P.Pairwise (fun p1 p2 => ¬G.adj p2.1 p1.2) := by
  intro m
  induction m with
  | zero =>
    intro xs _ _ _
    exact ⟨[], rfl, List.nil_sublist xs, fun _ h => absurd h (List.not_mem_nil), List.Pairwise.nil⟩
  | succ m ih =>
    intro xs hlen hnbr hlight
    cases xs with
    | nil =>
      simp only [List.length_nil] at hlen
      have : 1 ≤ D * (m + 1) := by
        rw [Nat.mul_succ]
        omega
      omega
    | cons x rest =>
      obtain ⟨w, hxw, hwc0⟩ := hnbr x List.mem_cons_self
      obtain ⟨lAdj, lNonAdj, hSubA, hSubN, hA, hN, hSplit⟩ :=
        list_partition_sublists (fun u => G.adj w u) rest
      -- `x :: lAdj` is a sublist of `x :: rest` all adjacent to `w`, so `(x :: lAdj).length < D`
      have hAdjBound : (x :: lAdj).length < D := by
        apply hlight w hwc0 (x :: lAdj) (List.Sublist.cons_cons x hSubA)
        intro u hu
        cases List.mem_cons.mp hu with
        | inl heq => subst heq; exact G.symm _ _ hxw
        | inr hmem => exact hA u hmem
      simp only [List.length_cons] at hAdjBound hlen
      have hNonAdjLen : D * m ≤ lNonAdj.length := by
        rw [Nat.mul_succ] at hlen
        omega
      have hnbr' : ∀ u ∈ lNonAdj, ∃ w' : V, G.adj u w' ∧ gcol w' = c0 :=
        fun u hu => hnbr u (List.mem_cons_of_mem x (hSubN.subset hu))
      have hlight' : ∀ a : V, gcol a = c0 → ∀ ys : List V,
          List.Sublist ys lNonAdj → (∀ u ∈ ys, G.adj a u) → ys.length < D :=
        fun a ha ys hsub => hlight a ha ys (hsub.trans (List.Sublist.cons x hSubN))
      obtain ⟨P, hPlen, hPsub, hPspec, hPpair⟩ := ih lNonAdj hNonAdjLen hnbr' hlight'
      refine ⟨(x, w) :: P, by simp [hPlen], List.Sublist.cons_cons x (hPsub.trans hSubN), ?_, ?_⟩
      · intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact ⟨hwc0, hxw⟩
        | inr hmem => exact hPspec p hmem
      · refine List.Pairwise.cons ?_ hPpair
        intro p hp hadj
        have hmemN : p.1 ∈ lNonAdj := hPsub.subset (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact hN p.1 hmemN (G.symm _ _ hadj)

/-- Heavy outcome of the Dichotomy Lemma of length `h`. -/
def IsHeavySeq {V : Type} (G : SimpleGraph V) (k : Nat) (gcol : V → Fin k)
    (L : List V) (h : Nat) (H : List (V × V)) : Prop :=
  H.length = h ∧
  (∀ p ∈ H, p.1 ∈ L ∧ gcol p.2 = gcol p.1) ∧
  H.Pairwise (fun p1 p2 => (gcol p1.1).val < (gcol p2.1).val ∧ G.adj p1.2 p2.1)

/-- Light outcome of the Dichotomy Lemma: `l` lower color classes giving private neighbors
    for a sublist `U` of `L` of length `p`. -/
def IsLightWitness {V : Type} (G : SimpleGraph V) (k p : Nat) (gcol : V → Fin k)
    (L : List V) (l : Nat) (R : List (Fin k)) (U : List V) : Prop :=
  R.length = l ∧
  U.length = p ∧
  List.Sublist U L ∧
  R.Pairwise (fun c1 c2 => c1.val < c2.val) ∧
  (∀ c ∈ R, ∃ u ∈ L, gcol u = c) ∧
  (∀ c ∈ R, ∀ u ∈ U, c.val < (gcol u).val) ∧
  (∀ c ∈ R, ∀ u ∈ U, ∃ w : V, gcol w = c ∧ G.adj u w ∧ ∀ u' ∈ U, u' ≠ u → ¬G.adj u' w)

theorem dichotBound_pos (p : Nat) (hp : 1 ≤ p) : ∀ h l : Nat, 1 ≤ dichotBound p h l := by
  intro h
  induction h with
  | zero => intro _; simp [dichotBound]
  | succ h ih =>
    intro l
    cases h with
    | zero => simp [dichotBound]
    | succ h' =>
      cases l with
      | zero => simpa [dichotBound] using hp
      | succ l' => simp [dichotBound]

/-- Core Heavy/Light Dichotomy Lemma by backwards induction on `h + l`. -/
theorem dichotomy_lemma {V : Type} (G : SimpleGraph V) (k p : Nat) (hp : 1 ≤ p)
    (gcol : V → Fin k) (hg : IsGrundyColoring G k gcol) :
    ∀ (s h l : Nat), h + l = s → 1 ≤ h →
      ∀ (L : List V),
        L.Pairwise (fun u v => (gcol u).val < (gcol v).val) →
        dichotBound p h l ≤ L.length →
        (∃ H : List (V × V), IsHeavySeq G k gcol L h H) ∨
        (∃ R : List (Fin k), ∃ U : List V, IsLightWitness G k p gcol L l R U) := by
  intro s
  induction s with
  | zero =>
    intro h _ hsum hh; omega
  | succ s ih =>
    intro h l hsum hh L hLpair hLlen
    cases h with
    | zero => omega
    | succ h' =>
      cases h' with
      | zero =>
        -- Base case `h = 1`
        cases L with
        | nil => simp [dichotBound] at hLlen
        | cons u rest =>
          left
          refine ⟨[(u, u)], rfl, ?_, List.pairwise_singleton _ _⟩
          intro q hq
          rw [List.mem_singleton] at hq
          subst hq
          exact ⟨List.mem_cons_self, rfl⟩
      | succ h'' =>
        cases l with
        | zero =>
          -- Base case `l = 0`
          simp only [dichotBound] at hLlen
          right
          refine ⟨[], L.take p, rfl, ?_, List.take_sublist p L, List.Pairwise.nil,
                  fun _ h => absurd h (List.not_mem_nil),
                  fun _ h => absurd h (List.not_mem_nil),
                  fun _ h => absurd h (List.not_mem_nil)⟩
          rw [List.length_take]
          omega
        | succ l' =>
          -- Inductive step: `h = h'' + 2`, `l = l' + 1`
          let D := dichotBound p (h'' + 1) (l' + 1)
          let Q := dichotBound p (h'' + 2) l'
          have hDpos : 1 ≤ D := dichotBound_pos p hp (h'' + 1) (l' + 1)
          cases L with
          | nil =>
            simp only [dichotBound, List.length_nil] at hLlen
            omega
          | cons u0 xs =>
            have ⟨hu0_lt, hxs_pair⟩ := List.pairwise_cons.mp hLpair
            simp only [dichotBound, List.length_cons] at hLlen
            have hxs_len : D * ramseyBound D Q ≤ xs.length := by dsimp only [D, Q]; omega
            have hnbr : ∀ u ∈ xs, ∃ w : V, G.adj u w ∧ gcol w = gcol u0 :=
              fun u hu => hg.2.1 u (gcol u0) (hu0_lt u hu)
            by_cases hheavy : ∃ a : V, gcol a = gcol u0 ∧
                ∃ ys : List V, List.Sublist ys xs ∧ D ≤ ys.length ∧ ∀ u ∈ ys, G.adj a u
            · -- Heavy step: prepend `(u0, a)`
              obtain ⟨a, ha_col, ys, hSubY, hYlen, hYadj⟩ := hheavy
              have hYpair : ys.Pairwise (fun u v => (gcol u).val < (gcol v).val) :=
                pairwise_sublist hSubY hxs_pair
              have hrec := ih (h'' + 1) (l' + 1) (by omega) (by omega) ys hYpair hYlen
              cases hrec with
              | inl hH =>
                obtain ⟨H1, hH1len, hH1mem, hH1pair⟩ := hH
                left
                refine ⟨(u0, a) :: H1, by simp [hH1len], ?_, ?_⟩
                · intro q hq
                  cases List.mem_cons.mp hq with
                  | inl heq => subst heq; exact ⟨List.mem_cons_self, ha_col⟩
                  | inr hmem =>
                    have ⟨h1, h2⟩ := hH1mem q hmem
                    exact ⟨List.mem_cons_of_mem u0 (hSubY.subset h1), h2⟩
                · refine List.Pairwise.cons ?_ hH1pair
                  intro q hq
                  have hqY : q.1 ∈ ys := (hH1mem q hq).1
                  exact ⟨hu0_lt q.1 (hSubY.subset hqY), hYadj q.1 hqY⟩
              | inr hL =>
                obtain ⟨R, U, hRlen, hUlen, hUsub, hRpair, hRmem, hRlt, hRpriv⟩ := hL
                right
                refine ⟨R, U, hRlen, hUlen, List.Sublist.cons u0 (hUsub.trans hSubY), hRpair, ?_, hRlt, hRpriv⟩
                intro c hc
                obtain ⟨u, huY, huc⟩ := hRmem c hc
                exact ⟨u, List.mem_cons_of_mem u0 (hSubY.subset huY), huc⟩
            · -- Light step: greedy extraction + Ramsey
              have hlight : ∀ a : V, gcol a = gcol u0 → ∀ ys : List V,
                  List.Sublist ys xs → (∀ u ∈ ys, G.adj a u) → ys.length < D := by
                intro a ha ys hsub hadj
                apply Classical.byContradiction; intro hge
                exact hheavy ⟨a, ha, ys, hsub, by omega, hadj⟩
              obtain ⟨P, hPlen, hPsub, hPspec, hPpair⟩ :=
                greedy_extract G k gcol (gcol u0) D hDpos (ramseyBound D Q) xs hxs_len hnbr hlight
              have hram := ramsey_list (fun p1 p2 : V × V => G.adj p1.1 p2.2) D Q P (by omega)
              cases hram with
              | inl hRed =>
                -- Red clique of size D contradicts `hlight` on its last element's `w`
                exfalso
                obtain ⟨A, hSubA, hAlen, hApair⟩ := hRed
                have hAne : A ≠ [] := by intro h; rw [h] at hAlen; simp at hAlen; omega
                let lastIdx : Nat := D - 1
                have hlastLt : lastIdx < A.length := by omega
                let lastPair : V × V := A[lastIdx]'hlastLt
                have hlastMem : lastPair ∈ A := List.getElem_mem hlastLt
                have hlastSpec := hPspec lastPair (hSubA.subset hlastMem)
                let ys : List V := A.map Prod.fst
                have hysSub : List.Sublist ys xs := (List.Sublist.map Prod.fst hSubA).trans hPsub
                have hysAdj : ∀ u ∈ ys, G.adj lastPair.2 u := by
                  intro u hu
                  rw [List.mem_map] at hu
                  obtain ⟨q, hqA, rfl⟩ := hu
                  obtain ⟨⟨i, hi⟩, hget⟩ := exists_fin_getElem_of_mem A q hqA
                  by_cases hil : i = lastIdx
                  · have hqlast : q = lastPair := by rw [← hget]; simp [lastPair, hil]
                    rw [hqlast]
                    exact G.symm _ _ hlastSpec.2
                  · have hlt : i < lastIdx := by omega
                    have hadj := pairwise_getElem_lt hApair i lastIdx hi hlastLt hlt
                    rw [hget] at hadj
                    exact G.symm _ _ hadj
                have hltD := hlight lastPair.2 hlastSpec.1 ys hysSub hysAdj
                simp only [ys, List.length_map] at hltD
                omega
              | inr hBlue =>
                -- Blue clique of size Q gives private neighbors in `gcol u0` for all `J = B.map Prod.fst`
                obtain ⟨B, hSubB, hBlen, hBpair⟩ := hBlue
                have hBpairBack : B.Pairwise (fun p1 p2 => ¬G.adj p2.1 p1.2) :=
                  pairwise_sublist hSubB hPpair
                let J : List V := B.map Prod.fst
                have hJsub : List.Sublist J xs := (List.Sublist.map Prod.fst hSubB).trans hPsub
                have hJlen : Q ≤ J.length := by simp [J, hBlen]
                have hJpair : J.Pairwise (fun u v => (gcol u).val < (gcol v).val) :=
                  pairwise_sublist hJsub hxs_pair
                have hBpriv : ∀ u ∈ J, ∃ w : V, gcol w = gcol u0 ∧ G.adj u w ∧
                    ∀ u' ∈ J, u' ≠ u → ¬G.adj u' w := by
                  intro u huJ
                  obtain ⟨⟨i, hi⟩, hgetJ⟩ := exists_fin_getElem_of_mem J u huJ
                  have hiB : i < B.length := by simp [J] at hi; exact hi
                  let pi := B[i]'hiB
                  have hu_eq : pi.1 = u := by
                    have : J[i] = B[i].1 := by simp [J]
                    exact this.symm.trans hgetJ
                  have hspec := hPspec pi (hSubB.subset (List.getElem_mem hiB))
                  refine ⟨pi.2, hspec.1, hu_eq ▸ hspec.2, ?_⟩
                  intro u' hu'J hne
                  obtain ⟨⟨j, hj⟩, hgetJ'⟩ := exists_fin_getElem_of_mem J u' hu'J
                  have hjB : j < B.length := by simp [J] at hj; exact hj
                  have hu'_eq : B[j].1 = u' := by
                    have : J[j] = B[j].1 := by simp [J]
                    exact this.symm.trans hgetJ'
                  have hij : j ≠ i := by
                    intro heq
                    subst heq
                    exact hne (hu'_eq.symm.trans hu_eq)
                  by_cases hlt : j < i
                  · have hno := pairwise_getElem_lt hBpair j i hjB hiB hlt
                    rw [hu'_eq] at hno
                    exact hno
                  · have hno := pairwise_getElem_lt hBpairBack i j hiB hjB (by omega)
                    rw [hu'_eq] at hno
                    exact hno
                have hrec := ih (h'' + 2) l' (by omega) (by omega) J hJpair hJlen
                cases hrec with
                | inl hH =>
                  obtain ⟨H1, hH1len, hH1mem, hH1pair⟩ := hH
                  left
                  refine ⟨H1, hH1len, ?_, hH1pair⟩
                  intro q hq
                  have ⟨h1, h2⟩ := hH1mem q hq
                  exact ⟨List.mem_cons_of_mem u0 (hJsub.subset h1), h2⟩
                | inr hL =>
                  obtain ⟨R, U, hRlen, hUlen, hUsub, hRpair, hRmem, hRlt, hRpriv⟩ := hL
                  right
                  refine ⟨gcol u0 :: R, U, by simp [hRlen], hUlen,
                          List.Sublist.cons u0 (hUsub.trans hJsub), ?_, ?_, ?_, ?_⟩
                  · refine List.Pairwise.cons ?_ hRpair
                    intro c hc
                    obtain ⟨u, huJ, rfl⟩ := hRmem c hc
                    exact hu0_lt u (hJsub.subset huJ)
                  · intro c hc
                    cases List.mem_cons.mp hc with
                    | inl heq => subst heq; exact ⟨u0, List.mem_cons_self, rfl⟩
                    | inr hmem =>
                      obtain ⟨u, huJ, rfl⟩ := hRmem c hmem
                      exact ⟨u, List.mem_cons_of_mem u0 (hJsub.subset huJ), rfl⟩
                  · intro c hc u huU
                    cases List.mem_cons.mp hc with
                    | inl heq => subst heq; exact hu0_lt u (hJsub.subset (hUsub.subset huU))
                    | inr hmem => exact hRlt c hmem u huU
                  · intro c hc u huU
                    cases List.mem_cons.mp hc with
                    | inl heq =>
                      subst heq
                      obtain ⟨w, hwc, huw, hpriv⟩ := hBpriv u (hUsub.subset huU)
                      exact ⟨w, hwc, huw, fun u' hu'U hne => hpriv u' (hUsub.subset hu'U) hne⟩
                    | inr hmem => exact hRpriv c hmem u huU

/-! ### Converting Light Witness to a `b`-Coloring Contradiction -/

theorem lightWitness_contradiction {V : Type} {G : SimpleGraph V} {k p : Nat}
    (hb : HasHereditaryBBound G p)
    (gcol : V → Fin k) (hg : IsGrundyColoring G k gcol)
    (root : V) (L : List V)
    (hroot_adj : ∀ u ∈ L, G.adj root u)
    (hL_lt_root : ∀ u ∈ L, (gcol u).val < (gcol root).val)
    (hLpair : L.Pairwise (fun u v => (gcol u).val < (gcol v).val))
    (R : List (Fin k)) (U : List V)
    (hlight : IsLightWitness G k p gcol L p R U) : False := by
  obtain ⟨hRlen, hUlen, hUsub, hRpair, _, hRlt, hRpriv⟩ := hlight
  have hUpair : U.Pairwise (fun u v => (gcol u).val < (gcol v).val) :=
    pairwise_sublist hUsub hLpair
  let x : Fin p → V := fun i => U[i.val]'(by omega)
  let rc : Fin p → Fin k := fun c => R[c.val]'(by omega)
  have hrc_inj : ∀ c1 c2 : Fin p, rc c1 = rc c2 → c1 = c2 := by
    intro c1 c2 heq
    apply Fin.ext
    apply Classical.byContradiction; intro hne
    by_cases hlt : c1.val < c2.val
    · have h := pairwise_getElem_lt hRpair c1.val c2.val (by omega) (by omega) hlt
      have hv : (rc c1).val = (rc c2).val := congrArg Fin.val heq
      dsimp only [rc] at hv; omega
    · have h := pairwise_getElem_lt hRpair c2.val c1.val (by omega) (by omega) (by omega)
      have hv : (rc c1).val = (rc c2).val := congrArg Fin.val heq
      dsimp only [rc] at hv; omega
  have hx_inj : ∀ i1 i2 : Fin p, gcol (x i1) = gcol (x i2) → i1 = i2 := by
    intro i1 i2 heq
    apply Fin.ext
    apply Classical.byContradiction; intro hne
    by_cases hlt : i1.val < i2.val
    · have h := pairwise_getElem_lt hUpair i1.val i2.val (by omega) (by omega) hlt
      have hv : (gcol (x i1)).val = (gcol (x i2)).val := congrArg Fin.val heq
      dsimp only [x] at hv; omega
    · have h := pairwise_getElem_lt hUpair i2.val i1.val (by omega) (by omega) (by omega)
      have hv : (gcol (x i1)).val = (gcol (x i2)).val := congrArg Fin.val heq
      dsimp only [x] at hv; omega
  have hz_ex : ∀ i c : Fin p,
      ∃ w : V, gcol w = rc c ∧ G.adj (x i) w ∧ ∀ u' ∈ U, u' ≠ x i → ¬G.adj u' w :=
    fun i c => hRpriv (rc c) (List.getElem_mem (by omega)) (x i) (List.getElem_mem (by omega))
  let z : Fin p → Fin p → V := fun i c => Classical.choose (hz_ex i c)
  have hz_spec : ∀ i c : Fin p,
      gcol (z i c) = rc c ∧ G.adj (x i) (z i c) ∧ ∀ u' ∈ U, u' ≠ x i → ¬G.adj u' (z i c) :=
    fun i c => Classical.choose_spec (hz_ex i c)
  obtain ⟨S, col, hcol⟩ := privateStar_gives_bColoring G k p gcol hg.1 root x rc z
    (fun i => hroot_adj (x i) (hUsub.subset (List.getElem_mem (by omega))))
    (fun i => hL_lt_root (x i) (hUsub.subset (List.getElem_mem (by omega))))
    (fun c i => hRlt (rc c) (List.getElem_mem (by omega)) (x i) (List.getElem_mem (by omega)))
    hrc_inj hx_inj
    (fun i c => (hz_spec i c).1)
    (fun i c => (hz_spec i c).2.1)
    (fun i j c hij => (hz_spec i c).2.2 (x j) (List.getElem_mem (by omega))
      (fun heq => hij (hx_inj j i (congrArg gcol heq)).symm))
  have hle := hb S (p + 1) col hcol
  omega

/-! ### Main Theorems: Hereditary Bound and Zaker's Conjecture -/

/-- Main Hereditary Theorem: For every `p ≥ 1`, every graph `G` whose induced subgraphs all
    have `b`-chromatic number at most `p` satisfies `Γ(G) ≤ zakerBound p`. -/
theorem zaker_hereditary_bound {V : Type} (G : SimpleGraph V) (p : Nat) (hp : 1 ≤ p)
    (hb : HasHereditaryBBound G p) (k : Nat) (gcol : V → Fin k)
    (hg : IsGrundyColoring G k gcol) :
    k ≤ zakerBound p := by
  apply Classical.byContradiction; intro hgt
  -- Setup dimensions
  let h2 := p + 1
  let M2 := dichotBound p h2 p
  let h1 := 1 + ramseyBound (p + 1) M2
  let M1 := dichotBound p h1 p
  have hk_ge : ramseyBound (p + 1) M1 + 1 ≤ k := by
    dsimp only [zakerBound] at hgt
    dsimp only [M1, h1, M2, h2]
    omega
  -- Pick a vertex `v_top` of color `k - 1`
  let cTop : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨vTop, hvTop_col⟩ := hg.2.2 cTop
  -- For each `i < k - 1`, pick a neighbor `u_i` of `vTop` with `gcol u_i = i`
  have hnbr_top : ∀ c : Fin (k - 1), ∃ u : V, G.adj vTop u ∧ gcol u = ⟨c.val, by omega⟩ := by
    intro c
    apply hg.2.1 vTop ⟨c.val, by omega⟩
    rw [hvTop_col]
    exact c.isLt
  let uTop : Fin (k - 1) → V := fun c => Classical.choose (hnbr_top c)
  have huTop_spec : ∀ c : Fin (k - 1), G.adj vTop (uTop c) ∧ gcol (uTop c) = ⟨c.val, by omega⟩ :=
    fun c => Classical.choose_spec (hnbr_top c)
  let L0 : List V := (List.finRange (k - 1)).map uTop
  have hL0_len : ramseyBound (p + 1) M1 ≤ L0.length := by
    simp only [L0, List.length_map, List.length_finRange]; omega
  have hL0_pair : L0.Pairwise (fun u v => (gcol u).val < (gcol v).val) := by
    have hfr : (List.finRange (k - 1)).Pairwise (fun a b : Fin (k - 1) => a.val < b.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange]
      exact hij
    rw [List.pairwise_map]
    exact hfr.imp (fun {a b} hab => by rw [(huTop_spec a).2, (huTop_spec b).2]; exact hab)
  have hL0_adj : ∀ u ∈ L0, G.adj vTop u := by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨c, _, rfl⟩ := hu
    exact (huTop_spec c).1
  have hL0_lt : ∀ u ∈ L0, (gcol u).val < (gcol vTop).val := by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨c, _, rfl⟩ := hu
    rw [(huTop_spec c).2, hvTop_col]
    exact c.isLt
  -- Step 1a: Ramsey on `L0` gives an independent set `L1` of size `M1`
  have hram1 := ramsey_list G.adj (p + 1) M1 L0 hL0_len
  rcases hram1 with ⟨C, _, hClen, hCpair⟩ | ⟨L1, hL1sub, hL1len, _⟩
  · exact no_clique_of_hereditaryBBound hb C hClen hCpair
  · -- Step 1b: Dichotomy on `L1` (length `M1 = dichotBound p h1 p`)
    have hL1pair : L1.Pairwise (fun u v => (gcol u).val < (gcol v).val) :=
      pairwise_sublist hL1sub hL0_pair
    have hdich1 := dichotomy_lemma G k p hp gcol hg (h1 + p) h1 p rfl (by omega) L1 hL1pair (by omega)
    rcases hdich1 with ⟨H1, hH1len, hH1mem, hH1pair⟩ | ⟨R1, U1, hLight1⟩
    · -- Heavy sequence `H1` of length `h1 = 1 + ramseyBound (p + 1) M2`
      -- Split off the last element `(vMid, _)` of `H1`: `vMid` is adjacent to all `a` in `H1_init`!
      let lastIdx := ramseyBound (p + 1) M2
      have hlastLt : lastIdx < H1.length := by omega
      let vMid : V := (H1[lastIdx]'hlastLt).1
      let H1_init : List (V × V) := H1.take lastIdx
      have hH1_init_len : H1_init.length = lastIdx := by
        simp only [H1_init, List.length_take]; omega
      have hH1_init_sub : List.Sublist H1_init H1 := List.take_sublist lastIdx H1
      have hH1_init_pair : H1_init.Pairwise
          (fun p1 p2 => (gcol p1.1).val < (gcol p2.1).val ∧ G.adj p1.2 p2.1) :=
        pairwise_sublist hH1_init_sub hH1pair
      have hH1_init_to_mid : ∀ q ∈ H1_init, (gcol q.1).val < (gcol vMid).val ∧ G.adj q.2 vMid := by
        intro q hq
        obtain ⟨⟨i, hi⟩, hget⟩ := exists_fin_getElem_of_mem H1_init q hq
        have hi_lt : i < lastIdx := by omega
        have hgetH : H1[i]'(by omega) = q := by
          have : H1_init[i] = H1[i] := List.getElem_take
          exact this.symm.trans hget
        have hp_lt := pairwise_getElem_lt hH1pair i lastIdx (by omega) hlastLt hi_lt
        rw [hgetH] at hp_lt
        exact hp_lt
      -- Step 2a: Ramsey on `H1_init` (coloring by `G.adj p1.2 p2.2`) gives `H1_ind` of length `M2`
      have hram2 := ramsey_list (fun p1 p2 : V × V => G.adj p1.2 p2.2) (p + 1) M2 H1_init (by omega)
      rcases hram2 with ⟨C2, _, hC2len, hC2pair⟩ | ⟨H1_ind, hIndSub, hIndLen, _⟩
      · exact no_clique_of_hereditaryBBound hb (C2.map Prod.snd) (by simp [hC2len])
          (by rw [List.pairwise_map]; exact hC2pair)
      · -- Step 2b: Dichotomy on `L2 := H1_ind.map Prod.snd` (length `M2 = dichotBound p h2 p`)
        let L2 : List V := H1_ind.map Prod.snd
        have hIndPair : H1_ind.Pairwise
            (fun p1 p2 => (gcol p1.1).val < (gcol p2.1).val ∧ G.adj p1.2 p2.1) :=
          pairwise_sublist hIndSub hH1_init_pair
        have hL2len : M2 ≤ L2.length := by simp [L2, hIndLen]
        have hL2pair : L2.Pairwise (fun u v => (gcol u).val < (gcol v).val) := by
          rw [List.pairwise_map]
          have hcol_eq : ∀ q ∈ H1_ind, gcol q.2 = gcol q.1 :=
            fun q hq => (hH1mem q (hH1_init_sub.subset (hIndSub.subset hq))).2
          generalize H1_ind = Lind at hIndPair hcol_eq ⊢
          induction Lind with
          | nil => exact List.Pairwise.nil
          | cons q qs ihq =>
            have ⟨hh, ht⟩ := List.pairwise_cons.mp hIndPair
            refine List.Pairwise.cons ?_ (ihq ht (fun r hr => hcol_eq r (List.mem_cons_of_mem q hr)))
            intro r hr
            rw [hcol_eq q List.mem_cons_self, hcol_eq r (List.mem_cons_of_mem q hr)]
            exact (hh r hr).1
        have hL2_adj_mid : ∀ u ∈ L2, G.adj vMid u := by
          intro u hu
          rw [List.mem_map] at hu
          obtain ⟨q, hq, rfl⟩ := hu
          exact G.symm _ _ (hH1_init_to_mid q (hIndSub.subset hq)).2
        have hL2_lt_mid : ∀ u ∈ L2, (gcol u).val < (gcol vMid).val := by
          intro u hu
          rw [List.mem_map] at hu
          obtain ⟨q, hq, rfl⟩ := hu
          have hcol_q := (hH1mem q (hH1_init_sub.subset (hIndSub.subset hq))).2
          rw [hcol_q]
          exact (hH1_init_to_mid q (hIndSub.subset hq)).1
        have hdich2 := dichotomy_lemma G k p hp gcol hg (h2 + p) h2 p rfl (by omega) L2 hL2pair hL2len
        rcases hdich2 with ⟨H2, hH2len, hH2mem, hH2pair⟩ | ⟨R2, U2, hLight2⟩
        · -- Step 3: Double Half-Graph of size `p + 1` gives `b(H) ≥ p + 1`, contradiction!
          -- For each `i : Fin (p + 1)`, `a i = H2[i].1`, `b' i = H2[i].2`, and `b i` is the
          -- matching first coordinate from `H1_ind` whose second coordinate is `a i`!
          let a : Fin (p + 1) → V := fun i => (H2[i.val]'(by omega)).1
          let bp : Fin (p + 1) → V := fun i => (H2[i.val]'(by omega)).2
          let cs : Fin (p + 1) → Fin k := fun i => gcol (a i)
          have hcs_lt : ∀ i j : Fin (p + 1), i.val < j.val → (cs i).val < (cs j).val := by
            intro i j hij
            exact (pairwise_getElem_lt hH2pair i.val j.val (by omega) (by omega) hij).1
          have hcs_inj : ∀ i j : Fin (p + 1), cs i = cs j → i = j := by
            intro i j heq
            apply Fin.ext
            apply Classical.byContradiction; intro hne
            by_cases hlt : i.val < j.val
            · have := hcs_lt i j hlt; have := congrArg Fin.val heq; omega
            · have := hcs_lt j i (by omega); have := congrArg Fin.val heq; omega
          have hidx_ex : ∀ i : Fin (p + 1), ∃ m : Fin H1_ind.length, (H1_ind[m.val]).2 = a i := by
            intro i
            have haMem : a i ∈ L2 := (hH2mem (H2[i.val]'(by omega)) (List.getElem_mem (by omega))).1
            obtain ⟨⟨m, hm⟩, hget⟩ := exists_fin_getElem_of_mem L2 (a i) haMem
            have hm' : m < H1_ind.length := by simp [L2] at hm; exact hm
            refine ⟨⟨m, hm'⟩, ?_⟩
            have : L2[m] = (H1_ind[m]).2 := by simp [L2]
            exact this.symm.trans hget
          let idxMap : Fin (p + 1) → Fin H1_ind.length := fun i => Classical.choose (hidx_ex i)
          have hidx_spec : ∀ i : Fin (p + 1), (H1_ind[(idxMap i).val]).2 = a i :=
            fun i => Classical.choose_spec (hidx_ex i)
          let b : Fin (p + 1) → V := fun i => (H1_ind[(idxMap i).val]).1
          have hcol_b : ∀ i : Fin (p + 1), gcol (b i) = cs i := by
            intro i
            have hmem := List.getElem_mem (idxMap i).isLt
            have hcol_eq := (hH1mem (H1_ind[(idxMap i).val]) (hH1_init_sub.subset (hIndSub.subset hmem))).2
            dsimp only [b, cs]
            rw [← hcol_eq, hidx_spec i]
          have hcol_bp : ∀ i : Fin (p + 1), gcol (bp i) = cs i :=
            fun i => (hH2mem (H2[i.val]'(by omega)) (List.getElem_mem (by omega))).2
          have hab : ∀ i j : Fin (p + 1), i.val < j.val → G.adj (a i) (b j) := by
            intro i j hij
            have hlt_cs : (gcol (b i)).val < (gcol (b j)).val := by
              rw [hcol_b i, hcol_b j]; exact hcs_lt i j hij
            have hidx_lt : (idxMap i).val < (idxMap j).val := by
              apply Classical.byContradiction; intro hge
              by_cases heq : (idxMap i).val = (idxMap j).val
              · have : b i = b j := by simp only [b, heq]
                rw [this] at hlt_cs; omega
              · have hrev := pairwise_getElem_lt hIndPair (idxMap j).val (idxMap i).val
                  (idxMap j).isLt (idxMap i).isLt (by omega)
                have hgt_cs : (gcol (b j)).val < (gcol (b i)).val := hrev.1
                omega
            have hadj := (pairwise_getElem_lt hIndPair (idxMap i).val (idxMap j).val
              (idxMap i).isLt (idxMap j).isLt hidx_lt).2
            rw [hidx_spec i] at hadj
            exact hadj
          have habp : ∀ i j : Fin (p + 1), j.val < i.val → G.adj (a i) (bp j) := by
            intro i j hji
            have hadj := (pairwise_getElem_lt hH2pair j.val i.val (by omega) (by omega) hji).2
            exact G.symm _ _ hadj
          obtain ⟨S, col, hcol⟩ := doubleHalfGraph_gives_bColoring G k p gcol hg.1 cs hcs_inj
            a b bp (fun _ => rfl) hcol_b hcol_bp hab habp
          have hle := hb S (p + 1) col hcol
          omega
        · exact lightWitness_contradiction hb gcol hg vMid L2 hL2_adj_mid hL2_lt_mid hL2pair R2 U2 hLight2
    · exact lightWitness_contradiction hb gcol hg vTop L1
        (fun u hu => hL0_adj u (hL1sub.subset hu))
        (fun u hu => hL0_lt u (hL1sub.subset hu))
        hL1pair R1 U1 hLight1

/-- Affirmative Resolution of Manouchehr Zaker's Conjecture (arXiv:2003.14233, 2020):
    For every `b`-monotone graph `G` with `b(G) = p` (`p ≥ 1`), every Grundy coloring of `G`
    uses at most `zakerBound p` colors; hence `Γ(G) ≤ zakerBound (b(G))`. -/
theorem zaker_conjecture {V : Type} (G : SimpleGraph V) (p : Nat) (hp : 1 ≤ p)
    (hmono : IsBMonotoneWith G p) (k : Nat) (gcol : V → Fin k)
    (hg : IsGrundyColoring G k gcol) :
    k ≤ zakerBound p :=
  zaker_hereditary_bound G p hp hmono.2 k gcol hg

end ZakerBMonotoneGrundy
