import AlonDefant.Completion

/-!
# Direct Products of Complete Multipartite Graphs: Definitions, Cell/Mask Enumeration, and Elementary Cases

Defines `MultipartiteProduct`, `Vertex`, `adj`, `IsIndependent`, `IsIrredundant`,
cell/mask/slab vertex enumerations, part-size sorting isomorphism, and all elementary cases
(`d = 0`, `∃ i, t i ≤ 2`, `d = 1`, and `K_3 × K_3` pure-social exclusion).
-/

namespace AlonDefant

structure MultipartiteProduct where
  d : Nat
  t : Fin d → Nat
  w : (i : Fin d) → Fin (t i) → Nat
  w_pos : ∀ i a, 1 ≤ w i a

abbrev Vertex (G : MultipartiteProduct) :=
  (i : Fin G.d) → (a : Fin (G.t i)) × Fin (G.w i a)

instance instDecidableEqVertex (G : MultipartiteProduct) : DecidableEq (Vertex G) := fun u v =>
  if h : (List.finRange G.d).all (fun i => decide (u i = v i)) = true then
    isTrue (by
      funext i
      exact decide_eq_true_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse (by
      intro heq
      apply h
      rw [List.all_eq_true]
      intro i _
      simp [heq])

def adj (G : MultipartiteProduct) (u v : Vertex G) : Prop :=
  u ≠ v ∧ ∀ i : Fin G.d, (u i).1 ≠ (v i).1

instance instDecidableAdj (G : MultipartiteProduct) (u v : Vertex G) : Decidable (adj G u v) :=
  if h : u ≠ v ∧ (List.finRange G.d).all (fun i => decide ((u i).1 ≠ (v i).1)) = true then
    isTrue ⟨h.1, fun i => decide_eq_true_eq.mp (List.all_eq_true.mp h.2 i (List.mem_finRange i))⟩
  else
    isFalse (fun ⟨hne, hall⟩ => h ⟨hne, List.all_eq_true.mpr (fun i _ => decide_eq_true (hall i))⟩)

theorem adj_symm {G : MultipartiteProduct} {u v : Vertex G} (h : adj G u v) : adj G v u :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

theorem adj_irrefl {G : MultipartiteProduct} (u : Vertex G) : ¬ adj G u u :=
  fun h => h.1 rfl

def IsIndependent (G : MultipartiteProduct) (S : List (Vertex G)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ adj G u v

def IsPrivateNeighbor (G : MultipartiteProduct) (S : List (Vertex G)) (u p : Vertex G) : Prop :=
  (p = u ∨ adj G u p) ∧ ∀ v ∈ S, v ≠ u → p ≠ v ∧ ¬ adj G v p

def IsIrredundant (G : MultipartiteProduct) (S : List (Vertex G)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∃ p : Vertex G, IsPrivateNeighbor G S u p

theorem isIrredundant_of_isIndependent {G : MultipartiteProduct} {S : List (Vertex G)}
    (hI : IsIndependent G S) : IsIrredundant G S := by
  refine ⟨hI.1, fun u hu => ⟨u, Or.inl rfl, fun v hv hvu => ⟨hvu.symm, hI.2 v hv u hu⟩⟩⟩

def wordOfVertex (G : MultipartiteProduct) (v : Vertex G) : Word G.d :=
  fun i => (v i).1.val

def padW (G : MultipartiteProduct) (i : Fin G.d) (a : Nat) : Nat :=
  if h : a < G.t i then G.w i ⟨a, h⟩ else 0

/-! ### Graph isomorphism via part-size sorting -/

def IsSorted (G : MultipartiteProduct) : Prop :=
  ∀ i : Fin G.d, ∀ a b : Nat, a ≤ b → padW G i b ≤ padW G i a

private def insertDesc {n : Nat} (f : Fin n → Nat) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if f y ≤ f x then x :: y :: ys else y :: insertDesc f x ys

private def sortDesc {n : Nat} (f : Fin n → Nat) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertDesc f x (sortDesc f xs)

private theorem exists_perm_sorted {n : Nat} (f : Fin n → Nat) :
    ∃ (p : Fin n → Fin n) (q : Fin n → Fin n),
      (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) ∧
      (∀ a b : Fin n, a.val ≤ b.val → f (p b) ≤ f (p a)) := by
  have hinsert_len : ∀ x L, (insertDesc f x L).length = L.length + 1 := by
    intro x L
    induction L with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertDesc]
      split
      · rfl
      · simp [ih]
  have hinsert_mem : ∀ x L z, z ∈ insertDesc f x L ↔ z = x ∨ z ∈ L := by
    intro x L z
    induction L with
    | nil => simp [insertDesc]
    | cons y ys ih =>
      simp only [insertDesc]
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]; constructor <;> (rintro (h | h | h) <;> simp [h])
  have hinsert_nd : ∀ x L, x ∉ L → L.Nodup → (insertDesc f x L).Nodup := by
    intro x L hx hL
    induction L with
    | nil => simp [insertDesc]
    | cons y ys ih =>
      have ⟨hy, hys⟩ := List.nodup_cons.mp hL
      have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
      have hxys : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
      simp only [insertDesc]
      split
      · exact List.nodup_cons.mpr ⟨hx, hL⟩
      · rw [List.nodup_cons]
        refine ⟨?_, ih hxys hys⟩
        rw [hinsert_mem]
        rintro (rfl | hyys)
        · exact hxy rfl
        · exact hy hyys
  have hinsert_sorted : ∀ x L,
      (∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≤ j → f L[j] ≤ f L[i]) →
      (∀ (i j : Nat) (hi : i < (insertDesc f x L).length) (hj : j < (insertDesc f x L).length),
        i ≤ j → f (insertDesc f x L)[j] ≤ f (insertDesc f x L)[i]) := by
    intro x L hL
    induction L with
    | nil =>
      intro i j hi hj _
      simp only [insertDesc, List.length_singleton] at hi hj
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars; exact Nat.le_refl _
    | cons y ys ih =>
      simp only [insertDesc]
      split
      · rename_i hyx
        intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact Nat.le_refl _
          | succ j' =>
            have h0j' : f ((y :: ys)[j']'(Nat.lt_of_succ_lt_succ hj)) ≤ f ((y :: ys)[0]'(Nat.zero_lt_succ _)) :=
              hL 0 j' (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt_succ hj) (Nat.zero_le _)
            simp only [List.getElem_cons_zero] at h0j' ⊢
            simp only [List.getElem_cons_succ]
            omega
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hL i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)
      · rename_i hlt
        have hys_sorted : ∀ (i j : Nat) (hi : i < ys.length) (hj : j < ys.length), i ≤ j → f ys[j] ≤ f ys[i] := by
          intro i j hi hj hij
          exact hL (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
        have hrec := ih hys_sorted
        intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact Nat.le_refl _
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hmem : ((insertDesc f x ys)[j']'(Nat.lt_of_succ_lt_succ hj)) ∈ insertDesc f x ys := List.getElem_mem _
            rcases (hinsert_mem x ys _).mp hmem with heq | hys_mem
            · rw [heq]; omega
            · obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hys_mem
              rw [← hkeq]
              exact hL 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_le _)
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hrec i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)
  let L := sortDesc f (List.finRange n)
  have hsort_len : ∀ M, (sortDesc f M).length = M.length := by
    intro M; induction M with
    | nil => rfl
    | cons x xs ih => simp [sortDesc, hinsert_len, ih]
  have hsort_mem : ∀ M z, z ∈ sortDesc f M ↔ z ∈ M := by
    intro M z; induction M with
    | nil => simp [sortDesc]
    | cons x xs ih => simp [sortDesc, hinsert_mem, ih]
  have hsort_nd : ∀ M, M.Nodup → (sortDesc f M).Nodup := by
    intro M hM; induction M with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hM
      exact hinsert_nd x (sortDesc f xs) (fun h => hx ((hsort_mem xs x).mp h)) (ih hxs)
  have hsort_sorted : ∀ M (i j : Nat) (hi : i < (sortDesc f M).length) (hj : j < (sortDesc f M).length),
      i ≤ j → f (sortDesc f M)[j] ≤ f (sortDesc f M)[i] := by
    intro M; induction M with
    | nil => intro i _ hi _ _; simp [sortDesc] at hi
    | cons x xs ih => exact hinsert_sorted x (sortDesc f xs) ih
  have hLlen : L.length = n := by simp [L, hsort_len]
  have hLnd : L.Nodup := hsort_nd (List.finRange n) (List.nodup_finRange n)
  let p : Fin n → Fin n := fun a => L[a.val]'(hLlen.symm ▸ a.isLt)
  have hp_surj : ∀ y : Fin n, ∃ a : Fin n, p a = y := by
    intro y
    have hy : y ∈ L := (hsort_mem (List.finRange n) y).mpr (List.mem_finRange y)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hy
    exact ⟨⟨k, hLlen ▸ hk⟩, hkeq⟩
  have hp_inj : ∀ a b : Fin n, p a = p b → a = b := by
    intro a b hab
    apply Fin.ext
    have haux : ∀ (M : List (Fin n)), M.Nodup → (i j : Nat) → (hi : i < M.length) → (hj : j < M.length) →
        M[i] = M[j] → i = j := by
      intro M
      induction M with
      | nil => intro _ _ _ hi _ _; simp at hi
      | cons x xs ih =>
        intro hMnd i j hi hj heq
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hMnd
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact False.elim (hx (heq ▸ List.getElem_mem _))
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
            exact False.elim (hx (heq.symm ▸ List.getElem_mem _))
          | succ j' =>
            simp only [List.getElem_cons_succ] at heq
            exact congrArg Nat.succ (ih hxs i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)
    exact haux L hLnd a.val b.val (hLlen.symm ▸ a.isLt) (hLlen.symm ▸ b.isLt) hab
  let q : Fin n → Fin n := fun y => Classical.choose (hp_surj y)
  refine ⟨p, q, fun y => Classical.choose_spec (hp_surj y), fun a => hp_inj _ _ (Classical.choose_spec (hp_surj (p a))), ?_⟩
  intro a b hab
  exact hsort_sorted (List.finRange n) a.val b.val (hLlen.symm ▸ a.isLt) (hLlen.symm ▸ b.isLt) hab

private theorem sigma_fin_eq {n : Nat} {w : Fin n → Nat} {a b : Fin n}
    {oa : Fin (w a)} {ob : Fin (w b)} (hab : a = b) (ho : oa.val = ob.val) :
    (⟨a, oa⟩ : (x : Fin n) × Fin (w x)) = ⟨b, ob⟩ := by
  subst hab
  congr 1
  exact Fin.ext ho

/-- Every `MultipartiteProduct` is isomorphic to one with nonincreasing part sizes. -/
theorem exists_sorted_iso (G : MultipartiteProduct) :
    ∃ (G' : MultipartiteProduct),
      ∃ (hd : G'.d = G.d), (∀ i : Fin G.d, G'.t ⟨i.val, hd.symm ▸ i.isLt⟩ = G.t i) ∧
      IsSorted G' ∧
      ∃ (φ : Vertex G → Vertex G') (ψ : Vertex G' → Vertex G),
        (∀ v, ψ (φ v) = v) ∧ (∀ v', φ (ψ v') = v') ∧
        (∀ u v, adj G u v ↔ adj G' (φ u) (φ v)) := by
  let p : (i : Fin G.d) → Fin (G.t i) → Fin (G.t i) := fun i =>
    Classical.choose (exists_perm_sorted (G.w i))
  let q : (i : Fin G.d) → Fin (G.t i) → Fin (G.t i) := fun i =>
    Classical.choose (Classical.choose_spec (exists_perm_sorted (G.w i)))
  have hpq : ∀ i x, p i (q i x) = x := fun i =>
    (Classical.choose_spec (Classical.choose_spec (exists_perm_sorted (G.w i)))).1
  have hqp : ∀ i x, q i (p i x) = x := fun i =>
    (Classical.choose_spec (Classical.choose_spec (exists_perm_sorted (G.w i)))).2.1
  have hmono : ∀ i (a b : Fin (G.t i)), a.val ≤ b.val → G.w i (p i b) ≤ G.w i (p i a) := fun i =>
    (Classical.choose_spec (Classical.choose_spec (exists_perm_sorted (G.w i)))).2.2
  let G' : MultipartiteProduct := {
    d := G.d
    t := G.t
    w := fun i a => G.w i (p i a)
    w_pos := fun i a => G.w_pos i (p i a)
  }
  let φ : Vertex G → Vertex G' := fun v i =>
    ⟨q i (v i).1, ⟨(v i).2.val, by dsimp [G']; rw [hpq i (v i).1]; exact (v i).2.isLt⟩⟩
  let ψ : Vertex G' → Vertex G := fun v' i =>
    ⟨p i (v' i).1, (v' i).2⟩
  have hψφ : ∀ v : Vertex G, ψ (φ v) = v := by
    intro v; funext i
    exact sigma_fin_eq (hpq i (v i).1) rfl
  have hφψ : ∀ v' : Vertex G', φ (ψ v') = v' := by
    intro v'; funext i
    exact sigma_fin_eq (hqp i (v' i).1) rfl
  refine ⟨G', rfl, fun _ => rfl, ?_, φ, ψ, hψφ, hφψ, ?_⟩
  · intro i a b hab
    unfold padW
    by_cases hb : b < G'.t i
    · have ha : a < G'.t i := Nat.lt_of_le_of_lt hab hb
      simp only [ha, hb, ↓reduceDIte]
      exact hmono i ⟨a, ha⟩ ⟨b, hb⟩ hab
    · simp only [hb, ↓reduceDIte]
      exact Nat.zero_le _
  · intro u v
    constructor
    · rintro ⟨hne, hall⟩
      refine ⟨fun heq => hne (by have h := congrArg ψ heq; rwa [hψφ, hψφ] at h), ?_⟩
      intro i heq
      apply hall i
      have := congrArg (p i) heq
      simpa [φ, hpq] using this
    · rintro ⟨hne, hall⟩
      refine ⟨fun heq => hne (congrArg φ heq), ?_⟩
      intro i heq
      apply hall i
      simp [φ, heq]

/-! ### Elementary Cases: `d = 0`, `t i ≤ 2`, `d = 1` -/

/-- If `G` has no edges, every irredundant set is already independent. -/
theorem indep_of_edgeless {G : MultipartiteProduct} (hedgeless : ∀ u v : Vertex G, ¬ adj G u v)
    {S : List (Vertex G)} (hS : IsIrredundant G S) : IsIndependent G S :=
  ⟨hS.1, fun u _ v _ => hedgeless u v⟩

/-- Bipartite case (`∃ i, G.t i = 2`): `L ∪ (U ∩ A) ∪ {p_u : u ∈ U ∩ B}` is independent of size `|S|`. -/
theorem bipartite_case {G : MultipartiteProduct} (i0 : Fin G.d) (ht2 : G.t i0 = 2)
    {S : List (Vertex G)} (hS : IsIrredundant G S) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ I.length = S.length := by
  let isIso : Vertex G → Bool := fun u => (S.all (fun v => decide (¬ adj G u v)))
  let priv : Vertex G → Vertex G := fun u =>
    if h : u ∈ S then Classical.choose (hS.2 u h) else u
  have hpriv : ∀ u ∈ S, IsPrivateNeighbor G S u (priv u) := fun u hu => by
    simp only [priv, hu, ↓reduceDIte]
    exact Classical.choose_spec (hS.2 u hu)
  let f : Vertex G → Vertex G := fun u =>
    if isIso u then u
    else if (u i0).1.val = 0 then u
    else priv u
  -- Properties of non-isolated vertices
  have hnoniso_adj : ∀ u ∈ S, isIso u = false → adj G u (priv u) ∧ priv u ∉ S := by
    intro u hu hiso
    have hp := hpriv u hu
    have hex_adj : ∃ v ∈ S, adj G u v := by
      apply Classical.byContradiction
      intro hnone
      have ht : isIso u = true := by
        simp only [isIso, List.all_eq_true, decide_eq_true_eq]
        intro v hv hadj; exact hnone ⟨v, hv, hadj⟩
      rw [ht] at hiso; simp at hiso
    obtain ⟨v, hvS, huv⟩ := hex_adj
    have hvne : v ≠ u := fun h => adj_irrefl u (h ▸ huv)
    have hpne : priv u ≠ u := by
      intro heq
      have hna := (hp.2 v hvS hvne).2
      rw [heq] at hna
      exact hna (adj_symm huv)
    have hadj : adj G u (priv u) := by
      rcases hp.1 with h | h
      · exact False.elim (hpne h)
      · exact h
    have hpnotS : priv u ∉ S := by
      intro hpS
      exact (hp.2 (priv u) hpS hpne).1 rfl
    exact ⟨hadj, hpnotS⟩
  have hf_inj : ∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v := by
    intro u hu v hv heq
    by_cases hiu : isIso u = true
    · by_cases hiv : isIso v = true
      · simpa [f, hiu, hiv] using heq
      · have hivf : isIso v = false := Bool.eq_false_iff.mpr hiv
        by_cases hv0 : (v i0).1.val = 0
        · simpa [f, hiu, hivf, hv0] using heq
        · simp only [f, hiu, hivf, hv0, ↓reduceIte, Bool.false_eq_true] at heq
          have ⟨_, hpnotS⟩ := hnoniso_adj v hv hivf
          exact False.elim (hpnotS (heq ▸ hu))
    · have hiuf : isIso u = false := Bool.eq_false_iff.mpr hiu
      by_cases hu0 : (u i0).1.val = 0
      · by_cases hiv : isIso v = true
        · simpa [f, hiuf, hu0, hiv] using heq
        · have hivf : isIso v = false := Bool.eq_false_iff.mpr hiv
          by_cases hv0 : (v i0).1.val = 0
          · simpa [f, hiuf, hu0, hivf, hv0] using heq
          · simp only [f, hiuf, hu0, hivf, hv0, ↓reduceIte, Bool.false_eq_true] at heq
            have ⟨_, hpnotS⟩ := hnoniso_adj v hv hivf
            exact False.elim (hpnotS (heq ▸ hu))
      · by_cases hiv : isIso v = true
        · simp only [f, hiuf, hu0, hiv, ↓reduceIte, Bool.false_eq_true] at heq
          have ⟨_, hpnotS⟩ := hnoniso_adj u hu hiuf
          exact False.elim (hpnotS (heq.symm ▸ hv))
        · have hivf : isIso v = false := Bool.eq_false_iff.mpr hiv
          by_cases hv0 : (v i0).1.val = 0
          · simp only [f, hiuf, hu0, hivf, hv0, ↓reduceIte, Bool.false_eq_true] at heq
            have ⟨_, hpnotS⟩ := hnoniso_adj u hu hiuf
            exact False.elim (hpnotS (heq.symm ▸ hv))
          · simp only [f, hiuf, hu0, hivf, hv0, ↓reduceIte, Bool.false_eq_true] at heq
            apply Classical.byContradiction
            intro huv
            have ⟨hadj_u, _⟩ := hnoniso_adj u hu hiuf
            have hpv := hpriv v hv
            have hna := (hpv.2 u hu huv).2
            rw [← heq] at hna
            exact hna hadj_u
  let I := S.map f
  have hInd : I.Nodup := by
    have haux : ∀ (L : List (Vertex G)), L.Nodup → (∀ x ∈ L, x ∈ S) → (L.map f).Nodup := by
      intro L hLnd hLsub
      induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hLnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih has (fun x hx => hLsub x (List.mem_cons_of_mem a hx))⟩
        intro hmem
        obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
        have hba := hf_inj b (hLsub b (List.mem_cons_of_mem a hb)) a (hLsub a (List.mem_cons_self ..)) hbeq
        exact ha (hba ▸ hb)
    exact haux S hS.1 (fun _ h => h)
  -- Every non-isolated vertex u has f u in side 0!
  have hf_side0 : ∀ u ∈ S, isIso u = false → (f u i0).1.val = 0 := by
    intro u hu hiuf
    by_cases hu0 : (u i0).1.val = 0
    · simp [f, hiuf, hu0]
    · simp only [f, hiuf, hu0, ↓reduceIte, Bool.false_eq_true]
      have ⟨hadj, _⟩ := hnoniso_adj u hu hiuf
      have hne : (u i0).1 ≠ (priv u i0).1 := hadj.2 i0
      have hu_lt := (u i0).1.isLt
      have hp_lt := (priv u i0).1.isLt
      have hne_val : (u i0).1.val ≠ (priv u i0).1.val := fun h => hne (Fin.ext h)
      omega
  refine ⟨I, ⟨hInd, ?_⟩, List.length_map _⟩
  intro x hx y hy hadj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  by_cases hiu : isIso u = true
  · have hfu : f u = u := by simp [f, hiu]
    rw [hfu] at hadj
    by_cases hiv : isIso v = true
    · have hfv : f v = v := by simp [f, hiv]
      rw [hfv] at hadj
      have := decide_eq_true_eq.mp (List.all_eq_true.mp hiu v hv)
      exact this hadj
    · have hivf : isIso v = false := Bool.eq_false_iff.mpr hiv
      by_cases hv0 : (v i0).1.val = 0
      · have hfv : f v = v := by simp [f, hivf, hv0]
        rw [hfv] at hadj
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hiu v hv) hadj
      · have hfv : f v = priv v := by simp [f, hivf, hv0]
        rw [hfv] at hadj
        have huv : u ≠ v := by intro heq; subst heq; rw [hiu] at hivf; simp at hivf
        exact (hpriv v hv).2 u hu huv |>.2 hadj
  · have hiuf : isIso u = false := Bool.eq_false_iff.mpr hiu
    by_cases hiv : isIso v = true
    · have hfv : f v = v := by simp [f, hiv]
      rw [hfv] at hadj
      by_cases hu0 : (u i0).1.val = 0
      · have hfu : f u = u := by simp [f, hiuf, hu0]
        rw [hfu] at hadj
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hiv u hu) (adj_symm hadj)
      · have hfu : f u = priv u := by simp [f, hiuf, hu0]
        rw [hfu] at hadj
        have hvu : v ≠ u := by intro heq; subst heq; rw [hiv] at hiuf; simp at hiuf
        exact (hpriv u hu).2 v hv hvu |>.2 (adj_symm hadj)
    · have hivf : isIso v = false := Bool.eq_false_iff.mpr hiv
      have hs0u := hf_side0 u hu hiuf
      have hs0v := hf_side0 v hv hivf
      have hne := hadj.2 i0
      exact hne (Fin.ext (hs0u.trans hs0v.symm))

/-- Single-factor case (`G.d = 1`): every irredundant set has size `≤` some independent set. -/
theorem single_factor_case {G : MultipartiteProduct} (hd1 : G.d = 1)
    {S : List (Vertex G)} (hS : IsIrredundant G S) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ S.length ≤ I.length := by
  by_cases hind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj G u v
  · exact ⟨S, ⟨hS.1, hind⟩, Nat.le_refl _⟩
  · -- S has an edge u ~ v
    have hex : ∃ u ∈ S, ∃ v ∈ S, adj G u v := by
      apply Classical.byContradiction
      intro hnone
      apply hind
      intro u hu v hv hadj
      exact hnone ⟨u, hu, v, hv, hadj⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hex
    have i0 : Fin G.d := ⟨0, by omega⟩
    have huv_ne : u ≠ v := huv.1
    obtain ⟨pu, hpu⟩ := hS.2 u hu
    obtain ⟨pv, hpv⟩ := hS.2 v hv
    have hpune : pu ≠ u := fun h => (hpu.2 v hv huv_ne.symm).2 (h ▸ adj_symm huv)
    have hadj_u : adj G u pu := by rcases hpu.1 with h | h; exact False.elim (hpune h); exact h
    have hpvne : pv ≠ v := fun h => (hpv.2 u hu huv_ne).2 (h ▸ huv)
    have hadj_v : adj G v pv := by rcases hpv.1 with h | h; exact False.elim (hpvne h); exact h
    -- Every w ∈ S \ {u} is non-adjacent to pu, so (w i0).1 = (pu i0).1
    -- Every w ∈ S \ {v} is non-adjacent to pv, so (w i0).1 = (pv i0).1
    -- Also pu ~ u means (pu i0).1 ≠ (u i0).1; pv ~ v means (pv i0).1 ≠ (v i0).1.
    -- And u ∈ S \ {v} ⇒ (u i0).1 = (pv i0).1; v ∈ S \ {u} ⇒ (v i0).1 = (pu i0).1!
    -- For any w ∈ S \ {u, v}, (w i0).1 = (pu i0).1 = (v i0).1 AND (w i0).1 = (pv i0).1 = (u i0).1,
    -- contradicting (u i0).1 ≠ (v i0).1! Thus S ⊆ {u, v}, so S.length ≤ 2!
    have hpu_part : (v i0).1 = (pu i0).1 := by
      have hna := (hpu.2 v hv huv_ne.symm).2
      apply Classical.byContradiction
      intro hne
      apply hna
      refine ⟨(hpu.2 v hv huv_ne.symm).1.symm, fun i => ?_⟩
      have : i = i0 := Fin.ext (by have := i.isLt; omega)
      subst this; exact hne
    have hpv_part : (u i0).1 = (pv i0).1 := by
      have hna := (hpv.2 u hu huv_ne).2
      apply Classical.byContradiction
      intro hne
      apply hna
      refine ⟨(hpv.2 u hu huv_ne).1.symm, fun i => ?_⟩
      have : i = i0 := Fin.ext (by have := i.isLt; omega)
      subst this; exact hne
    have hS_sub : ∀ w ∈ S, w = u ∨ w = v := by
      intro w hw
      by_cases hwu : w = u
      · exact Or.inl hwu
      · by_cases hwv : w = v
        · exact Or.inr hwv
        · have hw_pu : (w i0).1 = (pu i0).1 := by
            have hna := (hpu.2 w hw hwu).2
            apply Classical.byContradiction
            intro hne
            apply hna
            refine ⟨(hpu.2 w hw hwu).1.symm, fun i => ?_⟩
            have : i = i0 := Fin.ext (by have := i.isLt; omega)
            subst this; exact hne
          have hw_pv : (w i0).1 = (pv i0).1 := by
            have hna := (hpv.2 w hw hwv).2
            apply Classical.byContradiction
            intro hne
            apply hna
            refine ⟨(hpv.2 w hw hwv).1.symm, fun i => ?_⟩
            have : i = i0 := Fin.ext (by have := i.isLt; omega)
            subst this; exact hne
          exact False.elim (huv.2 i0 (hpv_part.trans (hw_pv.symm.trans (hw_pu.trans hpu_part.symm))))
    have hS_le_2 : S.length ≤ 2 := by
      have := nodup_length_le_of_sub S [u, v] hS.1 (fun w hw => by
        rcases hS_sub w hw with rfl | rfl <;> simp)
      simpa using this
    -- Moreover v and pu are DISTINCT and in the SAME part (v i0).1 = (pu i0).1, so [v, pu] is independent of size 2!
    have hvpu_ne : v ≠ pu := (hpu.2 v hv huv_ne.symm).1.symm
    refine ⟨[v, pu], ⟨?_, ?_⟩, by simpa using hS_le_2⟩
    · simp [List.nodup_cons, hvpu_ne]
    · intro x hx y hy hadj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact adj_irrefl _ hadj
      · exact hadj.2 i0 hpu_part
      · exact hadj.2 i0 hpu_part.symm
      · exact adj_irrefl _ hadj

/-! ### `K_3 × K_3` pure-social exclusion (`L = ∅`, `|S| = 4` impossible) -/

theorem k3_x_k3_no_4_social {G : MultipartiteProduct}
    (hd2 : G.d = 2)
    (ht0 : G.t ⟨0, by omega⟩ = 3) (ht1 : G.t ⟨1, by omega⟩ = 3)
    (hw0 : ∀ a : Fin (G.t ⟨0, by omega⟩), G.w ⟨0, by omega⟩ a = 1)
    (hw1 : ∀ a : Fin (G.t ⟨1, by omega⟩), G.w ⟨1, by omega⟩ a = 1)
    {S : List (Vertex G)} (hS : IsIrredundant G S)
    (hnoL : ∀ u ∈ S, ∃ v ∈ S, adj G u v) :
    S.length ≤ 3 := by
  -- Map each vertex to its (r, c) ∈ Fin 3 × Fin 3; since all part sizes are 1, this is injective!
  let i0 : Fin G.d := ⟨0, by omega⟩
  let i1 : Fin G.d := ⟨1, by omega⟩
  let rOf : Vertex G → Nat := fun v => (v i0).1.val
  let cOf : Vertex G → Nat := fun v => (v i1).1.val
  have hrc_lt : ∀ v : Vertex G, rOf v < 3 ∧ cOf v < 3 := fun v =>
    ⟨ht0 ▸ (v i0).1.isLt, ht1 ▸ (v i1).1.isLt⟩
  have hrc_inj : ∀ u v : Vertex G, rOf u = rOf v → cOf u = cOf v → u = v := by
    intro u v hr hc
    funext i
    have hi : i = i0 ∨ i = i1 := by
      have hilt := i.isLt
      by_cases h0 : i.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by change i.val = 1; omega))
    rcases hi with rfl | rfl
    · apply Sigma.ext (Fin.ext hr)
      have h1 : G.w i0 (u i0).1 = 1 := hw0 _
      have h2 : G.w i0 (v i0).1 = 1 := hw0 _
      cases hu : u i0 with | mk a oa =>
      cases hv : v i0 with | mk b ob =>
      have hab : a = b := Fin.ext (by simpa [rOf, hu, hv] using hr)
      subst hab
      have hoa : oa = ob := Fin.ext (by have h1 := oa.isLt; have h2 := ob.isLt; have h3 : G.w i0 a = 1 := hw0 a; omega)
      rw [hoa]
    · apply Sigma.ext (Fin.ext hc)
      cases hu : u i1 with | mk a oa =>
      cases hv : v i1 with | mk b ob =>
      have hab : a = b := Fin.ext (by simpa [cOf, hu, hv] using hc)
      subst hab
      have hoa : oa = ob := Fin.ext (by have h1 := oa.isLt; have h2 := ob.isLt; have h3 : G.w i1 a = 1 := hw1 a; omega)
      rw [hoa]
  have hadj_iff : ∀ u v : Vertex G, adj G u v ↔ rOf u ≠ rOf v ∧ cOf u ≠ cOf v := by
    intro u v
    constructor
    · intro ⟨_, hall⟩
      exact ⟨fun h => hall i0 (Fin.ext h), fun h => hall i1 (Fin.ext h)⟩
    · intro ⟨hr, hc⟩
      refine ⟨fun heq => hr (congrArg rOf heq), fun i => ?_⟩
      have hi : i = i0 ∨ i = i1 := by
        have hilt := i.isLt
        by_cases h0 : i.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by change i.val = 1; omega))
      rcases hi with rfl | rfl
      · exact fun h => hr (congrArg Fin.val h)
      · exact fun h => hc (congrArg Fin.val h)
  -- For every u ∈ S, since u is not isolated, it has an external private neighbor p_u with
  -- rOf p_u ≠ rOf u, cOf p_u ≠ cOf u, and ∀ v ∈ S \ {u}, rOf p_u = rOf v ∨ cOf p_u = cOf v.
  have hpriv_rc : ∀ u ∈ S, ∃ pr pc : Nat, pr < 3 ∧ pc < 3 ∧
      pr ≠ rOf u ∧ pc ≠ cOf u ∧
      (∀ v ∈ S, v ≠ u → pr = rOf v ∨ pc = cOf v) ∧
      (∀ v ∈ S, ¬ (pr = rOf v ∧ pc = cOf v)) := by
    intro u hu
    obtain ⟨p, hp⟩ := hS.2 u hu
    obtain ⟨v0, hv0S, huv0⟩ := hnoL u hu
    have hpne : p ≠ u := fun h => (hp.2 v0 hv0S huv0.1.symm).2 (h ▸ adj_symm huv0)
    have hadj_up : adj G u p := by rcases hp.1 with h | h; exact False.elim (hpne h); exact h
    have ⟨hrne, hcne⟩ := (hadj_iff u p).mp hadj_up
    refine ⟨rOf p, cOf p, (hrc_lt p).1, (hrc_lt p).2, hrne.symm, hcne.symm, ?_, ?_⟩
    · intro v hv hvu
      have hna := (hp.2 v hv hvu).2
      apply Classical.byContradiction
      intro hnor
      apply hna
      rw [hadj_iff]
      exact ⟨fun h => hnor (Or.inl h.symm), fun h => hnor (Or.inr h.symm)⟩
    · intro v hv ⟨hr, hc⟩
      have hpv : p = v := hrc_inj p v hr hc
      by_cases hvu : v = u
      · subst hvu; exact hpne hpv
      · exact (hp.2 v hv hvu).1 hpv
  -- Map each vertex to a grid index in 0..8: idx v = 3 * rOf v + cOf v.
  -- Check all 126 strictly increasing 4-tuples a < b < c < d in 0..8 via kernel `decide`!
  let hasPriv (u a b c : Nat) : Bool :=
    (List.range 9).any (fun p =>
      p / 3 != u / 3 && p % 3 != u % 3 &&
      p != a && p != b && p != c &&
      (p / 3 == a / 3 || p % 3 == a % 3) &&
      (p / 3 == b / 3 || p % 3 == b % 3) &&
      (p / 3 == c / 3 || p % 3 == c % 3))
  have h3x3_bool :
      (List.range 9).all (fun a =>
      (List.range 9).all (fun b =>
      (List.range 9).all (fun c =>
      (List.range 9).all (fun d =>
        !(a < b && b < c && c < d &&
          hasPriv a b c d && hasPriv b a c d && hasPriv c a b d && hasPriv d a b c))))) = true := by
    decide
  apply Classical.byContradiction
  intro hgt3
  have hge4 : 4 ≤ S.length := by omega
  let idxOf : Vertex G → Nat := fun v => 3 * rOf v + cOf v
  have hidx_lt : ∀ v : Vertex G, idxOf v < 9 := fun v => by
    have ⟨hr, hc⟩ := hrc_lt v; simp [idxOf]; omega
  have hidx_inj : ∀ u v : Vertex G, idxOf u = idxOf v → u = v := fun u v h => by
    have ⟨hru, hcu⟩ := hrc_lt u
    have ⟨hrv, hcv⟩ := hrc_lt v
    simp only [idxOf] at h
    exact hrc_inj u v (by omega) (by omega)
  have hpriv_bool : ∀ u a b c : Vertex G, u ∈ S → a ∈ S → b ∈ S → c ∈ S →
      a ≠ u → b ≠ u → c ≠ u → hasPriv (idxOf u) (idxOf a) (idxOf b) (idxOf c) = true := by
    intro u a b c hu ha hb hc hau hbu hcu
    obtain ⟨pr, pc, hpr, hpc, hrne, hcne, hcov, hnotS⟩ := hpriv_rc u hu
    rw [List.any_eq_true]
    refine ⟨3 * pr + pc, List.mem_range.mpr (by omega), ?_⟩
    have hdiv : (3 * pr + pc) / 3 = pr := by omega
    have hmod : (3 * pr + pc) % 3 = pc := by omega
    have hdiv_v : ∀ v : Vertex G, idxOf v / 3 = rOf v := fun v => by
      have ⟨_, hcv⟩ := hrc_lt v; simp [idxOf]; omega
    have hmod_v : ∀ v : Vertex G, idxOf v % 3 = cOf v := fun v => by
      have ⟨_, hcv⟩ := hrc_lt v; simp [idxOf]; omega
    have hne_p : ∀ v ∈ S, 3 * pr + pc ≠ idxOf v := fun v hv heq => by
      have ⟨_, hcv⟩ := hrc_lt v; simp only [idxOf] at heq
      exact hnotS v hv ⟨by omega, by omega⟩
    simp only [hdiv, hmod, hdiv_v, hmod_v, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hrne, hcne⟩, hne_p a ha⟩, hne_p b hb⟩, hne_p c hc⟩,
      hcov a ha hau⟩, hcov b hb hbu⟩, hcov c hc hcu⟩
  -- Pick 4 distinct elements of S and sort them by idxOf
  have hnd_idx : ∀ (i j : Nat) (hi : i < S.length) (hj : j < S.length), i ≠ j → S[i] ≠ S[j] := by
    intro i j hi hj hij heq
    have haux : ∀ (M : List (Vertex G)), M.Nodup → (a b : Nat) → (ha : a < M.length) → (hb : b < M.length) →
        M[a] = M[b] → a = b := by
      intro M; induction M with
      | nil => intro _ _ _ ha _ _; simp at ha
      | cons x xs ih =>
        intro hM a b ha hb h
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hM
        cases a with
        | zero => cases b with
          | zero => rfl
          | succ b' => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact False.elim (hx (h ▸ List.getElem_mem _))
        | succ a' => cases b with
          | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact False.elim (hx (h.symm ▸ List.getElem_mem _))
          | succ b' => simp only [List.getElem_cons_succ] at h; exact congrArg Nat.succ (ih hxs a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) h)
    exact hij (haux S hS.1 i j hi hj heq)
  -- Sort the first 4 elements of S by idxOf ascending
  let ins (x : Vertex G) (L : List (Vertex G)) : List (Vertex G) :=
    match L with
    | [] => [x]
    | y :: ys => if idxOf x ≤ idxOf y then x :: y :: ys else y :: x :: ys
  -- Even simpler: pick 4 distinct elements from S sorted by idxOf using filter on List.range 9!
  let idxs := (List.range 9).filter (fun k => decide (∃ v ∈ S, idxOf v = k))
  have hidxs_len : 4 ≤ idxs.length := by
    have hsub : ∀ v ∈ S, idxOf v ∈ idxs := fun v hv =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (hidx_lt v), decide_eq_true ⟨v, hv, rfl⟩⟩
    have hmap_nd : (S.map idxOf).Nodup := by
      have haux : ∀ (L : List (Vertex G)), L.Nodup → (L.map idxOf).Nodup := by
        intro L hL; induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
          rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm; exact hx (hidx_inj y x hye ▸ hy), ih hxs⟩
      exact haux S hS.1
    have hle := nodup_length_le_of_sub (S.map idxOf) idxs hmap_nd (fun k hk => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk; exact hsub v hv)
    simp only [List.length_map] at hle; omega
  have hidxs_sorted : ∀ (i j : Nat) (hi : i < idxs.length) (hj : j < idxs.length), i < j → idxs[i] < idxs[j] := by
    have haux : ∀ (p : Nat → Bool) (L : List Nat),
        (∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j]) →
        (∀ (i j : Nat) (hi : i < (L.filter p).length) (hj : j < (L.filter p).length), i < j → (L.filter p)[i] < (L.filter p)[j]) := by
      intro p L
      induction L with
      | nil => intro _ i _ hi _ _; simp at hi
      | cons x xs ih =>
        intro hL
        have hxs : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j] :=
          fun i j hi hj hij => hL (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
        have hrec := ih hxs
        by_cases hpx : p x = true
        · simp only [List.filter_cons, hpx, ↓reduceIte]
          intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hmem : (xs.filter p)[j']'(Nat.lt_of_succ_lt_succ hj) ∈ xs :=
                (List.mem_filter.mp (List.getElem_mem _)).1
              obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
              rw [← hkeq]
              exact hL 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact hrec i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)
        · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
          simp only [List.filter_cons, hpxf]
          exact hrec
    exact haux _ (List.range 9) (fun i j hi hj hij => by simp [List.getElem_range] at hi hj ⊢; exact hij)
  let a := idxs[0]'(by omega)
  let b := idxs[1]'(by omega)
  let c := idxs[2]'(by omega)
  let d := idxs[3]'(by omega)
  have hab : a < b := hidxs_sorted 0 1 (by omega) (by omega) (by decide)
  have hbc : b < c := hidxs_sorted 1 2 (by omega) (by omega) (by decide)
  have hcd : c < d := hidxs_sorted 2 3 (by omega) (by omega) (by decide)
  have hget : ∀ (k : Nat) (hk : k < idxs.length), ∃ v ∈ S, idxOf v = idxs[k] := fun k hk =>
    decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hk)).2
  obtain ⟨va, hva, hea⟩ := hget 0 (by omega)
  obtain ⟨vb, hvb, heb⟩ := hget 1 (by omega)
  obtain ⟨vc, hvc, hec⟩ := hget 2 (by omega)
  obtain ⟨vd, hvd, hed⟩ := hget 3 (by omega)
  have hlt9 : ∀ (k : Nat) (hk : k < idxs.length), idxs[k] < 9 := fun k hk =>
    List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hk)).1
  have ha9 : a < 9 := hlt9 0 (by omega)
  have hb9 : b < 9 := hlt9 1 (by omega)
  have hc9 : c < 9 := hlt9 2 (by omega)
  have hd9 : d < 9 := hlt9 3 (by omega)
  have hne_v : ∀ {x y : Vertex G}, idxOf x ≠ idxOf y → x ≠ y := fun h heq => h (congrArg idxOf heq)
  have hpa : hasPriv a b c d = true := by
    dsimp only [a, b, c, d]; rw [← hea, ← heb, ← hec, ← hed]
    exact hpriv_bool va vb vc vd hva hvb hvc hvd (hne_v (by omega)) (hne_v (by omega)) (hne_v (by omega))
  have hpb : hasPriv b a c d = true := by
    dsimp only [a, b, c, d]; rw [← hea, ← heb, ← hec, ← hed]
    exact hpriv_bool vb va vc vd hvb hva hvc hvd (hne_v (by omega)) (hne_v (by omega)) (hne_v (by omega))
  have hpc : hasPriv c a b d = true := by
    dsimp only [a, b, c, d]; rw [← hea, ← heb, ← hec, ← hed]
    exact hpriv_bool vc va vb vd hvc hva hvb hvd (hne_v (by omega)) (hne_v (by omega)) (hne_v (by omega))
  have hpd : hasPriv d a b c = true := by
    dsimp only [a, b, c, d]; rw [← hea, ← heb, ← hec, ← hed]
    exact hpriv_bool vd va vb vc hvd hva hvb hvc (hne_v (by omega)) (hne_v (by omega)) (hne_v (by omega))
  have hbad := List.all_eq_true.mp h3x3_bool a (List.mem_range.mpr ha9)
  have hbad := List.all_eq_true.mp hbad b (List.mem_range.mpr hb9)
  have hbad := List.all_eq_true.mp hbad c (List.mem_range.mpr hc9)
  have hbad := List.all_eq_true.mp hbad d (List.mem_range.mpr hd9)
  simp [hab, hbc, hcd, hpa, hpb, hpc, hpd] at hbad

end AlonDefant
