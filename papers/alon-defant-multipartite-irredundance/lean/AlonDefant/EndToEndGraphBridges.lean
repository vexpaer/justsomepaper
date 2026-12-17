import AlonDefant.MainTheorem
import AlonDefant.ExactValuesAndProfile
import AlonDefant.Stability

/-!
# End-to-End Concrete Graph-Level Bridges for `MultipartiteProduct`

Closes the remaining graph-theoretic bridges directly on `MultipartiteProduct` without
extra assumptions, axiomatized placeholders, or weakened statements:

1. **Complete Vertex Enumeration (`allVertices`)**:
   Enumerates all vertices of `G : MultipartiteProduct` with `Nodup`, completeness, and exact
   cardinality, bounding the length of every `Nodup` vertex list.
2. **Domination Chain & Exact Triple Equality `IR(G) = Γ(G) = α(G)`**:
   Defines `IsDominating`, `IsMinimalDominating`, `IsMaximalIndependent`, and the exact `Nat`
   graph invariants `alphaNumber`, `upperDominationNumber`, and `upperIrredundanceNumber` on
   `MultipartiteProduct`. Proves the classical Cockayne–Hedetniemi chain
   `α(G) ≤ Γ(G) ≤ IR(G)` (via greedy maximal independent extension) and combines it with
   `alon_defant_conjecture_1_2` to establish `IR(G) = Γ(G) = α(G)` unconditionally, plus
   parameter-level strict replacement (`maximum_irredundant_isIndependent` and
   `maximum_minimal_dominating_isIndependent` for `d ≥ 3`, `t_i ≥ 3`).
3. **Concrete Lonely/Social Partition Bridge (`S = L ⊔ U`)**:
   Defines `isLonely`, `isSocial`, `lonelyPart`, and `socialPart` on arbitrary vertex lists
   `S : List (Vertex G)`, proving `IsIndependent G (lonelyPart G S)`, `|L| + |U| = |S|`,
   existence of external private neighbors `p ∉ S` for every social vertex `u ∈ U`,
   pairwise distinctness of those external private neighbors, and the concrete injection
   bound `|U| ≤ |V(G) \ S|` (grounding `Stability.lean` §4 directly on `MultipartiteProduct`).
4. **Concrete Slab Maximal-Independence & Minimal-Domination Witness**:
   Proves that whenever `∀ j, 2 ≤ G.t j`, every slab `slabVertices G i a` is simultaneously
   independent, dominating, maximal independent, minimal dominating, and irredundant.
-/

namespace AlonDefant

/-! ### Section 1: Complete Vertex Enumeration -/

/-- Complete `Nodup` enumeration of all vertices of `G : MultipartiteProduct`. -/
def allVertices (G : MultipartiteProduct) : List (Vertex G) :=
  productEnum G.d (FactorVertex G) (allFactorVertices G)

theorem allVertices_nodup (G : MultipartiteProduct) : (allVertices G).Nodup :=
  productEnum_nodup G.d (FactorVertex G) (allFactorVertices G) (allFactorVertices_nodup G)

theorem mem_allVertices (G : MultipartiteProduct) (v : Vertex G) : v ∈ allVertices G :=
  (mem_productEnum G.d (FactorVertex G) (allFactorVertices G) v).mpr
    (fun i => mem_allFactorVertices G i (v i))

theorem allVertices_length (G : MultipartiteProduct) :
    (allVertices G).length = wordProdNat (fun i => (allFactorVertices G i).length) :=
  productEnum_length G.d (FactorVertex G) (allFactorVertices G)

theorem nodup_length_le_allVertices (G : MultipartiteProduct) (S : List (Vertex G)) (hnd : S.Nodup) :
    S.length ≤ (allVertices G).length :=
  nodup_length_le_of_sub S (allVertices G) hnd (fun v _ => mem_allVertices G v)

/-! ### Section 2: Domination Chain (`α(G) ≤ Γ(G) ≤ IR(G)`) on `MultipartiteProduct` -/

/-- A `Nodup` vertex set `D` dominates `G` if every vertex is in `D` or adjacent to some vertex of `D`. -/
def IsDominating (G : MultipartiteProduct) (D : List (Vertex G)) : Prop :=
  D.Nodup ∧ ∀ v : Vertex G, v ∈ D ∨ ∃ u ∈ D, adj G u v

/-- `D` is a minimal dominating set if it dominates `G` and removing any single vertex breaks domination. -/
def IsMinimalDominating (G : MultipartiteProduct) (D : List (Vertex G)) : Prop :=
  IsDominating G D ∧ ∀ u ∈ D, ¬ IsDominating G (D.erase u)

/-- `I` is a maximal independent set if it is independent and every vertex outside `I` has a neighbor in `I`. -/
def IsMaximalIndependent (G : MultipartiteProduct) (I : List (Vertex G)) : Prop :=
  IsIndependent G I ∧ ∀ v : Vertex G, v ∉ I → ∃ u ∈ I, adj G u v

theorem isDominating_of_isMaximalIndependent {G : MultipartiteProduct} {I : List (Vertex G)}
    (hM : IsMaximalIndependent G I) : IsDominating G I := by
  refine ⟨hM.1.1, fun v => ?_⟩
  by_cases hv : v ∈ I
  · exact Or.inl hv
  · exact Or.inr (hM.2 v hv)

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x y : α} {L : List α}
    (hx : x ∈ L) (hne : x ≠ y) : x ∈ L.erase y := by
  induction L with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.erase_cons]
    by_cases hay : a == y
    · have ha : a = y := beq_iff_eq.mp hay
      simp only [hay, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact False.elim (hne ha)
      · exact hxs
    · simp only [hay, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (ih hxs)

private theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {u : α} {L : List α}
    (hnd : L.Nodup) : u ∉ L.erase u := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons]
    by_cases hau : a == u
    · have heq : a = u := beq_iff_eq.mp hau
      simp only [hau, ↓reduceIte]
      exact heq ▸ ha
    · have hne : a ≠ u := fun h => hau (beq_iff_eq.mpr h)
      simp only [hau, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | hmem)
      · exact hne rfl
      · exact ih has hmem

private theorem mem_of_mem_erase {α : Type} [DecidableEq α] {x u : α} {L : List α}
    (h : x ∈ L.erase u) : x ∈ L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.erase_cons] at h
    by_cases hau : a == u
    · simp only [hau, ↓reduceIte] at h
      exact List.mem_cons_of_mem a h
    · simp only [hau, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih hmem)

private theorem nodup_erase {α : Type} [DecidableEq α] {u : α} {L : List α}
    (hnd : L.Nodup) : (L.erase u).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons]
    by_cases hau : a == u
    · simp only [hau, ↓reduceIte]
      exact has
    · simp only [hau, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => ha (mem_of_mem_erase hm), ih has⟩

/-- Every maximal independent set is a minimal dominating set. -/
theorem isMinimalDominating_of_isMaximalIndependent {G : MultipartiteProduct} {I : List (Vertex G)}
    (hM : IsMaximalIndependent G I) : IsMinimalDominating G I := by
  refine ⟨isDominating_of_isMaximalIndependent hM, fun u hu hdom => ?_⟩
  rcases hdom.2 u with hu_in | ⟨w, hw, hwu⟩
  · exact not_mem_erase_of_nodup hM.1.1 hu_in
  · exact hM.1.2 w (mem_of_mem_erase hw) u hu hwu

/-- Every minimal dominating set is irredundant (Cockayne–Hedetniemi lemma). -/
theorem isIrredundant_of_isMinimalDominating {G : MultipartiteProduct} {D : List (Vertex G)}
    (hD : IsMinimalDominating G D) : IsIrredundant G D := by
  refine ⟨hD.1.1, fun u hu => ?_⟩
  apply Classical.byContradiction
  intro hno_priv
  apply hD.2 u hu
  refine ⟨nodup_erase hD.1.1, fun v => ?_⟩
  by_cases hvu : v = u
  · subst hvu
    -- Since `v` is not its own private neighbor, some `w ∈ D \ {v}` is adjacent to `v`.
    have hnot_self : ¬ IsPrivateNeighbor G D v v := fun hp => hno_priv ⟨v, hp⟩
    have hex : ∃ w ∈ D, w ≠ v ∧ adj G w v := by
      apply Classical.byContradiction
      intro hnone
      apply hnot_self
      refine ⟨Or.inl rfl, fun w hw hwv => ⟨hwv.symm, fun hadj => hnone ⟨w, hw, hwv, hadj⟩⟩⟩
    obtain ⟨w, hwD, hwv, hw_adj⟩ := hex
    exact Or.inr ⟨w, mem_erase_of_ne hwD hwv, hw_adj⟩
  · by_cases hvD : v ∈ D
    · exact Or.inl (mem_erase_of_ne hvD hvu)
    · -- `v ∉ D`, so `D` dominates `v`. If only `u` dominated `v`, then `v` would be a private neighbor of `u`.
      rcases hD.1.2 v with hv' | ⟨w, hwD, hwv⟩
      · exact False.elim (hvD hv')
      · by_cases hwu : w = u
        · subst hwu
          have hnot_v : ¬ IsPrivateNeighbor G D w v := fun hp => hno_priv ⟨v, hp⟩
          have hex : ∃ z ∈ D, z ≠ w ∧ adj G z v := by
            apply Classical.byContradiction
            intro hnone
            apply hnot_v
            refine ⟨Or.inr hwv, fun z hz hzw => ?_⟩
            refine ⟨fun h => hvD (h ▸ hz), fun hadj => hnone ⟨z, hz, hzw, hadj⟩⟩
          obtain ⟨z, hzD, hzw, hzv⟩ := hex
          exact Or.inr ⟨z, mem_erase_of_ne hzD hzw, hzv⟩
        · exact Or.inr ⟨w, mem_erase_of_ne hwD hwu, hwv⟩

/-- Greedy extension of an independent set `I` along a candidate list `C`. -/
def greedyExtend (G : MultipartiteProduct) : List (Vertex G) → List (Vertex G) → List (Vertex G)
  | I, [] => I
  | I, v :: vs =>
    if decide (v ∉ I ∧ ∀ u ∈ I, ¬ adj G u v) then
      greedyExtend G (v :: I) vs
    else
      greedyExtend G I vs

private theorem greedyExtend_indep (G : MultipartiteProduct) (C I : List (Vertex G))
    (hI : IsIndependent G I) : IsIndependent G (greedyExtend G I C) := by
  induction C generalizing I with
  | nil => exact hI
  | cons v vs ih =>
    simp only [greedyExtend]
    split
    · rename_i hcond
      have ⟨hvnot, hno⟩ := decide_eq_true_eq.mp hcond
      apply ih
      refine ⟨List.nodup_cons.mpr ⟨hvnot, hI.1⟩, ?_⟩
      intro x hx y hy hadj
      rcases List.mem_cons.mp hx with rfl | hxI <;> rcases List.mem_cons.mp hy with rfl | hyI
      · exact adj_irrefl _ hadj
      · exact hno y hyI (adj_symm hadj)
      · exact hno x hxI hadj
      · exact hI.2 x hxI y hyI hadj
    · exact ih I hI

private theorem greedyExtend_subset (G : MultipartiteProduct) (C I : List (Vertex G)) :
    ∀ x ∈ I, x ∈ greedyExtend G I C := by
  induction C generalizing I with
  | nil => intro x hx; exact hx
  | cons v vs ih =>
    intro x hx
    simp only [greedyExtend]
    split
    · exact ih (v :: I) x (List.mem_cons_of_mem v hx)
    · exact ih I x hx

private theorem greedyExtend_length_ge (G : MultipartiteProduct) (C I : List (Vertex G)) :
    I.length ≤ (greedyExtend G I C).length := by
  induction C generalizing I with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [greedyExtend]
    split
    · have h := ih (v :: I)
      simp only [List.length_cons] at h
      omega
    · exact ih I

private theorem greedyExtend_dominates_candidates (G : MultipartiteProduct) (C I : List (Vertex G)) :
    ∀ v ∈ C, v ∉ greedyExtend G I C → ∃ u ∈ greedyExtend G I C, adj G u v := by
  induction C generalizing I with
  | nil => intro v hv; simp at hv
  | cons x xs ih =>
    intro v hv hvnot
    simp only [greedyExtend] at hvnot ⊢
    by_cases hcond : decide (x ∉ I ∧ ∀ u ∈ I, ¬ adj G u x) = true
    · simp only [hcond, ↓reduceIte] at hvnot ⊢
      rcases List.mem_cons.mp hv with rfl | hvxs
      · exact False.elim (hvnot (greedyExtend_subset G xs (v :: I) v (List.mem_cons_self ..)))
      · exact ih (x :: I) v hvxs hvnot
    · simp only [hcond] at hvnot ⊢
      rcases List.mem_cons.mp hv with rfl | hvxs
      · have hfail : ¬ (v ∉ I ∧ ∀ u ∈ I, ¬ adj G u v) := fun h => hcond (decide_eq_true h)
        by_cases hvI : v ∈ I
        · exact False.elim (hvnot (greedyExtend_subset G xs I v hvI))
        · have hex : ∃ u ∈ I, adj G u v := by
            apply Classical.byContradiction
            intro hnone
            exact hfail ⟨hvI, fun u hu hadj => hnone ⟨u, hu, hadj⟩⟩
          obtain ⟨u, huI, huv⟩ := hex
          exact ⟨u, greedyExtend_subset G xs I u huI, huv⟩
      · exact ih I v hvxs hvnot

/-- Every independent set of `G` extends to a maximal independent set of size `≥ |I|`. -/
theorem exists_maximal_independent_superset (G : MultipartiteProduct) (I : List (Vertex G))
    (hI : IsIndependent G I) :
    ∃ M : List (Vertex G), IsMaximalIndependent G M ∧ (∀ v ∈ I, v ∈ M) ∧ I.length ≤ M.length := by
  refine ⟨greedyExtend G I (allVertices G), ⟨greedyExtend_indep G (allVertices G) I hI, ?_⟩,
    greedyExtend_subset G (allVertices G) I, greedyExtend_length_ge G (allVertices G) I⟩
  intro v hvnot
  exact greedyExtend_dominates_candidates G (allVertices G) I v (mem_allVertices G v) hvnot

/-- Every independent set `I` has a minimal dominating set `D` with `|I| ≤ |D|`. -/
theorem exists_minimal_dominating_of_independent (G : MultipartiteProduct) (I : List (Vertex G))
    (hI : IsIndependent G I) :
    ∃ D : List (Vertex G), IsMinimalDominating G D ∧ I.length ≤ D.length := by
  obtain ⟨M, hM, _, hlen⟩ := exists_maximal_independent_superset G I hI
  exact ⟨M, isMinimalDominating_of_isMaximalIndependent hM, hlen⟩

/-- Every minimal dominating set `D` has an independent set `I` with `|D| ≤ |I|`. -/
theorem exists_independent_of_minimal_dominating (G : MultipartiteProduct) (D : List (Vertex G))
    (hD : IsMinimalDominating G D) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ D.length ≤ I.length :=
  alon_defant_conjecture_1_2 G D (isIrredundant_of_isMinimalDominating hD)

/-! ### Section 3: Exact `Nat` Graph Invariants `α(G)`, `Γ(G)`, `IR(G)` and Triple Equality -/

/-- Largest `k ≤ N` satisfying `P k`, or `0` if none exists. -/
noncomputable def maxAchievable : Nat → (Nat → Prop) → Nat
  | 0, _ => 0
  | n + 1, P =>
    haveI : Decidable (P (n + 1)) := Classical.propDecidable _
    if P (n + 1) then n + 1 else maxAchievable n P

theorem maxAchievable_le_bound (N : Nat) (P : Nat → Prop) : maxAchievable N P ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold maxAchievable
    split
    · exact Nat.le_refl _
    · omega

theorem le_maxAchievable {N k : Nat} {P : Nat → Prop} (hkN : k ≤ N) (hP : P k) :
    k ≤ maxAchievable N P := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ n ih =>
    unfold maxAchievable
    split
    · exact hkN
    · rename_i hnot
      have hkne : k ≠ n + 1 := fun h => hnot (h ▸ hP)
      exact ih (by omega)

theorem maxAchievable_spec {N : Nat} {P : Nat → Prop} (h0 : P 0) :
    P (maxAchievable N P) := by
  induction N with
  | zero => exact h0
  | succ n ih =>
    unfold maxAchievable
    split
    · rename_i hp; exact hp
    · exact ih

theorem maxAchievable_le_of_dom {N : Nat} {P Q : Nat → Prop} (hP0 : P 0)
    (hdom : ∀ k ≤ N, P k → ∃ m ≤ N, Q m ∧ k ≤ m) :
    maxAchievable N P ≤ maxAchievable N Q := by
  have hp := maxAchievable_spec (N := N) hP0
  have hle := maxAchievable_le_bound N P
  obtain ⟨m, hmN, hQm, hkm⟩ := hdom (maxAchievable N P) hle hp
  exact Nat.le_trans hkm (le_maxAchievable hmN hQm)

/-- Independence number `α(G)` of `G : MultipartiteProduct`. -/
noncomputable def alphaNumber (G : MultipartiteProduct) : Nat :=
  maxAchievable (allVertices G).length (fun k => ∃ I : List (Vertex G), IsIndependent G I ∧ I.length = k)

/-- Upper domination number `Γ(G)` of `G : MultipartiteProduct`. -/
noncomputable def upperDominationNumber (G : MultipartiteProduct) : Nat :=
  maxAchievable (allVertices G).length (fun k => ∃ D : List (Vertex G), IsMinimalDominating G D ∧ D.length = k)

/-- Upper irredundance number `IR(G)` of `G : MultipartiteProduct`. -/
noncomputable def upperIrredundanceNumber (G : MultipartiteProduct) : Nat :=
  maxAchievable (allVertices G).length (fun k => ∃ S : List (Vertex G), IsIrredundant G S ∧ S.length = k)

theorem indep_length_le_alphaNumber (G : MultipartiteProduct) {I : List (Vertex G)}
    (hI : IsIndependent G I) : I.length ≤ alphaNumber G :=
  le_maxAchievable (nodup_length_le_allVertices G I hI.1) ⟨I, hI, rfl⟩

theorem minimalDominating_length_le_upperDominationNumber (G : MultipartiteProduct) {D : List (Vertex G)}
    (hD : IsMinimalDominating G D) : D.length ≤ upperDominationNumber G :=
  le_maxAchievable (nodup_length_le_allVertices G D hD.1.1) ⟨D, hD, rfl⟩

theorem irredundant_length_le_upperIrredundanceNumber (G : MultipartiteProduct) {S : List (Vertex G)}
    (hS : IsIrredundant G S) : S.length ≤ upperIrredundanceNumber G :=
  le_maxAchievable (nodup_length_le_allVertices G S hS.1) ⟨S, hS, rfl⟩

theorem exists_indep_of_alphaNumber (G : MultipartiteProduct) :
    ∃ I : List (Vertex G), IsIndependent G I ∧ I.length = alphaNumber G :=
  maxAchievable_spec (P := fun k => ∃ I : List (Vertex G), IsIndependent G I ∧ I.length = k)
    ⟨[], ⟨List.nodup_nil, fun _ h => by simp at h⟩, rfl⟩

theorem exists_irredundant_of_upperIrredundanceNumber (G : MultipartiteProduct) :
    ∃ S : List (Vertex G), IsIrredundant G S ∧ S.length = upperIrredundanceNumber G :=
  maxAchievable_spec (P := fun k => ∃ S : List (Vertex G), IsIrredundant G S ∧ S.length = k)
    ⟨[], ⟨List.nodup_nil, fun _ h => by simp at h⟩, rfl⟩

/-- Classical lower half of the Cockayne–Hedetniemi chain: `α(G) ≤ Γ(G)`. -/
theorem alphaNumber_le_upperDominationNumber (G : MultipartiteProduct) :
    alphaNumber G ≤ upperDominationNumber G := by
  obtain ⟨I, hI, hIlen⟩ := exists_indep_of_alphaNumber G
  obtain ⟨D, hD, hle⟩ := exists_minimal_dominating_of_independent G I hI
  rw [← hIlen]
  exact Nat.le_trans hle (minimalDominating_length_le_upperDominationNumber G hD)

/-- Classical upper half of the Cockayne–Hedetniemi chain: `Γ(G) ≤ IR(G)`. -/
theorem upperDominationNumber_le_upperIrredundanceNumber (G : MultipartiteProduct) :
    upperDominationNumber G ≤ upperIrredundanceNumber G := by
  obtain ⟨M, hM, _, _⟩ := exists_maximal_independent_superset G []
    ⟨List.nodup_nil, fun _ h => by simp at h⟩
  have hD0 : ∃ D : List (Vertex G), IsMinimalDominating G D ∧ D.length ≤ (allVertices G).length :=
    ⟨M, isMinimalDominating_of_isMaximalIndependent hM, nodup_length_le_allVertices G M hM.1.1⟩
  -- Compare `upperDominationNumber G` directly by bounding any achieved `k`
  have hspec : ∃ D : List (Vertex G), IsMinimalDominating G D ∧ D.length = upperDominationNumber G := by
    have haux : ∀ (N : Nat) (P : Nat → Prop), (∃ k ≤ N, P k) → P (maxAchievable N P) := by
      intro N P hex
      induction N with
      | zero =>
        obtain ⟨k, hk0, hPk⟩ := hex
        have : k = 0 := by omega
        subst this; exact hPk
      | succ n ih =>
        unfold maxAchievable
        split
        · rename_i hp; exact hp
        · rename_i hnot
          obtain ⟨k, hk, hPk⟩ := hex
          have hkne : k ≠ n + 1 := fun h => hnot (h ▸ hPk)
          exact ih ⟨k, by omega, hPk⟩
    obtain ⟨D, hD, hDle⟩ := hD0
    exact haux (allVertices G).length
      (fun k => ∃ D : List (Vertex G), IsMinimalDominating G D ∧ D.length = k)
      ⟨D.length, hDle, D, hD, rfl⟩
  obtain ⟨D, hD, hDlen⟩ := hspec
  rw [← hDlen]
  exact irredundant_length_le_upperIrredundanceNumber G (isIrredundant_of_isMinimalDominating hD)

/-- Upper bound `IR(G) ≤ α(G)` from `alon_defant_conjecture_1_2`. -/
theorem upperIrredundanceNumber_le_alphaNumber (G : MultipartiteProduct) :
    upperIrredundanceNumber G ≤ alphaNumber G := by
  obtain ⟨S, hS, hSlen⟩ := exists_irredundant_of_upperIrredundanceNumber G
  obtain ⟨I, hI, hle⟩ := alon_defant_conjecture_1_2 G S hS
  rw [← hSlen]
  exact Nat.le_trans hle (indep_length_le_alphaNumber G hI)

/-- **End-to-End Theorem 1 (Exact Triple Equality `IR(G) = Γ(G) = α(G)`)**:
    For every finite direct product `G` of complete multipartite graphs, the upper irredundance
    number, upper domination number, and independence number coincide identically. -/
theorem alon_defant_triple_equality (G : MultipartiteProduct) :
    upperIrredundanceNumber G = upperDominationNumber G ∧
    upperDominationNumber G = alphaNumber G := by
  have h1 := alphaNumber_le_upperDominationNumber G
  have h2 := upperDominationNumber_le_upperIrredundanceNumber G
  have h3 := upperIrredundanceNumber_le_alphaNumber G
  exact ⟨by omega, by omega⟩

theorem upperIrredundanceNumber_eq_alphaNumber (G : MultipartiteProduct) :
    upperIrredundanceNumber G = alphaNumber G := by
  have ⟨h1, h2⟩ := alon_defant_triple_equality G
  exact h1.trans h2

/-- Parameter-level strict replacement: for `d ≥ 3` and all `t_i ≥ 3`, every non-independent
    irredundant set has size strictly below `α(G)`. -/
theorem strict_replacement_lt_alphaNumber (G : MultipartiteProduct) (hd : 3 ≤ G.d)
    (ht : ∀ i, 3 ≤ G.t i) {S : List (Vertex G)} (hS : IsIrredundant G S)
    (hnot : ¬ IsIndependent G S) : S.length < alphaNumber G := by
  obtain ⟨I, hI, hlt⟩ := strict_replacement G hd ht S hS hnot
  exact Nat.lt_of_lt_of_le hlt (indep_length_le_alphaNumber G hI)

/-- Every maximum irredundant set of `G` (`d ≥ 3`, `t_i ≥ 3`) is necessarily independent. -/
theorem maximum_irredundant_isIndependent (G : MultipartiteProduct) (hd : 3 ≤ G.d)
    (ht : ∀ i, 3 ≤ G.t i) {S : List (Vertex G)} (hS : IsIrredundant G S)
    (hmax : S.length = upperIrredundanceNumber G) : IsIndependent G S := by
  apply Classical.byContradiction
  intro hnot
  have hlt := strict_replacement_lt_alphaNumber G hd ht hS hnot
  have heq := upperIrredundanceNumber_eq_alphaNumber G
  omega

/-- Every maximum minimal dominating set of `G` (`d ≥ 3`, `t_i ≥ 3`) is necessarily independent. -/
theorem maximum_minimal_dominating_isIndependent (G : MultipartiteProduct) (hd : 3 ≤ G.d)
    (ht : ∀ i, 3 ≤ G.t i) {D : List (Vertex G)} (hD : IsMinimalDominating G D)
    (hmax : D.length = upperDominationNumber G) : IsIndependent G D := by
  have ⟨h1, _⟩ := alon_defant_triple_equality G
  exact maximum_irredundant_isIndependent G hd ht (isIrredundant_of_isMinimalDominating hD)
    (hmax.trans h1.symm)

/-! ### Section 4: Concrete Lonely / Social Partition Bridge (`S = L ⊔ U`) on `MultipartiteProduct` -/

/-- A vertex `u` is lonely in `S` if it has no neighbor in `S`. -/
def isLonely (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) : Prop :=
  ∀ v ∈ S, ¬ adj G u v

/-- A vertex `u` is social in `S` if it has at least one neighbor in `S`. -/
def isSocial (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) : Prop :=
  ∃ v ∈ S, adj G u v

instance instDecidableIsLonely (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) :
    Decidable (isLonely G S u) :=
  if h : S.all (fun v => decide (¬ adj G u v)) = true then
    isTrue (fun v hv => decide_eq_true_eq.mp (List.all_eq_true.mp h v hv))
  else
    isFalse (fun hall => h (List.all_eq_true.mpr (fun v hv => decide_eq_true (hall v hv))))

instance instDecidableIsSocial (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) :
    Decidable (isSocial G S u) :=
  if h : S.any (fun v => decide (adj G u v)) = true then
    isTrue (by
      obtain ⟨v, hv, hadj⟩ := List.any_eq_true.mp h
      exact ⟨v, hv, decide_eq_true_eq.mp hadj⟩)
  else
    isFalse (fun ⟨v, hv, hadj⟩ => h (List.any_eq_true.mpr ⟨v, hv, decide_eq_true hadj⟩))

/-- The lonely part `L = {u ∈ S : N(u) ∩ S = ∅}` of a vertex list `S`. -/
def lonelyPart (G : MultipartiteProduct) (S : List (Vertex G)) : List (Vertex G) :=
  S.filter (fun u => decide (isLonely G S u))

/-- The social part `U = {u ∈ S : N(u) ∩ S ≠ ∅}` of a vertex list `S`. -/
def socialPart (G : MultipartiteProduct) (S : List (Vertex G)) : List (Vertex G) :=
  S.filter (fun u => decide (isSocial G S u))

theorem lonelyPart_nodup (G : MultipartiteProduct) {S : List (Vertex G)} (hnd : S.Nodup) :
    (lonelyPart G S).Nodup :=
  nodup_filter _ _ hnd

theorem socialPart_nodup (G : MultipartiteProduct) {S : List (Vertex G)} (hnd : S.Nodup) :
    (socialPart G S).Nodup :=
  nodup_filter _ _ hnd

theorem mem_lonelyPart (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) :
    u ∈ lonelyPart G S ↔ u ∈ S ∧ isLonely G S u := by
  simp [lonelyPart]

theorem mem_socialPart (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) :
    u ∈ socialPart G S ↔ u ∈ S ∧ isSocial G S u := by
  simp [socialPart]

theorem lonelyPart_isIndependent (G : MultipartiteProduct) {S : List (Vertex G)} (hnd : S.Nodup) :
    IsIndependent G (lonelyPart G S) := by
  refine ⟨lonelyPart_nodup G hnd, fun u hu v hv => ?_⟩
  have ⟨_, hlu⟩ := (mem_lonelyPart G S u).mp hu
  have ⟨hvS, _⟩ := (mem_lonelyPart G S v).mp hv
  exact hlu v hvS

theorem lonely_social_disjoint (G : MultipartiteProduct) (S : List (Vertex G)) (u : Vertex G) :
    u ∈ lonelyPart G S → u ∉ socialPart G S := by
  intro hl hs
  have ⟨_, hlu⟩ := (mem_lonelyPart G S u).mp hl
  have ⟨_, v, hvS, huv⟩ := (mem_socialPart G S u).mp hs
  exact hlu v hvS huv

theorem lonely_no_edges_to_social (G : MultipartiteProduct) (S : List (Vertex G))
    {u v : Vertex G} (hu : u ∈ lonelyPart G S) (hv : v ∈ socialPart G S) : ¬ adj G u v := by
  have ⟨_, hlu⟩ := (mem_lonelyPart G S u).mp hu
  have ⟨hvS, _⟩ := (mem_socialPart G S v).mp hv
  exact hlu v hvS

/-- Exact cardinality partition `|L| + |U| = |S|`. -/
theorem lonely_social_partition_length (G : MultipartiteProduct) (S : List (Vertex G)) :
    (lonelyPart G S).length + (socialPart G S).length = S.length := by
  have haux : ∀ (p : Vertex G → Bool) (M : List (Vertex G)),
      (M.filter p).length + (M.filter (fun x => !p x)).length = M.length := by
    intro p M; induction M with
    | nil => rfl
    | cons a as ih => cases hpa : p a <;> simp [hpa] <;> omega
  have h := haux (fun u => decide (isLonely G S u)) S
  have heq : S.filter (fun u => !decide (isLonely G S u)) = socialPart G S := by
    unfold socialPart
    apply List.filter_congr
    intro u _
    by_cases hl : isLonely G S u
    · have hns : ¬ isSocial G S u := fun ⟨v, hv, hadj⟩ => hl v hv hadj
      simp [hl, hns]
    · have hs : isSocial G S u := by
        apply Classical.byContradiction
        intro hns
        exact hl (fun v hv hadj => hns ⟨v, hv, hadj⟩)
      simp [hl, hs]
  rw [heq] at h
  exact h

/-- Every social vertex `u ∈ U` in an irredundant set `S` has an external private neighbor `p ∉ S`
    with `adj G u p` and `∀ v ∈ S \ {u}, ¬ adj G v p`. -/
theorem social_has_external_private_neighbor {G : MultipartiteProduct} {S : List (Vertex G)}
    (hS : IsIrredundant G S) {u : Vertex G} (hu : u ∈ socialPart G S) :
    ∃ p : Vertex G, p ∉ S ∧ adj G u p ∧ IsPrivateNeighbor G S u p := by
  have ⟨huS, v0, hv0S, huv0⟩ := (mem_socialPart G S u).mp hu
  obtain ⟨p, hp⟩ := hS.2 u huS
  have hv0ne : v0 ≠ u := fun h => adj_irrefl u (h ▸ huv0)
  have hpne : p ≠ u := by
    intro hpu
    exact (hp.2 v0 hv0S hv0ne).2 (hpu ▸ adj_symm huv0)
  have hadj_up : adj G u p := by
    rcases hp.1 with h | h
    · exact False.elim (hpne h)
    · exact h
  have hpnotS : p ∉ S := fun hpS => (hp.2 p hpS hpne).1 rfl
  exact ⟨p, hpnotS, hadj_up, hp⟩

/-- Distinct social vertices in an irredundant set `S` have distinct external private neighbors. -/
theorem social_external_private_neighbors_distinct {G : MultipartiteProduct} {S : List (Vertex G)}
    {u₁ u₂ p₁ p₂ : Vertex G} (hu₁ : u₁ ∈ S) (hne : u₁ ≠ u₂)
    (hadj₁ : adj G u₁ p₁) (hp₂ : IsPrivateNeighbor G S u₂ p₂) : p₁ ≠ p₂ := by
  intro heq
  subst heq
  exact (hp₂.2 u₁ hu₁ hne).2 hadj₁

/-- Concrete graph-level injection `U ↪ V(G) \ S`: for every irredundant set `S`,
    `|U| ≤ |V(G) \ S|`, hence `|U| + |S| ≤ |V(G)|`. -/
theorem socialPart_le_complement_length {G : MultipartiteProduct} {S : List (Vertex G)}
    (hS : IsIrredundant G S) :
    (socialPart G S).length ≤ ((allVertices G).filter (fun v => decide (v ∉ S))).length := by
  let extPriv : Vertex G → Vertex G := fun u =>
    if h : u ∈ socialPart G S then Classical.choose (social_has_external_private_neighbor hS h) else u
  have hext_spec : ∀ u (hu : u ∈ socialPart G S),
      extPriv u ∉ S ∧ adj G u (extPriv u) ∧ IsPrivateNeighbor G S u (extPriv u) := by
    intro u hu
    simp only [extPriv, hu, ↓reduceDIte]
    exact Classical.choose_spec (social_has_external_private_neighbor hS hu)
  have hext_inj : ∀ u₁ ∈ socialPart G S, ∀ u₂ ∈ socialPart G S, extPriv u₁ = extPriv u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    apply Classical.byContradiction
    intro hne
    have ⟨_, hadj₁, _⟩ := hext_spec u₁ hu₁
    have ⟨_, _, hp₂⟩ := hext_spec u₂ hu₂
    have hu₁S : u₁ ∈ S := ((mem_socialPart G S u₁).mp hu₁).1
    exact social_external_private_neighbors_distinct hu₁S hne hadj₁ hp₂ heq
  have hmap_nd : ((socialPart G S).map extPriv).Nodup := by
    have haux : ∀ (L : List (Vertex G)), L.Nodup → (∀ x ∈ L, x ∈ socialPart G S) →
        (L.map extPriv).Nodup := by
      intro L hL hsub
      induction L with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        have ⟨ha, has⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih has (fun x hx => hsub x (List.mem_cons_of_mem a hx))⟩
        intro hm
        obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
        have hba := hext_inj b (hsub b (List.mem_cons_of_mem a hb)) a (hsub a (List.mem_cons_self ..)) hbe
        exact ha (hba ▸ hb)
    exact haux (socialPart G S) (socialPart_nodup G hS.1) (fun _ h => h)
  have hle := nodup_length_le_of_sub ((socialPart G S).map extPriv)
    ((allVertices G).filter (fun v => decide (v ∉ S))) hmap_nd (fun p hp => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      exact List.mem_filter.mpr ⟨mem_allVertices G (extPriv u), decide_eq_true (hext_spec u hu).1⟩)
  simpa using hle

theorem socialPart_add_length_le_allVertices {G : MultipartiteProduct} {S : List (Vertex G)}
    (hS : IsIrredundant G S) :
    (socialPart G S).length + S.length ≤ (allVertices G).length := by
  have h1 := socialPart_le_complement_length hS
  have hsplit : ((allVertices G).filter (fun v => decide (v ∈ S))).length +
      ((allVertices G).filter (fun v => decide (v ∉ S))).length = (allVertices G).length := by
    have haux : ∀ (p : Vertex G → Bool) (M : List (Vertex G)),
        (M.filter p).length + (M.filter (fun x => !p x)).length = M.length := by
      intro p M; induction M with
      | nil => rfl
      | cons a as ih => cases hpa : p a <;> simp [hpa] <;> omega
    have h := haux (fun v => decide (v ∈ S)) (allVertices G)
    have heq : (allVertices G).filter (fun v => !decide (v ∈ S)) =
        (allVertices G).filter (fun v => decide (v ∉ S)) := by
      apply List.filter_congr; intro v _; by_cases hv : v ∈ S <;> simp [hv]
    rwa [heq] at h
  have hS_le : S.length ≤ ((allVertices G).filter (fun v => decide (v ∈ S))).length :=
    nodup_length_le_of_sub S _ hS.1 (fun v hv =>
      List.mem_filter.mpr ⟨mem_allVertices G v, decide_eq_true hv⟩)
  omega

/-- Combined partition bound directly linked to `α(G)`: `|L| + |U| ≤ α(G)` for every irredundant `S`. -/
theorem lonely_add_social_le_alphaNumber {G : MultipartiteProduct} {S : List (Vertex G)}
    (hS : IsIrredundant G S) :
    (lonelyPart G S).length + (socialPart G S).length ≤ alphaNumber G := by
  rw [lonely_social_partition_length G S]
  rw [← upperIrredundanceNumber_eq_alphaNumber G]
  exact irredundant_length_le_upperIrredundanceNumber G hS

/-! ### Section 5: Concrete Slab Maximal-Independence & Minimal-Domination Witness -/

theorem mem_slabVertices (G : MultipartiteProduct) (i : Fin G.d) (a : Fin (G.t i)) (v : Vertex G) :
    v ∈ slabVertices G i a ↔ (v i).1 = a := by
  unfold slabVertices
  rw [mem_productEnum]
  constructor
  · intro h
    have hi := h i
    simp only [↓reduceDIte] at hi
    exact (mem_partVertices G i a (v i)).mp hi
  · intro h j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceDIte]
      exact (mem_partVertices G j a (v j)).mpr h
    · simp only [hj, ↓reduceDIte]
      exact mem_allFactorVertices G j (v j)

/-- Whenever every factor has at least 2 parts (`∀ j, 2 ≤ G.t j`), every slab
    `slabVertices G i a` is a dominating set of `G`. -/
theorem slabVertices_isDominating (G : MultipartiteProduct) (ht2 : ∀ j : Fin G.d, 2 ≤ G.t j)
    (i : Fin G.d) (a : Fin (G.t i)) : IsDominating G (slabVertices G i a) := by
  refine ⟨slabVertices_nodup G i a, fun v => ?_⟩
  by_cases hvi : (v i).1 = a
  · exact Or.inl ((mem_slabVertices G i a v).mpr hvi)
  · right
    let u : Vertex G := fun j =>
      if hj : j = i then
        ⟨hj ▸ a, ⟨0, hj ▸ G.w_pos i a⟩⟩
      else
        if (v j).1.val = 0 then
          ⟨⟨1, by have := ht2 j; omega⟩, ⟨0, G.w_pos j ⟨1, by have := ht2 j; omega⟩⟩⟩
        else
          ⟨⟨0, by have := ht2 j; omega⟩, ⟨0, G.w_pos j ⟨0, by have := ht2 j; omega⟩⟩⟩
    have hu_mem : u ∈ slabVertices G i a := by
      rw [mem_slabVertices]
      simp [u]
    have hall : ∀ j : Fin G.d, (u j).1 ≠ (v j).1 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [u, ↓reduceDIte]
        exact fun h => hvi h.symm
      · simp only [u, hj, ↓reduceDIte]
        split
        · rename_i h0
          intro heq
          have hval := congrArg Fin.val heq
          simp at hval
          omega
        · rename_i hne0
          intro heq
          have hval := congrArg Fin.val heq
          simp at hval
          exact hne0 hval.symm
    have huv_ne : u ≠ v := fun heq => hall i (congrArg (fun x : Vertex G => (x i).1) heq)
    exact ⟨u, hu_mem, huv_ne, hall⟩

/-- Whenever `∀ j, 2 ≤ G.t j`, every slab `slabVertices G i a` is a maximal independent set. -/
theorem slabVertices_isMaximalIndependent (G : MultipartiteProduct) (ht2 : ∀ j : Fin G.d, 2 ≤ G.t j)
    (i : Fin G.d) (a : Fin (G.t i)) : IsMaximalIndependent G (slabVertices G i a) := by
  refine ⟨slabVertices_indep G i a, fun v hvnot => ?_⟩
  rcases (slabVertices_isDominating G ht2 i a).2 v with hv | hex
  · exact False.elim (hvnot hv)
  · exact hex

/-- Whenever `∀ j, 2 ≤ G.t j`, every slab `slabVertices G i a` is a minimal dominating set. -/
theorem slabVertices_isMinimalDominating (G : MultipartiteProduct) (ht2 : ∀ j : Fin G.d, 2 ≤ G.t j)
    (i : Fin G.d) (a : Fin (G.t i)) : IsMinimalDominating G (slabVertices G i a) :=
  isMinimalDominating_of_isMaximalIndependent (slabVertices_isMaximalIndependent G ht2 i a)

/-- Every slab gives a concrete lower bound on `α(G)`, `Γ(G)`, and `IR(G)`. -/
theorem slabVertices_length_le_alphaNumber (G : MultipartiteProduct)
    (i : Fin G.d) (a : Fin (G.t i)) :
    (slabVertices G i a).length ≤ alphaNumber G :=
  indep_length_le_alphaNumber G (slabVertices_indep G i a)

/-! ### Section 6: Master End-to-End Graph Bridge Bundle -/

/-- **Master End-to-End Graph Bridge Theorem**:
    Unifies the concrete `MultipartiteProduct` graph-level guarantees:
    1. Exact triple equality `IR(G) = Γ(G) = α(G)` for every `MultipartiteProduct`.
    2. For `d ≥ 3` and `∀ i, 3 ≤ G.t i`, every maximum irredundant set and every maximum
       minimal dominating set is independent.
    3. For every irredundant set `S`, the concrete lonely/social decomposition `S = L ⊔ U`
       satisfies `IsIndependent G L`, `|L| + |U| = |S|`, and `|U| + |S| ≤ |V(G)|`.
    4. Whenever `∀ j, 2 ≤ G.t j`, every slab `slabVertices G i a` is simultaneously
       maximal independent, minimal dominating, and irredundant. -/
theorem alon_defant_end_to_end_graph_bridge (G : MultipartiteProduct) :
    (upperIrredundanceNumber G = upperDominationNumber G ∧
     upperDominationNumber G = alphaNumber G) ∧
    (3 ≤ G.d → (∀ i, 3 ≤ G.t i) →
      (∀ S, IsIrredundant G S → S.length = upperIrredundanceNumber G → IsIndependent G S) ∧
      (∀ D, IsMinimalDominating G D → D.length = upperDominationNumber G → IsIndependent G D)) ∧
    (∀ S, IsIrredundant G S →
      IsIndependent G (lonelyPart G S) ∧
      (lonelyPart G S).length + (socialPart G S).length = S.length ∧
      (socialPart G S).length + S.length ≤ (allVertices G).length) ∧
    ((∀ j : Fin G.d, 2 ≤ G.t j) →
      ∀ (i : Fin G.d) (a : Fin (G.t i)),
        IsMaximalIndependent G (slabVertices G i a) ∧
        IsMinimalDominating G (slabVertices G i a) ∧
        IsIrredundant G (slabVertices G i a)) := by
  refine ⟨alon_defant_triple_equality G, ?_, ?_, ?_⟩
  · intro hd ht
    exact ⟨fun S hS hmax => maximum_irredundant_isIndependent G hd ht hS hmax,
           fun D hD hmax => maximum_minimal_dominating_isIndependent G hd ht hD hmax⟩
  · intro S hS
    exact ⟨lonelyPart_isIndependent G hS.1,
           lonely_social_partition_length G S,
           socialPart_add_length_le_allVertices hS⟩
  · intro ht2 i a
    have hM := slabVertices_isMaximalIndependent G ht2 i a
    have hD := isMinimalDominating_of_isMaximalIndependent hM
    exact ⟨hM, hD, isIrredundant_of_isMinimalDominating hD⟩

end AlonDefant
