import FischermannUMD.Graph
import FischermannUMD.PrivateNeighbors
import FischermannUMD.PairGraph
import FischermannUMD.PairGraphGeneral

namespace FischermannUMD

open SimpleGraph PairGraph

/-!
# Pairwise Non-Edge Bounds via `C_{d₁, d₂}`

Bridges the abstract pair-graph theorems (`PairGraph` and `PairGraphGeneral`) to
the complement graph `compGraph G` on `A_{d₁} ⊔ A_{d₂} ⊔ C_{d₁, d₂}` for every
distinct pair `d₁, d₂ ∈ D`.
-/

section PairBounds

variable {n : Nat}

/-- The complement of a simple graph `G`. -/
def compGraph (G : SimpleGraph n) : SimpleGraph n where
  adj u v := (u != v) && !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h), G.symm u v]
  loopless u := by simp

theorem compGraph_adj_iff (G : SimpleGraph n) (u v : Fin n) :
    (compGraph G).adj u v = true ↔ u ≠ v ∧ G.adj u v = false := by
  simp [compGraph, bne_iff_ne]

theorem compGraph_twoEdgesIn (G : SimpleGraph n) (S : Fin n → Bool) :
    (compGraph G).twoEdgesIn S = G.twoNonEdgesIn S := by
  unfold SimpleGraph.twoEdgesIn SimpleGraph.twoNonEdgesIn
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  simp [compGraph, bne, Bool.and_assoc]

theorem compGraph_crossEdges_disjoint (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hdisj : ∀ v, X v = true → Y v = false) :
    (compGraph G).crossEdges X Y = G.crossNonEdges X Y := by
  unfold SimpleGraph.crossEdges SimpleGraph.crossNonEdges compGraph
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  cases hx : X u with
  | false => simp
  | true =>
    cases hy : Y v with
    | false => simp
    | true =>
      have hne : u ≠ v := by
        intro heq; subst heq; have := hdisj u hx; rw [this] at hy; cases hy
      have hbne : (u != v) = true := bne_iff_ne.mpr hne
      simp [hbne, hne]

/-- The set `C_{d₁, d₂}` of shared vertices outside `D` whose neighbors in `D`
are *exactly* `{d₁, d₂}`. -/
def pairShared (G : SimpleGraph n) (D : Fin n → Bool) (d₁ d₂ : Fin n) (x : Fin n) : Bool :=
  sharedSet G D x && G.adj d₁ x && G.adj d₂ x &&
    !((List.finRange n).any fun d => D d && (d != d₁) && (d != d₂) && G.adj d x)

theorem pairShared_iff (G : SimpleGraph n) (D : Fin n → Bool) {d₁ d₂ : Fin n}
    (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂) (x : Fin n) :
    pairShared G D d₁ d₂ x = true ↔
      D x = false ∧ G.adj d₁ x = true ∧ G.adj d₂ x = true ∧
      ∀ d, D d = true → G.adj d x = true → d = d₁ ∨ d = d₂ := by
  constructor
  · intro h
    simp only [pairShared, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hsh, ha1⟩, ha2⟩, hno⟩
    have hnotD : D x = false := by
      unfold sharedSet at hsh
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsh
      exact hsh.1
    refine ⟨hnotD, ha1, ha2, ?_⟩
    intro d hd hdx
    by_cases h1 : d = d₁
    · exact Or.inl h1
    · by_cases h2 : d = d₂
      · exact Or.inr h2
      · exfalso
        have hany : ((List.finRange n).any fun d' => D d' && (d' != d₁) && (d' != d₂) && G.adj d' x) = true :=
          List.any_eq_true.mpr ⟨d, mem_finRange d, by
            simp [hd, bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, hdx]⟩
        rw [hany] at hno; cases hno
  · rintro ⟨hnotD, ha1, ha2, hall⟩
    have hnotPriv : inPriv G D x = false := by
      cases h : inPriv G D x with
      | false => rfl
      | true =>
        obtain ⟨d, hd, hpx⟩ := (inPriv_iff G D x).mp h
        have ⟨_, hdx, hno⟩ := (privNeigh_iff G D d x).mp hpx
        rcases hall d hd hdx with rfl | rfl
        · exact absurd ha2 (by rw [hno d₂ hd₂ (Ne.symm hne)]; decide)
        · exact absurd ha1 (by rw [hno d₁ hd₁ hne]; decide)
    have hsh : sharedSet G D x = true := by
      unfold sharedSet; simp [hnotD, hnotPriv]
    have hno : ((List.finRange n).any fun d => D d && (d != d₁) && (d != d₂) && G.adj d x) = false := by
      cases h : ((List.finRange n).any fun d => D d && (d != d₁) && (d != d₂) && G.adj d x) with
      | false => rfl
      | true =>
        obtain ⟨d, _, hcond⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        rcases hall d hcond.1.1.1 hcond.2 with rfl | rfl
        · exact absurd rfl hcond.1.1.2
        · exact absurd rfl hcond.1.2
    simp [pairShared, hsh, ha1, ha2, hno]

theorem pairShared_symm (G : SimpleGraph n) (D : Fin n → Bool) (d₁ d₂ : Fin n) :
    pairShared G D d₁ d₂ = pairShared G D d₂ d₁ := by
  funext x
  unfold pairShared
  have hany :
      ((List.finRange n).any fun d => D d && (d != d₁) && (d != d₂) && G.adj d x) =
      ((List.finRange n).any fun d => D d && (d != d₂) && (d != d₁) && G.adj d x) := by
    congr 1; funext d
    cases D d <;> cases (d != d₁) <;> cases (d != d₂) <;> cases G.adj d x <;> rfl
  rw [hany]
  cases sharedSet G D x <;> cases G.adj d₁ x <;> cases G.adj d₂ x <;> rfl

theorem pairShared_imp_sharedSet (G : SimpleGraph n) (D : Fin n → Bool) (d₁ d₂ x : Fin n)
    (h : pairShared G D d₁ d₂ x = true) : sharedSet G D x = true := by
  unfold pairShared at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem pairShared_disjoint_priv (G : SimpleGraph n) (D : Fin n → Bool) (d₁ d₂ d x : Fin n)
    (hd : D d = true) (h : privNeigh G D d x = true) : pairShared G D d₁ d₂ x = false := by
  cases hc : pairShared G D d₁ d₂ x with
  | false => rfl
  | true =>
    have hsh := pairShared_imp_sharedSet G D d₁ d₂ x hc
    have hpriv : inPriv G D x = true := (inPriv_iff G D x).mpr ⟨d, hd, h⟩
    have := inPriv_disjoint_shared G D x hpriv
    rw [this] at hsh; cases hsh

theorem pairShared_unique_pair (G : SimpleGraph n) (D : Fin n → Bool)
    {d₁ d₂ d₁' d₂' : Fin n}
    (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂)
    (hd₁' : D d₁' = true) (hd₂' : D d₂' = true) (hne' : d₁' ≠ d₂')
    {x : Fin n}
    (hx : pairShared G D d₁ d₂ x = true)
    (hx' : pairShared G D d₁' d₂' x = true) :
    (d₁ = d₁' ∧ d₂ = d₂') ∨ (d₁ = d₂' ∧ d₂ = d₁') := by
  have ⟨_, ha1, ha2, hall⟩ := (pairShared_iff G D hd₁ hd₂ hne x).mp hx
  have ⟨_, ha1', ha2', _⟩ := (pairShared_iff G D hd₁' hd₂' hne' x).mp hx'
  rcases hall d₁' hd₁' ha1' with h1 | h1
  · rcases hall d₂' hd₂' ha2' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact Or.inl ⟨h1.symm, h2.symm⟩
  · rcases hall d₂' hd₂' ha2' with h2 | h2
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact absurd (h1.trans h2.symm) hne'

/-- Replacing two distinct vertices `d₁, d₂ ∈ D` by two distinct vertices `u, v ∉ D`. -/
def replaceTwo (D : Fin n → Bool) (d₁ d₂ u v : Fin n) (z : Fin n) : Bool :=
  (D z && !(z == d₁) && !(z == d₂)) || (z == u) || (z == v)

theorem cardBool_replaceTwo (D : Fin n → Bool) {d₁ d₂ u v : Fin n}
    (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne_d : d₁ ≠ d₂)
    (hu : D u = false) (hv : D v = false) (hne_uv : u ≠ v) :
    cardBool (replaceTwo D d₁ d₂ u v) = cardBool D := by
  let D1 : Fin n → Bool := fun z => D z && !(z == d₁)
  have h1 := cardBool_erase D d₁ hd₁
  have hD1d2 : D1 d₂ = true := by simp [D1, hd₂, beq_false_of_ne (Ne.symm hne_d)]
  have h2 := cardBool_erase D1 d₂ hD1d2
  let D2 : Fin n → Bool := fun z => D1 z && !(z == d₂)
  have hD2u : D2 u = false := by simp [D2, D1, hu]
  have h3 := cardBool_insert D2 u hD2u
  let D3 : Fin n → Bool := fun z => D2 z || (z == u)
  have hD3v : D3 v = false := by simp [D3, D2, D1, hv, beq_false_of_ne (Ne.symm hne_uv)]
  have h4 := cardBool_insert D3 v hD3v
  have heq : (fun z => D3 z || (z == v)) = replaceTwo D d₁ d₂ u v := rfl
  rw [heq] at h4
  change cardBool D1 + 1 = cardBool D at h1
  change cardBool D2 + 1 = cardBool D1 at h2
  change cardBool D3 = cardBool D2 + 1 at h3
  omega

theorem replaceTwo_ne (D : Fin n → Bool) {d₁ d₂ u v : Fin n} (hu : D u = false) :
    replaceTwo D d₁ d₂ u v ≠ D := by
  intro heq
  have h1 : replaceTwo D d₁ d₂ u v u = true := by simp [replaceTwo]
  rw [heq, hu] at h1; cases h1

/-- Key UMD common-non-neighbor lemma for `compGraph G` on `A_{d₁} ⊔ A_{d₂} ⊔ C_{d₁, d₂}`. -/
theorem pairHyp_of_umd (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂) :
    PairHyp (compGraph G) (privNeigh G D d₁) (privNeigh G D d₂) (pairShared G D d₁ d₂) where
  disj12 := fun v hv => privNeigh_disjoint G D hd₁ hd₂ hne v hv
  disj1C := fun v hv => pairShared_disjoint_priv G D d₁ d₂ d₁ v hd₁ hv
  disj2C := fun v hv => pairShared_disjoint_priv G D d₁ d₂ d₂ v hd₂ hv
  card1 := card_privNeigh_ge_two G D hnoIso humd hd₁
  card2 := card_privNeigh_ge_two G D hnoIso humd hd₂
  hA1 := fun u hu => by
    have ⟨hnotD, hdu, _⟩ := (privNeigh_iff G D d₁ u).mp hu
    obtain ⟨w, hw, hne_wu, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd₁ (Or.inl hdu)
    exact ⟨w, hw, (compGraph_adj_iff G u w).mpr ⟨Ne.symm hne_wu, hnotadj⟩⟩
  hA2 := fun v hv => by
    have ⟨hnotD, hdv, _⟩ := (privNeigh_iff G D d₂ v).mp hv
    obtain ⟨w, hw, hne_wv, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd₂ (Or.inl hdv)
    exact ⟨w, hw, (compGraph_adj_iff G v w).mpr ⟨Ne.symm hne_wv, hnotadj⟩⟩
  hC1 := fun x hx => by
    have ⟨hnotD, ha1, _, _⟩ := (pairShared_iff G D hd₁ hd₂ hne x).mp hx
    obtain ⟨w, hw, hne_wx, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd₁ (Or.inl ha1)
    exact ⟨w, hw, (compGraph_adj_iff G x w).mpr ⟨Ne.symm hne_wx, hnotadj⟩⟩
  hC2 := fun x hx => by
    have ⟨hnotD, _, ha2, _⟩ := (pairShared_iff G D hd₁ hd₂ hne x).mp hx
    obtain ⟨w, hw, hne_wx, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd₂ (Or.inl ha2)
    exact ⟨w, hw, (compGraph_adj_iff G x w).mpr ⟨Ne.symm hne_wx, hnotadj⟩⟩
  hCommon := fun z₁ z₂ hcase => by
    -- Extract: z₁ ∉ D, z₂ ∉ D, z₁ ≠ z₂, and {z₁, z₂} dominates both d₁ and d₂!
    have hfacts : D z₁ = false ∧ D z₂ = false ∧ z₁ ≠ z₂ ∧
        (G.adj z₁ d₁ = true ∨ G.adj z₂ d₁ = true) ∧
        (G.adj z₁ d₂ = true ∨ G.adj z₂ d₂ = true) := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hne12⟩
      · have ⟨hnot1, ha1, _⟩ := (privNeigh_iff G D d₁ z₁).mp h1
        have ⟨hnot2, ha2, _⟩ := (privNeigh_iff G D d₂ z₂).mp h2
        have hne12 : z₁ ≠ z₂ := fun heq => by
          subst heq; have := privNeigh_disjoint G D hd₁ hd₂ hne z₁ h1; rw [this] at h2; cases h2
        exact ⟨hnot1, hnot2, hne12, Or.inl (by rw [G.symm]; exact ha1), Or.inr (by rw [G.symm]; exact ha2)⟩
      · have ⟨hnot1, _, _⟩ := (privNeigh_iff G D d₁ z₁).mp h1
        have ⟨hnot2, ha21, ha22, _⟩ := (pairShared_iff G D hd₁ hd₂ hne z₂).mp h2
        have hne12 : z₁ ≠ z₂ := fun heq => by
          subst heq; have := pairShared_disjoint_priv G D d₁ d₂ d₁ z₁ hd₁ h1; rw [this] at h2; cases h2
        exact ⟨hnot1, hnot2, hne12, Or.inr (by rw [G.symm]; exact ha21), Or.inr (by rw [G.symm]; exact ha22)⟩
      · have ⟨hnot1, _, _⟩ := (privNeigh_iff G D d₂ z₁).mp h1
        have ⟨hnot2, ha21, ha22, _⟩ := (pairShared_iff G D hd₁ hd₂ hne z₂).mp h2
        have hne12 : z₁ ≠ z₂ := fun heq => by
          subst heq; have := pairShared_disjoint_priv G D d₁ d₂ d₂ z₁ hd₂ h1; rw [this] at h2; cases h2
        exact ⟨hnot1, hnot2, hne12, Or.inr (by rw [G.symm]; exact ha21), Or.inr (by rw [G.symm]; exact ha22)⟩
      · have ⟨hnot1, ha11, ha12, _⟩ := (pairShared_iff G D hd₁ hd₂ hne z₁).mp h1
        have ⟨hnot2, _, _, _⟩ := (pairShared_iff G D hd₁ hd₂ hne z₂).mp h2
        exact ⟨hnot1, hnot2, hne12, Or.inl (by rw [G.symm]; exact ha11), Or.inl (by rw [G.symm]; exact ha12)⟩
    rcases hfacts with ⟨hnot1, hnot2, hne12, hdom1, hdom2⟩
    let D' := replaceTwo D d₁ d₂ z₁ z₂
    have hcard : cardBool D' = cardBool D := cardBool_replaceTwo D hd₁ hd₂ hne hnot1 hnot2 hne12
    have hneD : D' ≠ D := replaceTwo_ne D hnot1
    have hnotDom : ¬ G.isDominatingSet D' := by
      intro hdom
      exact hneD ((humd.2 D' hdom).2 hcard)
    -- Pick an undominated vertex w!
    have hex_w : ∃ w : Fin n, D' w = false ∧ ∀ y : Fin n, D' y = true → G.adj y w = false := by
      match Classical.em (∃ w : Fin n, D' w = false ∧ ∀ y : Fin n, D' y = true → G.adj y w = false) with
      | Or.inl h => exact h
      | Or.inr hno =>
        exfalso; apply hnotDom; intro w
        cases hDw : D' w with
        | true => exact Or.inl rfl
        | false =>
          right
          match Classical.em (∃ y : Fin n, D' y = true ∧ G.adj y w = true) with
          | Or.inl hy => exact hy
          | Or.inr hnoy =>
            exfalso; apply hno; refine ⟨w, hDw, fun y hy => ?_⟩
            cases ha : G.adj y w with
            | false => rfl
            | true => exact absurd ⟨y, hy, ha⟩ hnoy
    obtain ⟨w, hD'w, hnoAdj⟩ := hex_w
    have hne_z1 : z₁ ≠ w := fun heq => by
      subst heq; have : D' z₁ = true := by simp [D', replaceTwo]
      rw [this] at hD'w; cases hD'w
    have hne_z2 : z₂ ≠ w := fun heq => by
      subst heq; have : D' z₂ = true := by simp [D', replaceTwo]
      rw [this] at hD'w; cases hD'w
    have hnotadj1 : G.adj z₁ w = false := hnoAdj z₁ (by simp [D', replaceTwo])
    have hnotadj2 : G.adj z₂ w = false := hnoAdj z₂ (by simp [D', replaceTwo])
    -- w cannot be d₁ or d₂ because {z₁, z₂} dominates both!
    have hne_wd1 : w ≠ d₁ := by
      intro heq; subst heq
      rcases hdom1 with h | h
      · rw [h] at hnotadj1; cases hnotadj1
      · rw [h] at hnotadj2; cases hnotadj2
    have hne_wd2 : w ≠ d₂ := by
      intro heq; subst heq
      rcases hdom2 with h | h
      · rw [h] at hnotadj1; cases hnotadj1
      · rw [h] at hnotadj2; cases hnotadj2
    -- Hence w ∉ D!
    have hnotDw : D w = false := by
      cases hDw : D w with
      | false => rfl
      | true =>
        have : D' w = true := by
          simp [D', replaceTwo, hDw, beq_false_of_ne hne_wd1, beq_false_of_ne hne_wd2]
        rw [this] at hD'w; cases hD'w
    -- Every neighbor d ∈ D of w must be d₁ or d₂!
    have hall_w : ∀ d, D d = true → G.adj d w = true → d = d₁ ∨ d = d₂ := by
      intro d hd hdw
      by_cases h1 : d = d₁
      · exact Or.inl h1
      · by_cases h2 : d = d₂
        · exact Or.inr h2
        · exfalso
          have hD'd : D' d = true := by
            simp [D', replaceTwo, hd, beq_false_of_ne h1, beq_false_of_ne h2]
          have := hnoAdj d hD'd; rw [hdw] at this; cases this
    -- Since D dominates w and w ∉ D, w has a neighbor in {d₁, d₂}!
    have hdom_w : G.adj d₁ w = true ∨ G.adj d₂ w = true := by
      rcases humd.1 w with hDw | ⟨d, hd, hdw⟩
      · rw [hnotDw] at hDw; cases hDw
      · rcases hall_w d hd hdw with rfl | rfl
        · exact Or.inl hdw
        · exact Or.inr hdw
    -- Hence w ∈ A_{d₁} ∪ A_{d₂} ∪ C_{d₁, d₂}!
    have hw_mem : (privNeigh G D d₁ w || privNeigh G D d₂ w || pairShared G D d₁ d₂ w) = true := by
      cases ha1 : G.adj d₁ w with
      | true =>
        cases ha2 : G.adj d₂ w with
        | true =>
          have hC : pairShared G D d₁ d₂ w = true :=
            (pairShared_iff G D hd₁ hd₂ hne w).mpr ⟨hnotDw, ha1, ha2, hall_w⟩
          simp [hC]
        | false =>
          have hA1 : privNeigh G D d₁ w = true := by
            apply (privNeigh_iff G D d₁ w).mpr
            refine ⟨hnotDw, ha1, fun d hd hne' => ?_⟩
            cases hdw : G.adj d w with
            | false => rfl
            | true =>
              rcases hall_w d hd hdw with rfl | rfl
              · exact absurd rfl hne'
              · rw [ha2] at hdw; cases hdw
          simp [hA1]
      | false =>
        have ha2 : G.adj d₂ w = true := by
          rcases hdom_w with h | h
          · rw [ha1] at h; cases h
          · exact h
        have hA2 : privNeigh G D d₂ w = true := by
          apply (privNeigh_iff G D d₂ w).mpr
          refine ⟨hnotDw, ha2, fun d hd hne' => ?_⟩
          cases hdw : G.adj d w with
          | false => rfl
          | true =>
            rcases hall_w d hd hdw with rfl | rfl
            · rw [ha1] at hdw; cases hdw
            · exact absurd rfl hne'
        simp [hA2]
    exact ⟨w, hw_mem,
      (compGraph_adj_iff G z₁ w).mpr ⟨hne_z1, hnotadj1⟩,
      (compGraph_adj_iff G z₂ w).mpr ⟨hne_z2, hnotadj2⟩⟩

/-- When `d₁, d₂ ∈ T` (both non-isolated in `G[D]`), `BothNonIso` holds in `compGraph G`. -/
theorem bothNonIso_of_umd (G : SimpleGraph n) (D : Fin n → Bool)
    (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true)
    (ht₁ : nonIsoInD G D d₁ = true) (ht₂ : nonIsoInD G D d₂ = true) :
    BothNonIso (compGraph G) (privNeigh G D d₁) (privNeigh G D d₂) where
  h12 := fun u hu => by
    have ⟨hnotD, _, _⟩ := (privNeigh_iff G D d₁ u).mp hu
    obtain ⟨v, hv, hne_vu, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd₂ (Or.inr ht₂)
    exact ⟨v, hv, (compGraph_adj_iff G u v).mpr ⟨Ne.symm hne_vu, hnotadj⟩⟩
  h21 := fun v hv => by
    have ⟨hnotD, _, _⟩ := (privNeigh_iff G D d₂ v).mp hv
    obtain ⟨u, hu, hne_uv, hnotadj⟩ := single_vertex_nonedge G D humd hnotD hd₁ (Or.inr ht₁)
    exact ⟨u, hu, (compGraph_adj_iff G v u).mpr ⟨Ne.symm hne_uv, hnotadj⟩⟩

/-! ### Instantiated Pair Bounds in Terms of `G` -/

/-- Effective pairwise non-edge surplus `2\tilde{e}_{d₁, d₂}` (plus `4|C_{d₁, d₂}|` to stay in `Nat`):
`2 e_{d₁, d₂} + 2 |Ē(C_{d₁, d₂}, A_{d₁} ∪ A_{d₂})| + twoNonEdgesIn(C_{d₁, d₂})`. -/
def pairEffRaw (G : SimpleGraph n) (D : Fin n → Bool) (d₁ d₂ : Fin n) : Nat :=
  2 * G.crossNonEdges (privNeigh G D d₁) (privNeigh G D d₂) +
  2 * G.crossNonEdges (pairShared G D d₁ d₂) (PairGraph.U12 (privNeigh G D d₁) (privNeigh G D d₂)) +
  G.twoNonEdgesIn (pairShared G D d₁ d₂)

theorem pairEffRaw_eq_compGraph (G : SimpleGraph n) (D : Fin n → Bool)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂) :
    pairEffRaw G D d₁ d₂ =
      2 * (compGraph G).crossEdges (privNeigh G D d₁) (privNeigh G D d₂) +
      2 * (compGraph G).crossEdges (pairShared G D d₁ d₂) (PairGraph.U12 (privNeigh G D d₁) (privNeigh G D d₂)) +
      (compGraph G).twoEdgesIn (pairShared G D d₁ d₂) := by
  unfold pairEffRaw
  have h1 := compGraph_crossEdges_disjoint G (privNeigh G D d₁) (privNeigh G D d₂)
    (fun v hv => privNeigh_disjoint G D hd₁ hd₂ hne v hv)
  have hdisjCU : ∀ v, pairShared G D d₁ d₂ v = true →
      PairGraph.U12 (privNeigh G D d₁) (privNeigh G D d₂) v = false := by
    intro v hv
    unfold PairGraph.U12
    cases h1' : privNeigh G D d₁ v with
    | true => have := pairShared_disjoint_priv G D d₁ d₂ d₁ v hd₁ h1'; rw [this] at hv; cases hv
    | false =>
      cases h2' : privNeigh G D d₂ v with
      | true => have := pairShared_disjoint_priv G D d₁ d₂ d₂ v hd₂ h2'; rw [this] at hv; cases hv
      | false => rfl
  have h2 := compGraph_crossEdges_disjoint G (pairShared G D d₁ d₂)
    (PairGraph.U12 (privNeigh G D d₁) (privNeigh G D d₂)) hdisjCU
  have h3 := compGraph_twoEdgesIn G (pairShared G D d₁ d₂)
  omega

/-- Bound 1: `pairEffRaw G D d₁ d₂ ≥ 4 * |C_{d₁, d₂}| + 4` for ALL distinct `d₁, d₂ ∈ D`. -/
theorem pairEffRaw_ge_four (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂) :
    pairEffRaw G D d₁ d₂ ≥ 4 * cardBool (pairShared G D d₁ d₂) + 4 := by
  rw [pairEffRaw_eq_compGraph G D hd₁ hd₂ hne]
  exact PairGraph.pair_eff_ge_four (pairHyp_of_umd G D hnoIso humd hd₁ hd₂ hne)

/-- Bound 2: `twoNonEdgesIn(A_{d₁}) + twoNonEdgesIn(A_{d₂}) + pairEffRaw ≥ 2(|A_{d₁}|+|A_{d₂}|) + 4|C_{d₁, d₂}|`. -/
theorem pairTotal_ge_two_sum (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂) :
    G.twoNonEdgesIn (privNeigh G D d₁) + G.twoNonEdgesIn (privNeigh G D d₂) +
      pairEffRaw G D d₁ d₂ ≥
    2 * (cardBool (privNeigh G D d₁) + cardBool (privNeigh G D d₂)) +
      4 * cardBool (pairShared G D d₁ d₂) := by
  have hp := pairHyp_of_umd G D hnoIso humd hd₁ hd₂ hne
  have htot := PairGraph.pair_total_ge_two_sum hp
  rw [PairGraph.twoEdgesIn_VAll_split hp] at htot
  rw [pairEffRaw_eq_compGraph G D hd₁ hd₂ hne, ← compGraph_twoEdgesIn G (privNeigh G D d₁),
      ← compGraph_twoEdgesIn G (privNeigh G D d₂)]
  omega

/-- Bound 3 (when `d₁, d₂ ∈ T`): `pairEffRaw ≥ 4 * |C_{d₁, d₂}| + 6`. -/
theorem pairEffRaw_ge_six_of_nonIso (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂)
    (ht₁ : nonIsoInD G D d₁ = true) (ht₂ : nonIsoInD G D d₂ = true) :
    pairEffRaw G D d₁ d₂ ≥ 4 * cardBool (pairShared G D d₁ d₂) + 6 := by
  rw [pairEffRaw_eq_compGraph G D hd₁ hd₂ hne]
  exact PairGraph.pair_eff_ge_six_of_bothNonIso
    (pairHyp_of_umd G D hnoIso humd hd₁ hd₂ hne)
    (bothNonIso_of_umd G D humd hd₁ hd₂ ht₁ ht₂)

/-- Bound 4 (when `d₁, d₂ ∈ T`): `twoNonEdgesIn(A_{d₁}) + twoNonEdgesIn(A_{d₂}) + pairEffRaw ≥ 2(|A_{d₁}|+|A_{d₂}|) + 4|C_{d₁, d₂}| + 2`. -/
theorem pairTotal_ge_plus_two_of_nonIso (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂)
    (ht₁ : nonIsoInD G D d₁ = true) (ht₂ : nonIsoInD G D d₂ = true) :
    G.twoNonEdgesIn (privNeigh G D d₁) + G.twoNonEdgesIn (privNeigh G D d₂) +
      pairEffRaw G D d₁ d₂ ≥
    2 * (cardBool (privNeigh G D d₁) + cardBool (privNeigh G D d₂)) +
      4 * cardBool (pairShared G D d₁ d₂) + 2 := by
  have hp := pairHyp_of_umd G D hnoIso humd hd₁ hd₂ hne
  have hbn := bothNonIso_of_umd G D humd hd₁ hd₂ ht₁ ht₂
  have htot := PairGraph.pair_total_ge_plus_two_of_bothNonIso hp hbn
  rw [PairGraph.twoEdgesIn_VAll_split hp] at htot
  rw [pairEffRaw_eq_compGraph G D hd₁ hd₂ hne, ← compGraph_twoEdgesIn G (privNeigh G D d₁),
      ← compGraph_twoEdgesIn G (privNeigh G D d₂)]
  omega

/-- Bound 5 (when `d₁, d₂ ∈ T`): `pairEffRaw ≥ 4 * |C_{d₁, d₂}| + 2 * max(|A_{d₁}|, |A_{d₂}|)`. -/
theorem pairEffRaw_ge_two_max_of_nonIso (G : SimpleGraph n) (D : Fin n → Bool)
    (hnoIso : G.noIsolated) (humd : G.isUniqueMinDomSet D)
    {d₁ d₂ : Fin n} (hd₁ : D d₁ = true) (hd₂ : D d₂ = true) (hne : d₁ ≠ d₂)
    (ht₁ : nonIsoInD G D d₁ = true) (ht₂ : nonIsoInD G D d₂ = true) :
    pairEffRaw G D d₁ d₂ ≥ 4 * cardBool (pairShared G D d₁ d₂) + 2 * cardBool (privNeigh G D d₁) ∧
    pairEffRaw G D d₁ d₂ ≥ 4 * cardBool (pairShared G D d₁ d₂) + 2 * cardBool (privNeigh G D d₂) := by
  have hp := pairHyp_of_umd G D hnoIso humd hd₁ hd₂ hne
  have hCU := PairGraph.crossEdges_C0_U12_ge_two_card hp
  have h1 := crossNonEdges_priv_ge_card_of_nonIso G D humd hd₂ ht₂ (d := d₁)
  have h2 := crossNonEdges_priv_ge_card_of_nonIso G D humd hd₁ ht₁ (d := d₂)
  rw [G.crossNonEdges_symm] at h2
  rw [pairEffRaw_eq_compGraph G D hd₁ hd₂ hne]
  have hcross : (compGraph G).crossEdges (privNeigh G D d₁) (privNeigh G D d₂) =
      G.crossNonEdges (privNeigh G D d₁) (privNeigh G D d₂) :=
    compGraph_crossEdges_disjoint G (privNeigh G D d₁) (privNeigh G D d₂)
      (fun v hv => privNeigh_disjoint G D hd₁ hd₂ hne v hv)
  omega

end PairBounds

end FischermannUMD
