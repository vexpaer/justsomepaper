/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Upper Bound on Modularity Edit Distance: Resolution of McDiarmid–Skerman Question 4

This file formalizes the complete affirmative resolution of Question 4 of
Colin McDiarmid and Fiona Skerman, *On graphs with modularity zero or near-zero*,
The Electronic Journal of Combinatorics 33(3) (2026), #P3.51 (arXiv:2311.06875).

## Main Results
- `twoPartMod_pos_iff`: Exact equivalence between positive Newman–Girvan modularity
  `twoPartMod G A > 0` for a bipartition `{A, Aᶜ}` and the integer inequality
  `vol G A * vol G Aᶜ > 2 * e(G) * cutEdges G A`.
- `posMod_of_zero_cut`: Any graph containing a bipartition `{A, Aᶜ}` with zero crossing
  edges and positive volume on each side has positive modularity.
- `delete_cut_edges_score`: Deleting `k` edges from the cut `E(A, Aᶜ)` updates
  `f(G, A) := vol(A) * vol(Aᶜ) - 2 * m * e(A, Aᶜ)` to `f(G, A) + k * (2 * e(A, Aᶜ) - k)`.
- `sum_cutEdges_balanced`, `sum_vol_mul_balanced`, `balanced_cut_double_count`:
  Exact integer double-counting identities over all `a`-element subsets `A ⊆ V`.
- `degree_sum_bound_at_most_one_leaf`: For `n ≥ 5` with no isolated vertices and at most
  one degree-1 vertex, `a * b * ∑ v, d(v) * (2*k - d(v)) > n * (n - 1) * k^2` where
  `b = n / 2`, `a = n - b`, `k = b + 1`.
- `pure_deletion_bound_at_most_one_leaf`: **Stronger Pure-Deletion Theorem** — every graph
  on `n ≥ 5` vertices with no isolated vertices and at most one degree-1 vertex (in particular
  every graph with minimum degree `≥ 2`) can be made to have positive modularity by
  **deleting** at most `n / 2 + 1` edges.
- `twoK2_posMod`, `modularity_edit_bound_four`, `two_leaves_edit_bound`: Base case `n = 4`
  and the `≥ 2` degree-1 vertices case.
- `mcDiarmid_skerman_question_4`: **Resolution of Question 4** — every simple graph `G` on
  `n ≥ 4` vertices can be transformed into a graph `H` with positive modularity `q*(H) > 0`
  by editing (adding or deleting) at most `n / 2 + 1` edges.
-/

open SimpleGraph Finset BigOperators

namespace ModularityEditDistance

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges in a finite simple graph `G`. -/
def numEdges (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

/-- Volume of a vertex subset `A ⊆ V`: sum of degrees of vertices in `A`. -/
def vol (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  ∑ v ∈ A, G.degree v

/-- Number of edges of `G` with both endpoints in `A`. -/
def internalEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ A)).card

/-- Number of crossing edges between `A` and `Aᶜ`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))).card

/-- Newman–Girvan modularity `q_{A, Aᶜ}(G)` of a 2-part partition `{A, Aᶜ}` in `ℚ`. -/
def twoPartMod (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℚ :=
  let m : ℚ := numEdges G
  if m = 0 then 0
  else
    ((internalEdges G A + internalEdges G Aᶜ : ℕ) : ℚ) / m -
    (((vol G A : ℚ) ^ 2 + (vol G Aᶜ : ℚ) ^ 2) / (4 * m ^ 2))

/-- A graph `G` has positive 2-partition modularity (hence `q*(G) > 0`). -/
def HasPosMod (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ A : Finset V, twoPartMod G A > 0

/-- Edge edit distance between two simple graphs on the same vertex set `V`. -/
def editDist (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : ℕ :=
  (symmDiff G.edgeFinset H.edgeFinset).card

end Definitions

section ModularityEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma vol_add_vol_compl (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    vol G A + vol G Aᶜ = 2 * numEdges G := by
  unfold vol numEdges
  rw [Finset.sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges]

/-- Partition of `G.edgeFinset` into internal edges of `A`, internal edges of `Aᶜ`,
and crossing edges between `A` and `Aᶜ`. -/
lemma edge_partition_card (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    internalEdges G A + internalEdges G Aᶜ + cutEdges G A = numEdges G := by
  unfold internalEdges cutEdges numEdges
  set E := G.edgeFinset
  set E1 := E.filter (fun e => ∀ v ∈ e, v ∈ A)
  set E2 := E.filter (fun e => ∀ v ∈ e, v ∈ Aᶜ)
  set E3 := E.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E1, E2, Finset.mem_filter, Finset.mem_compl] at he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      exact he2.2 u (by simp) (he1.2 u (by simp))
  have h13 : Disjoint E1 E3 := by
    rw [Finset.disjoint_left]
    intro e he1 he3
    simp only [E1, E3, Finset.mem_filter] at he1 he3
    obtain ⟨v, hv, hvA⟩ := he3.2.2
    exact hvA (he1.2 v hv)
  have h23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]
    intro e he2 he3
    simp only [E2, E3, Finset.mem_filter, Finset.mem_compl] at he2 he3
    obtain ⟨u, hu, huA⟩ := he3.2.1
    exact he2.2 u hu huA
  have hunion : (E1 ∪ E2) ∪ E3 = E := by
    ext e
    simp only [Finset.mem_union, E1, E2, E3, Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro he
      by_cases h1 : ∀ v ∈ e, v ∈ A
      · left; left; exact ⟨he, h1⟩
      · by_cases h2 : ∀ v ∈ e, v ∉ A
        · left; right; exact ⟨he, h2⟩
        · right
          push Not at h1 h2
          exact ⟨he, h2, h1⟩
  rw [← Finset.card_union_of_disjoint h12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      hunion]

/-- Exact integer characterization of `twoPartMod G A > 0`. -/
theorem twoPartMod_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    twoPartMod G A > 0 ↔
      (vol G A : ℤ) * (vol G Aᶜ : ℤ) > 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) := by
  have hvol := vol_add_vol_compl G A
  have hedge := edge_partition_card G A
  by_cases hm : numEdges G = 0
  · have hvolA : vol G A = 0 := by omega
    have hvolAc : vol G Aᶜ = 0 := by omega
    have hcut : cutEdges G A = 0 := by omega
    simp [twoPartMod, hm, hvolA, hvolAc, hcut]
  · have hm_pos : (0 : ℚ) < (numEdges G : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hm_ne : (numEdges G : ℚ) ≠ 0 := ne_of_gt hm_pos
    unfold twoPartMod
    simp only [hm_ne, ↓reduceIte]
    have h4m2 : (0 : ℚ) < 4 * (numEdges G : ℚ) ^ 2 := by positivity
    have hident :
        ((internalEdges G A + internalEdges G Aᶜ : ℕ) : ℚ) / (numEdges G : ℚ) -
        (((vol G A : ℚ) ^ 2 + (vol G Aᶜ : ℚ) ^ 2) / (4 * (numEdges G : ℚ) ^ 2)) =
        (2 * (vol G A : ℚ) * (vol G Aᶜ : ℚ) - 4 * (numEdges G : ℚ) * (cutEdges G A : ℚ)) /
          (4 * (numEdges G : ℚ) ^ 2) := by
      have hvq : (vol G A : ℚ) + (vol G Aᶜ : ℚ) = 2 * (numEdges G : ℚ) := by exact_mod_cast hvol
      have heq : ((internalEdges G A + internalEdges G Aᶜ : ℕ) : ℚ) + (cutEdges G A : ℚ) =
          (numEdges G : ℚ) := by exact_mod_cast hedge
      field_simp [hm_ne]
      nlinarith
    rw [hident, gt_iff_lt, div_pos_iff_of_pos_right h4m2]
    constructor
    · intro h
      have hq : 2 * (numEdges G : ℚ) * (cutEdges G A : ℚ) < (vol G A : ℚ) * (vol G Aᶜ : ℚ) := by
        linarith
      exact_mod_cast hq
    · intro h
      have hq : 2 * (numEdges G : ℚ) * (cutEdges G A : ℚ) < (vol G A : ℚ) * (vol G Aᶜ : ℚ) := by
        exact_mod_cast h
      linarith

/-- If `cutEdges G A = 0` and both `A` and `Aᶜ` have positive volume, then `G` has
positive modularity. -/
theorem posMod_of_zero_cut (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hcut : cutEdges G A = 0) (hA : 0 < vol G A) (hAc : 0 < vol G Aᶜ) :
    HasPosMod G := by
  refine ⟨A, (twoPartMod_pos_iff G A).mpr ?_⟩
  rw [hcut]
  simp only [Nat.cast_zero, mul_zero, gt_iff_lt]
  positivity

/-- Crossing edges equal `∑ v ∈ A, (G.neighborFinset v \ A).card`. -/
lemma cutEdges_eq_sum_deg (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutEdges G A = ∑ v ∈ A, (G.neighborFinset v \ A).card := by
  unfold cutEdges
  set C := G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))
  set P := A.sigma (fun u => G.neighborFinset u \ A)
  have hcard : P.card = C.card := by
    apply Finset.card_bij (fun p _ => s(p.1, p.2))
    · intro p hp
      simp only [P, Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hp
      simp only [C, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hp.2.1, ⟨p.1, by simp, hp.1⟩, ⟨p.2, by simp, hp.2.2⟩⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [P, Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hp1 hp2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sigma.ext h1 (by simp [h2])
      · exact absurd (h1 ▸ hp1.1) hp2.2.2
    · intro e he
      simp only [C, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he.2.1 with ⟨u, hu, huA⟩
        rcases he.2.2 with ⟨v, hv, hvA⟩
        simp only [Sym2.mem_iff] at hu hv
        by_cases haA : a ∈ A
        · have hbA : b ∉ A := by
            rcases hv with rfl | rfl
            · exact absurd haA hvA
            · exact hvA
          refine ⟨⟨a, b⟩, ?_, rfl⟩
          simp only [P, Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
          exact ⟨haA, he.1, hbA⟩
        · have hbA : b ∈ A := by
            rcases hu with rfl | rfl
            · exact absurd huA haA
            · exact huA
          refine ⟨⟨b, a⟩, ?_, Sym2.eq_swap⟩
          simp only [P, Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
          exact ⟨hbA, G.adj_symm he.1, haA⟩
  rw [← hcard, Finset.card_sigma]

lemma cutEdges_compl (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutEdges G Aᶜ = cutEdges G A := by
  unfold cutEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_compl]
  tauto

/-- If `internalEdges G A = 0`, then `cutEdges G A = vol G A`. -/
lemma cutEdges_eq_vol_of_no_internal (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hint : internalEdges G A = 0) :
    cutEdges G A = vol G A := by
  rw [cutEdges_eq_sum_deg, vol]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  constructor
  · exact fun h => h.1
  · intro hadj
    refine ⟨hadj, fun hw => ?_⟩
    have hmem : s(v, w) ∈ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A) := by
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨hadj, fun x hx => ?_⟩
      simp only [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpos : 0 < internalEdges G A := Finset.card_pos.mpr ⟨s(v, w), hmem⟩
    omega

end ModularityEquivalence

section DeletionUpdate

variable {V : Type*}

/-- Graph obtained by deleting an edge set `F` from `G`. -/
def deleteEdgesGraph (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∉ F
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance instDecidableRelDeleteEdges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) : DecidableRel (deleteEdgesGraph G F).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ∉ F))

lemma deleteEdgesGraph_le (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    deleteEdgesGraph G F ≤ G := fun _ _ h => h.1

variable [Fintype V] [DecidableEq V]

lemma deleteEdgesGraph_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) :
    (deleteEdgesGraph G F).edgeFinset = G.edgeFinset \ F := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    rfl

lemma editDist_deleteEdgesGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    editDist G (deleteEdgesGraph G F) = F.card := by
  unfold editDist
  rw [deleteEdgesGraph_edgeFinset]
  have h : symmDiff G.edgeFinset (G.edgeFinset \ F) = F := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨he, hnot⟩ | ⟨⟨he, _⟩, hnot⟩)
      · by_contra hne; exact hnot ⟨he, hne⟩
      · exact absurd he hnot
    · intro he
      left
      exact ⟨hF he, fun h => h.2 he⟩
  rw [h]

/-- Exact update of `vol(A) * vol(Aᶜ) - 2 * m * cutEdges(A)` when deleting `F ⊆ E(A, Aᶜ)`. -/
theorem delete_cut_edges_score (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (F : Finset (Sym2 V))
    (hF : F ⊆ G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))) :
    let H := deleteEdgesGraph G F
    let k : ℤ := F.card
    (vol H A : ℤ) * (vol H Aᶜ : ℤ) - 2 * (numEdges H : ℤ) * (cutEdges H A : ℤ) =
      (vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
        k * (2 * (cutEdges G A : ℤ) - k) := by
  set H := deleteEdgesGraph G F
  have hHE : H.edgeFinset = G.edgeFinset \ F := deleteEdgesGraph_edgeFinset G F
  have hF_sub : F ⊆ G.edgeFinset := hF.trans (Finset.filter_subset _ _)
  have hmH : numEdges H + F.card = numEdges G := by
    unfold numEdges
    rw [hHE]
    exact Finset.card_sdiff_add_card_eq_card hF_sub
  have hcutH : cutEdges H A + F.card = cutEdges G A := by
    unfold cutEdges
    have hEq : H.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A)) =
        G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A)) \ F := by
      ext e
      rw [Finset.mem_filter, hHE, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hEq]
    exact Finset.card_sdiff_add_card_eq_card hF
  have hvol_diff : ∀ X : Finset V,
      (∀ e ∈ F, (∃ u ∈ e, u ∈ X) ∧ (∃ v ∈ e, v ∉ X)) →
      vol H X + F.card = vol G X := by
    intro X hFX
    have hH : vol H X = ∑ v ∈ X, (H.neighborFinset v ∩ X).card + cutEdges H X := by
      rw [cutEdges_eq_sum_deg, vol, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [← H.card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
    have hG : vol G X = ∑ v ∈ X, (G.neighborFinset v ∩ X).card + cutEdges G X := by
      rw [cutEdges_eq_sum_deg, vol, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [← G.card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
    have hinter : ∀ v ∈ X, H.neighborFinset v ∩ X = G.neighborFinset v ∩ X := by
      intro v hv
      ext w
      rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          SimpleGraph.mem_neighborFinset]
      change (G.Adj v w ∧ s(v, w) ∉ F) ∧ w ∈ X ↔ G.Adj v w ∧ w ∈ X
      constructor
      · rintro ⟨⟨hadj, _⟩, hw⟩; exact ⟨hadj, hw⟩
      · rintro ⟨hadj, hw⟩
        refine ⟨⟨hadj, fun hmem => ?_⟩, hw⟩
        obtain ⟨z, hz, hzX⟩ := (hFX s(v, w) hmem).2
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hzX hv
        · exact hzX hw
    have hcutX : cutEdges H X + F.card = cutEdges G X := by
      unfold cutEdges
      have hEq : H.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ X) ∧ (∃ v ∈ e, v ∉ X)) =
          G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ X) ∧ (∃ v ∈ e, v ∉ X)) \ F := by
        ext e
        rw [Finset.mem_filter, hHE, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      rw [hEq]
      apply Finset.card_sdiff_add_card_eq_card
      intro e he
      rw [Finset.mem_filter]
      exact ⟨hF_sub he, hFX e he⟩
    rw [hH, hG, Finset.sum_congr rfl (fun v hv => by rw [hinter v hv])]
    omega
  have hvolA : vol H A + F.card = vol G A :=
    hvol_diff A (fun e he => (Finset.mem_filter.mp (hF he)).2)
  have hvolAc : vol H Aᶜ + F.card = vol G Aᶜ := by
    apply hvol_diff Aᶜ
    intro e he
    have h := (Finset.mem_filter.mp (hF he)).2
    simp only [Finset.mem_compl, not_not]
    exact ⟨h.2, h.1⟩
  have hsumG := vol_add_vol_compl G A
  have hv1 : (vol H A : ℤ) = (vol G A : ℤ) - (F.card : ℤ) := by omega
  have hv2 : (vol H Aᶜ : ℤ) = (vol G Aᶜ : ℤ) - (F.card : ℤ) := by omega
  have hm1 : (numEdges H : ℤ) = (numEdges G : ℤ) - (F.card : ℤ) := by omega
  have hc1 : (cutEdges H A : ℤ) = (cutEdges G A : ℤ) - (F.card : ℤ) := by omega
  have hs1 : (vol G A : ℤ) + (vol G Aᶜ : ℤ) = 2 * (numEdges G : ℤ) := by omega
  dsimp only
  rw [hv1, hv2, hm1, hc1]
  nlinarith

end DeletionUpdate

section DoubleCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of `a`-element subsets `A ⊆ V` containing `u` and not containing `v` (for `u ≠ v`). -/
lemma card_powersetCard_mem_notMem {u v : V} (huv : u ≠ v) (a : ℕ) (ha : 1 ≤ a) :
    ((Finset.univ : Finset V).powersetCard a |>.filter (fun A => u ∈ A ∧ v ∉ A)).card =
      Nat.choose (Fintype.card V - 2) (a - 1) := by
  set S := (Finset.univ : Finset V).powersetCard a |>.filter (fun A => u ∈ A ∧ v ∉ A)
  set T := ((Finset.univ : Finset V).erase u |>.erase v).powersetCard (a - 1)
  have hbij : S.card = T.card := by
    apply Finset.card_bij (fun A _ => A.erase u)
    · intro A hA
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard] at hA
      simp only [T, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase]
      refine ⟨fun x hx => ?_, ?_⟩
      · exact ⟨fun hxv => hA.2.2 (hxv ▸ hx.2), hx.1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hA.2.1, hA.1.2]
    · intro A1 hA1 A2 hA2 heq
      simp only [S, Finset.mem_filter] at hA1 hA2
      have h1 := Finset.insert_erase hA1.2.1
      have h2 := Finset.insert_erase hA2.2.1
      rw [← h1, ← h2, heq]
    · intro B hB
      simp only [T, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase] at hB
      have huB : u ∉ B := fun hu => (hB.1 hu).2.1 rfl
      have hvB : v ∉ B := fun hv => (hB.1 hv).1 rfl
      refine ⟨insert u B, ?_, Finset.erase_insert huB⟩
      simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_insert]
      refine ⟨⟨fun _ _ => Finset.mem_univ _, ?_⟩, Or.inl trivial, fun h => ?_⟩
      · rw [Finset.card_insert_of_notMem huB, hB.2]; omega
      · rcases h with h | h
        · exact huv h.symm
        · exact hvB h
  rw [hbij, Finset.card_powersetCard]
  have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
  rfl

/-- Exact double-counting identity for crossing edges over all `a`-element subsets. -/
theorem sum_cutEdges_balanced (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) (ha : 1 ≤ a) :
    ∑ A ∈ (Finset.univ : Finset V).powersetCard a, cutEdges G A =
      Nat.choose (Fintype.card V - 2) (a - 1) * (2 * numEdges G) := by
  have h1 : ∀ A, cutEdges G A =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, if u ∈ A ∧ v ∉ A then 1 else 0 := by
    intro A
    rw [cutEdges_eq_sum_deg]
    have hsplit : ∑ u : V, ∑ v ∈ G.neighborFinset u, (if u ∈ A ∧ v ∉ A then 1 else 0) =
        ∑ u ∈ A, ∑ v ∈ G.neighborFinset u, (if v ∉ A then 1 else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v _
        simp [hu]
      · intro u _ hu
        apply Finset.sum_eq_zero
        intro v _
        simp [hu]
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [Finset.mem_sdiff]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ u : V,
      ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
        ∑ v ∈ G.neighborFinset u, (if u ∈ A ∧ v ∉ A then 1 else 0) =
      Nat.choose (Fintype.card V - 2) (a - 1) * G.degree u := by
    intro u
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ G.neighborFinset u,
        ∑ A ∈ (Finset.univ : Finset V).powersetCard a, (if u ∈ A ∧ v ∉ A then 1 else 0) =
        Nat.choose (Fintype.card V - 2) (a - 1) := by
      intro v hv
      have huv : u ≠ v := G.ne_of_adj ((G.mem_neighborFinset u v).mp hv)
      rw [Finset.sum_boole, Nat.cast_id, card_powersetCard_mem_notMem huv a ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree,
        smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun u _ => hinner u), ← Finset.mul_sum,
      G.sum_degrees_eq_twice_card_edges]
  rfl

/-- Exact double-counting identity for `vol(A) * vol(Aᶜ)` over all `a`-element subsets. -/
theorem sum_vol_mul_balanced (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) (ha : 1 ≤ a) :
    ∑ A ∈ (Finset.univ : Finset V).powersetCard a, (vol G A * vol G Aᶜ : ℤ) =
      (Nat.choose (Fintype.card V - 2) (a - 1) : ℤ) *
        (4 * (numEdges G : ℤ) ^ 2 - ∑ v : V, (G.degree v : ℤ) ^ 2) := by
  have h1 : ∀ A : Finset V, (vol G A * vol G Aᶜ : ℤ) =
      ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∉ A then (G.degree u : ℤ) * (G.degree v : ℤ) else 0 := by
    intro A
    unfold vol
    push_cast
    rw [Finset.sum_mul_sum]
    have hL : ∑ u ∈ A, ∑ v ∈ Aᶜ, (G.degree u : ℤ) * (G.degree v : ℤ) =
        ∑ u : V, ∑ v : V, if u ∈ A ∧ v ∉ A then (G.degree u : ℤ) * (G.degree v : ℤ) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · apply Finset.sum_congr rfl
        intro u hu
        rw [← Finset.sum_subset (Finset.subset_univ Aᶜ)]
        · apply Finset.sum_congr rfl
          intro v hv
          simp [hu, Finset.mem_compl.mp hv]
        · intro v _ hv
          simp only [Finset.mem_compl, not_not] at hv
          simp [hv]
      · intro u _ hu
        apply Finset.sum_eq_zero
        intro v _
        simp [hu]
    exact hL
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ u : V,
      ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
        ∑ v : V, (if u ∈ A ∧ v ∉ A then (G.degree u : ℤ) * (G.degree v : ℤ) else 0) =
      (Nat.choose (Fintype.card V - 2) (a - 1) : ℤ) *
        ∑ v : V, if u ≠ v then (G.degree u : ℤ) * (G.degree v : ℤ) else 0 := by
    intro u
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases huv : u = v
    · subst huv
      simp
    · rw [if_pos huv, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          card_powersetCard_mem_notMem huv a ha, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun u _ => hinner u), ← Finset.mul_sum]
  congr 1
  have hdiag : ∑ u : V, ∑ v : V, (if u ≠ v then (G.degree u : ℤ) * (G.degree v : ℤ) else 0) +
      ∑ v : V, (G.degree v : ℤ) ^ 2 =
      (∑ u : V, (G.degree u : ℤ)) * (∑ v : V, (G.degree v : ℤ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ (fun v => (G.degree u : ℤ) * (G.degree v : ℤ)) (Finset.mem_univ u)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro v hv
      rw [if_pos (Finset.ne_of_mem_erase hv).symm]
  have hsum : ∑ u : V, (G.degree u : ℤ) = 2 * (numEdges G : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum] at hdiag
  linarith

/-- Binomial identity: `a * (n - a) * C(n, a) = n * (n - 1) * C(n - 2, a - 1)`. -/
lemma choose_balanced_identity (n a : ℕ) (ha1 : 1 ≤ a) (han : a + 1 ≤ n) :
    a * (n - a) * Nat.choose n a = n * (n - 1) * Nat.choose (n - 2) (a - 1) := by
  have h1 : a * Nat.choose n a = n * Nat.choose (n - 1) (a - 1) := by
    have := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
    have hn : n - 1 + 1 = n := by omega
    have ha : a - 1 + 1 = a := by omega
    rw [hn, ha] at this
    linarith
  have h2 : (n - a) * Nat.choose (n - 1) (a - 1) = (n - 1) * Nat.choose (n - 2) (a - 1) := by
    have hsym1 : Nat.choose (n - 1) (a - 1) = Nat.choose (n - 1) (n - a) := by
      rw [← Nat.choose_symm (by omega : a - 1 ≤ n - 1)]
      congr 1; omega
    have hsym2 : Nat.choose (n - 2) (a - 1) = Nat.choose (n - 2) (n - a - 1) := by
      rw [← Nat.choose_symm (by omega : a - 1 ≤ n - 2)]
      congr 1; omega
    rw [hsym1, hsym2]
    have := Nat.add_one_mul_choose_eq (n - 2) (n - a - 1)
    have hn2 : n - 2 + 1 = n - 1 := by omega
    have hna : n - a - 1 + 1 = n - a := by omega
    rw [hn2, hna] at this
    linarith
  calc a * (n - a) * Nat.choose n a
      = (n - a) * (a * Nat.choose n a) := by ring
    _ = (n - a) * (n * Nat.choose (n - 1) (a - 1)) := by rw [h1]
    _ = n * ((n - a) * Nat.choose (n - 1) (a - 1)) := by ring
    _ = n * ((n - 1) * Nat.choose (n - 2) (a - 1)) := by rw [h2]
    _ = n * (n - 1) * Nat.choose (n - 2) (a - 1) := by ring

/-- Master double-counting identity over all `a`-element subsets `A ⊆ V`. -/
theorem balanced_cut_double_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (a k : ℕ) (ha1 : 1 ≤ a) (han : a + 1 ≤ Fintype.card V) :
    let n := Fintype.card V
    let b := n - a
    (a : ℤ) * (b : ℤ) * ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
        ((vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
          (k : ℤ) * (2 * (cutEdges G A : ℤ) - (k : ℤ))) =
      (Nat.choose (n - 2) (a - 1) : ℤ) *
        ((a : ℤ) * (b : ℤ) * ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) -
          (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (k : ℤ) ^ 2) := by
  set n := Fintype.card V
  set b := n - a
  have hsum_cut : ∑ A ∈ (Finset.univ : Finset V).powersetCard a, (cutEdges G A : ℤ) =
      (Nat.choose (n - 2) (a - 1) : ℤ) * (2 * (numEdges G : ℤ)) := by
    exact_mod_cast sum_cutEdges_balanced G a ha1
  have hsum_vol := sum_vol_mul_balanced G a ha1
  have hsum_deg : ∑ v : V, (G.degree v : ℤ) = 2 * (numEdges G : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdeg_quad : ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) =
      4 * (k : ℤ) * (numEdges G : ℤ) - ∑ v : V, (G.degree v : ℤ) ^ 2 := by
    have hsplit : ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) =
        2 * (k : ℤ) * ∑ v : V, (G.degree v : ℤ) - ∑ v : V, (G.degree v : ℤ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _; ring
    rw [hsplit, hsum_deg]; ring
  have hcard : ((Finset.univ : Finset V).powersetCard a).card = Nat.choose n a := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hchoose : (a : ℤ) * (b : ℤ) * (Nat.choose n a : ℤ) =
      (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (Nat.choose (n - 2) (a - 1) : ℤ) := by
    have := choose_balanced_identity n a ha1 han
    exact_mod_cast this
  have hexp : ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
      ((vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
        (k : ℤ) * (2 * (cutEdges G A : ℤ) - (k : ℤ))) =
      (∑ A ∈ (Finset.univ : Finset V).powersetCard a, (vol G A : ℤ) * (vol G Aᶜ : ℤ)) -
      2 * (numEdges G : ℤ) * (∑ A ∈ (Finset.univ : Finset V).powersetCard a, (cutEdges G A : ℤ)) +
      2 * (k : ℤ) * (∑ A ∈ (Finset.univ : Finset V).powersetCard a, (cutEdges G A : ℤ)) -
      (Nat.choose n a : ℤ) * (k : ℤ) ^ 2 := by
    have hconst : ∑ _A ∈ (Finset.univ : Finset V).powersetCard a, ((k : ℤ) ^ 2) =
        (Nat.choose n a : ℤ) * (k : ℤ) ^ 2 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [← hconst, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _; ring
  rw [hexp, hsum_vol, hsum_cut, hdeg_quad]
  calc (a : ℤ) * (b : ℤ) *
        ((Nat.choose (n - 2) (a - 1) : ℤ) * (4 * (numEdges G : ℤ) ^ 2 - ∑ v : V, (G.degree v : ℤ) ^ 2) -
          2 * (numEdges G : ℤ) * ((Nat.choose (n - 2) (a - 1) : ℤ) * (2 * (numEdges G : ℤ))) +
          2 * (k : ℤ) * ((Nat.choose (n - 2) (a - 1) : ℤ) * (2 * (numEdges G : ℤ))) -
          (Nat.choose n a : ℤ) * (k : ℤ) ^ 2)
      = (Nat.choose (n - 2) (a - 1) : ℤ) *
          ((a : ℤ) * (b : ℤ) * (4 * (k : ℤ) * (numEdges G : ℤ) - ∑ v : V, (G.degree v : ℤ) ^ 2)) -
        ((a : ℤ) * (b : ℤ) * (Nat.choose n a : ℤ)) * (k : ℤ) ^ 2 := by ring
    _ = (Nat.choose (n - 2) (a - 1) : ℤ) *
          ((a : ℤ) * (b : ℤ) * (4 * (k : ℤ) * (numEdges G : ℤ) - ∑ v : V, (G.degree v : ℤ) ^ 2)) -
        ((n : ℤ) * ((n - 1 : ℕ) : ℤ) * (Nat.choose (n - 2) (a - 1) : ℤ)) * (k : ℤ) ^ 2 := by rw [hchoose]
    _ = (Nat.choose (n - 2) (a - 1) : ℤ) *
          ((a : ℤ) * (b : ℤ) * (4 * (k : ℤ) * (numEdges G : ℤ) - ∑ v : V, (G.degree v : ℤ) ^ 2) -
            (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (k : ℤ) ^ 2) := by ring

end DoubleCounting

section PureDeletionTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Concave parabola lower bound: for `2 ≤ d ≤ n - 1` and `k = n / 2 + 1`, `d * (2k - d) ≥ 4 * (n / 2)`. -/
lemma degree_quad_ge_four_b (n d : ℕ) (hn : 5 ≤ n) (hd2 : 2 ≤ d) (hdn : d ≤ n - 1) :
    (d : ℤ) * (2 * ((n / 2 + 1 : ℕ) : ℤ) - (d : ℤ)) ≥ 4 * ((n / 2 : ℕ) : ℤ) := by
  set b := n / 2
  have hb : 2 ≤ b := by omega
  have hdn' : d ≤ 2 * b := by omega
  have hd_ge : (2 : ℤ) ≤ (d : ℤ) := by omega
  have hd_le : (d : ℤ) ≤ 2 * (b : ℤ) := by omega
  have hk : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by omega
  rw [hk]
  have hprod : ((d : ℤ) - 2) * (2 * (b : ℤ) - (d : ℤ)) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Key degree-sum inequality for `n ≥ 5` with no isolated vertices and at most one degree-1 vertex. -/
theorem degree_sum_bound_at_most_one_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 5 ≤ Fintype.card V)
    (hno_iso : ∀ v : V, 1 ≤ G.degree v)
    (hle1 : (Finset.univ.filter (fun v : V => G.degree v = 1)).card ≤ 1) :
    let n := Fintype.card V
    let b := n / 2
    let a := n - b
    let k := b + 1
    (a : ℤ) * (b : ℤ) * ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) >
      (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (k : ℤ) ^ 2 := by
  set n := Fintype.card V
  set b := n / 2
  set a := n - b
  set k := b + 1
  set L := Finset.univ.filter (fun v : V => G.degree v = 1)
  have hbound : ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) ≥
      (2 * (b : ℤ) + 1) + ((n - 1 : ℕ) : ℤ) * (4 * (b : ℤ)) := by
    have hsplit : ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) =
        ∑ v ∈ L, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) +
        ∑ v ∈ Lᶜ, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) :=
      (Finset.sum_add_sum_compl L _).symm
    rw [hsplit]
    have hL : ∑ v ∈ L, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) =
        (L.card : ℤ) * (2 * (b : ℤ) + 1) := by
      have hterm : ∀ v ∈ L, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) =
          2 * (b : ℤ) + 1 := by
        intro v hv
        have hd : G.degree v = 1 := (Finset.mem_filter.mp hv).2
        rw [hd]; simp [k]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hLc : ∑ v ∈ Lᶜ, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) ≥
        (Lᶜ.card : ℤ) * (4 * (b : ℤ)) := by
      calc ∑ v ∈ Lᶜ, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ))
          ≥ ∑ _v ∈ Lᶜ, (4 * (b : ℤ)) := by
            apply Finset.sum_le_sum
            intro v hv
            have hne1 : G.degree v ≠ 1 := by
              intro h; exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
            have hd2 : 2 ≤ G.degree v := by have := hno_iso v; omega
            have hdn : G.degree v ≤ n - 1 := by
              have := G.degree_lt_card_verts v; omega
            exact degree_quad_ge_four_b n (G.degree v) hn hd2 hdn
        _ = (Lᶜ.card : ℤ) * (4 * (b : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_compl : L.card + Lᶜ.card = n := Finset.card_add_card_compl L
    have hL_z : (L.card : ℤ) ≤ 1 := by omega
    have hLc_z : (Lᶜ.card : ℤ) = (n : ℤ) - (L.card : ℤ) := by omega
    have hn1_z : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hb_z : (2 : ℤ) ≤ (b : ℤ) := by omega
    rw [hL]
    nlinarith
  have hab_pos : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by
    have : 2 ≤ a := by omega
    have : 2 ≤ b := by omega
    positivity
  have hstep : (a : ℤ) * (b : ℤ) * ((2 * (b : ℤ) + 1) + ((n - 1 : ℕ) : ℤ) * (4 * (b : ℤ))) >
      (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (k : ℤ) ^ 2 := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by omega
      have hn1_eq : ((n - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have ha_z : (a : ℤ) = (m : ℤ) := by omega
      have hb_z : (b : ℤ) = (m : ℤ) := by omega
      have hk_z : (k : ℤ) = (m : ℤ) + 1 := by omega
      have hm_z : (3 : ℤ) ≤ (m : ℤ) := by omega
      rw [hn_eq, hn1_eq, ha_z, hb_z, hk_z]
      have hdiff : (m : ℤ) * (m : ℤ) * (2 * (m : ℤ) + 1 + (2 * (m : ℤ) - 1) * (4 * (m : ℤ))) -
          2 * (m : ℤ) * (2 * (m : ℤ) - 1) * ((m : ℤ) + 1) ^ 2 =
          (m : ℤ) * (4 * (m : ℤ) ^ 2 * ((m : ℤ) - 2) + (m : ℤ) + 2) := by ring
      have hpos : (m : ℤ) * (4 * (m : ℤ) ^ 2 * ((m : ℤ) - 2) + (m : ℤ) + 2) > 0 := by
        have h1 : 4 * (m : ℤ) ^ 2 * ((m : ℤ) - 2) > 0 := by nlinarith
        nlinarith
      linarith
    · have hn_eq : (n : ℤ) = 2 * (m : ℤ) + 1 := by omega
      have hn1_eq : ((n - 1 : ℕ) : ℤ) = 2 * (m : ℤ) := by omega
      have ha_z : (a : ℤ) = (m : ℤ) + 1 := by omega
      have hb_z : (b : ℤ) = (m : ℤ) := by omega
      have hk_z : (k : ℤ) = (m : ℤ) + 1 := by omega
      have hm_z : (2 : ℤ) ≤ (m : ℤ) := by omega
      rw [hn_eq, hn1_eq, ha_z, hb_z, hk_z]
      have hdiff : ((m : ℤ) + 1) * (m : ℤ) * (2 * (m : ℤ) + 1 + 2 * (m : ℤ) * (4 * (m : ℤ))) -
          (2 * (m : ℤ) + 1) * (2 * (m : ℤ)) * ((m : ℤ) + 1) ^ 2 =
          (m : ℤ) * ((m : ℤ) + 1) * (4 * (m : ℤ) * ((m : ℤ) - 1) - 1) := by ring
      have hpos : (m : ℤ) * ((m : ℤ) + 1) * (4 * (m : ℤ) * ((m : ℤ) - 1) - 1) > 0 := by
        have h1 : 4 * (m : ℤ) * ((m : ℤ) - 1) - 1 > 0 := by nlinarith
        have h2 : (m : ℤ) * ((m : ℤ) + 1) > 0 := by nlinarith
        exact mul_pos h2 h1
      linarith
  nlinarith

/-- **Stronger Pure-Deletion Theorem**:
Every simple graph `G` on `n ≥ 5` vertices with no isolated vertices and at most one
degree-1 vertex (in particular, every graph with minimum degree `≥ 2`) can be transformed
into a spanning subgraph `H ≤ G` with positive modularity by deleting at most `n / 2 + 1` edges. -/
theorem pure_deletion_bound_at_most_one_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 5 ≤ Fintype.card V)
    (hno_iso : ∀ v : V, 1 ≤ G.degree v)
    (hle1 : (Finset.univ.filter (fun v : V => G.degree v = 1)).card ≤ 1) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ HasPosMod H ∧ editDist G H ≤ Fintype.card V / 2 + 1 := by
  set n := Fintype.card V
  set b := n / 2
  set a := n - b
  set k := b + 1
  have ha1 : 1 ≤ a := by omega
  have han : a + 1 ≤ n := by omega
  have hb_eq : n - a = b := by omega
  have hchoose_pos : 0 < Nat.choose (n - 2) (a - 1) := Nat.choose_pos (by omega)
  have hdeg_pos := degree_sum_bound_at_most_one_leaf G hn hno_iso hle1
  have hdc := balanced_cut_double_count G a k ha1 han
  dsimp only at hdeg_pos hdc
  rw [hb_eq] at hdc
  have hsum_pos : 0 < ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
      ((vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
        (k : ℤ) * (2 * (cutEdges G A : ℤ) - (k : ℤ))) := by
    have hab_pos : (0 : ℤ) < (a : ℤ) * (b : ℤ) := by
      have : 2 ≤ a := by omega
      have : 2 ≤ b := by omega
      positivity
    have hrhs_pos : (0 : ℤ) < (Nat.choose (n - 2) (a - 1) : ℤ) *
        ((a : ℤ) * (b : ℤ) * ∑ v : V, (G.degree v : ℤ) * (2 * (k : ℤ) - (G.degree v : ℤ)) -
          (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (k : ℤ) ^ 2) := by
      apply mul_pos
      · exact_mod_cast hchoose_pos
      · linarith
    have hmul_pos : 0 < (a : ℤ) * (b : ℤ) * ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
        ((vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
          (k : ℤ) * (2 * (cutEdges G A : ℤ) - (k : ℤ))) := by
      rw [hdc]; exact hrhs_pos
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hab_pos)
  have hex : ∃ A ∈ (Finset.univ : Finset V).powersetCard a,
      0 < (vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
        (k : ℤ) * (2 * (cutEdges G A : ℤ) - (k : ℤ)) := by
    by_contra hall
    push Not at hall
    have hle : ∑ A ∈ (Finset.univ : Finset V).powersetCard a,
        ((vol G A : ℤ) * (vol G Aᶜ : ℤ) - 2 * (numEdges G : ℤ) * (cutEdges G A : ℤ) +
          (k : ℤ) * (2 * (cutEdges G A : ℤ) - (k : ℤ))) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  obtain ⟨A, hA_mem, hA_pos⟩ := hex
  have hA_card : A.card = a := (Finset.mem_powersetCard.mp hA_mem).2
  have hAc_card : Aᶜ.card = b := by
    have := Finset.card_add_card_compl A
    rw [hA_card] at this
    omega
  set C := G.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A))
  by_cases hcut_ge : k ≤ C.card
  · -- Subcase 1: `cutEdges G A ≥ k`; delete any `k` crossing edges!
    obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hcut_ge
    refine ⟨deleteEdgesGraph G F, inferInstance, deleteEdgesGraph_le G F, ?_, ?_⟩
    · refine ⟨A, (twoPartMod_pos_iff _ A).mpr ?_⟩
      have hsc := delete_cut_edges_score G A F hF_sub
      dsimp only at hsc
      rw [hF_card] at hsc
      linarith
    · rw [editDist_deleteEdgesGraph G (hF_sub.trans (Finset.filter_subset _ _)), hF_card]
  · -- Subcase 2: `cutEdges G A ≤ b`; delete ALL crossing edges `C`!
    have hcut_le : cutEdges G A ≤ b := by
      change C.card ≤ b; omega
    have hvol_lower : ∀ X : Finset V, 2 ≤ X.card → vol G X ≥ 2 * X.card - 1 := by
      intro X _
      set LX := X.filter (fun v => G.degree v = 1)
      have hLX_le : LX.card ≤ 1 := by
        calc LX.card ≤ (Finset.univ.filter (fun v : V => G.degree v = 1)).card :=
              Finset.card_le_card (fun v hv => by
                simp only [LX, Finset.mem_filter] at hv ⊢
                exact ⟨Finset.mem_univ v, hv.2⟩)
          _ ≤ 1 := hle1
      have hX_split : vol G X = ∑ v ∈ LX, G.degree v + ∑ v ∈ X \ LX, G.degree v := by
        unfold vol
        rw [add_comm]
        exact (Finset.sum_sdiff (Finset.filter_subset _ X)).symm
      have h1 : ∑ v ∈ LX, G.degree v = LX.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const,
            smul_eq_mul, mul_one]
      have h2 : ∑ v ∈ X \ LX, G.degree v ≥ 2 * (X \ LX).card := by
        calc ∑ v ∈ X \ LX, G.degree v ≥ ∑ _v ∈ X \ LX, 2 := by
              apply Finset.sum_le_sum
              intro v hv
              have hvX : v ∈ X := (Finset.mem_sdiff.mp hv).1
              have hne1 : G.degree v ≠ 1 := fun h =>
                (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvX, h⟩)
              have := hno_iso v; omega
          _ = 2 * (X \ LX).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcard_sdiff : (X \ LX).card + LX.card = X.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ X)
      omega
    have hvolA_gt : vol G A > cutEdges G A := by
      have := hvol_lower A (by omega); omega
    have hvolAc_gt : vol G Aᶜ > cutEdges G A := by
      have := hvol_lower Aᶜ (by omega); omega
    refine ⟨deleteEdgesGraph G C, inferInstance, deleteEdgesGraph_le G C, ?_, ?_⟩
    · set H := deleteEdgesGraph G C
      have hHE : H.edgeFinset = G.edgeFinset \ C := deleteEdgesGraph_edgeFinset G C
      have hcutH : cutEdges H A = 0 := by
        unfold cutEdges
        have hEq : H.edgeFinset.filter (fun e => (∃ u ∈ e, u ∈ A) ∧ (∃ v ∈ e, v ∉ A)) = ∅ := by
          ext e
          rw [Finset.mem_filter, hHE, Finset.mem_sdiff]
          simp only [Finset.notMem_empty, iff_false, not_and]
          intro h1 h2 h3
          exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, h2, h3⟩)
        rw [hEq, Finset.card_empty]
      have hintA_pos : 0 < internalEdges G A := by
        by_contra h0
        have h0' : internalEdges G A = 0 := by omega
        have := cutEdges_eq_vol_of_no_internal G A h0'
        omega
      have hintAc_pos : 0 < internalEdges G Aᶜ := by
        by_contra h0
        have h0' : internalEdges G Aᶜ = 0 := by omega
        have := cutEdges_eq_vol_of_no_internal G Aᶜ h0'
        rw [cutEdges_compl] at this
        omega
      have hvolH_pos : ∀ X : Finset V, 0 < internalEdges G X →
          (∀ e ∈ C, ¬ ∀ v ∈ e, v ∈ X) → 0 < vol H X := by
        intro X hX hnoC
        obtain ⟨e, he⟩ := Finset.card_pos.mp hX
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have huX : u ∈ X := he.2 u (by simp)
          have hadjH : H.Adj u v := ⟨he.1, fun hmem => hnoC s(u, v) hmem he.2⟩
          have hdu : 0 < H.degree u := by
            rw [← H.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr hadjH⟩
          unfold vol
          exact lt_of_lt_of_le hdu
            (Finset.single_le_sum (f := fun x => H.degree x) (fun _ _ => Nat.zero_le _) huX)
      have hvolHA : 0 < vol H A := hvolH_pos A hintA_pos (fun e he hA' => by
        obtain ⟨v, hv, hvA⟩ := (Finset.mem_filter.mp he).2.2
        exact hvA (hA' v hv))
      have hvolHAc : 0 < vol H Aᶜ := hvolH_pos Aᶜ hintAc_pos (fun e he hAc' => by
        obtain ⟨u, hu, huA⟩ := (Finset.mem_filter.mp he).2.1
        exact (Finset.mem_compl.mp (hAc' u hu)) huA)
      exact posMod_of_zero_cut H A hcutH hvolHA hvolHAc
    · rw [editDist_deleteEdgesGraph G (Finset.filter_subset _ _)]
      change cutEdges G A ≤ b + 1
      omega

end PureDeletionTheorem

section GeneralResolution

variable {V : Type*}

/-- Construct a simple graph from a finset of edges. -/
def graphOfEdges (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelGraphOfEdges [DecidableEq V] (E : Finset (Sym2 V)) :
    DecidableRel (graphOfEdges E).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ E))

variable [Fintype V] [DecidableEq V]

lemma graphOfEdges_edgeFinset {E : Finset (Sym2 V)} (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (graphOfEdges E).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset]
    change (u ≠ v ∧ s(u, v) ∈ E) ↔ s(u, v) ∈ E
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun heq => hnd s(u, v) h ?_, h⟩
      subst heq; exact Sym2.mk_isDiag_iff.mpr rfl

/-- A graph `2K₂` consisting of two vertex-disjoint edges `{u1, v1}` and `{u2, v2}`
has positive modularity. -/
theorem twoK2_posMod {u1 v1 u2 v2 : V}
    (h1 : u1 ≠ v1) (h2 : u2 ≠ v2)
    (h13 : u1 ≠ u2) (h14 : u1 ≠ v2) (h23 : v1 ≠ u2) (h24 : v1 ≠ v2) :
    HasPosMod (graphOfEdges ({s(u1, v1), s(u2, v2)} : Finset (Sym2 V))) := by
  set E : Finset (Sym2 V) := {s(u1, v1), s(u2, v2)}
  set H := graphOfEdges E
  have hnd : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [h1, h2]
  have hEF : H.edgeFinset = E := graphOfEdges_edgeFinset hnd
  refine posMod_of_zero_cut H {u1, v1} ?_ ?_ ?_
  · unfold cutEdges
    rw [hEF]
    have hempty : E.filter (fun e => (∃ u ∈ e, u ∈ ({u1, v1} : Finset V)) ∧
        (∃ v ∈ e, v ∉ ({u1, v1} : Finset V))) = ∅ := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) ⟨u, hu, huA⟩ ⟨v, hv, hvA⟩
      · simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact hvA (by simp)
      · simp only [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · rcases huA with h | h
          · exact h13 h.symm
          · exact h23 h.symm
        · rcases huA with h | h
          · exact h14 h.symm
          · exact h24 h.symm
    rw [hempty, Finset.card_empty]
  · have hadj : H.Adj u1 v1 := ⟨h1, by simp [E]⟩
    have hd : 0 < H.degree u1 := by
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v1, (H.mem_neighborFinset u1 v1).mpr hadj⟩
    unfold vol
    exact lt_of_lt_of_le hd
      (Finset.single_le_sum (f := fun x => H.degree x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_insert_self u1 {v1}))
  · have hadj : H.Adj u2 v2 := ⟨h2, by simp [E]⟩
    have hd : 0 < H.degree u2 := by
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v2, (H.mem_neighborFinset u2 v2).mpr hadj⟩
    have hu2c : u2 ∈ ({u1, v1} : Finset V)ᶜ := by
      simp [h13.symm, h23.symm]
    unfold vol
    exact lt_of_lt_of_le hd
      (Finset.single_le_sum (f := fun x => H.degree x) (fun _ _ => Nat.zero_le _) hu2c)

/-- Base case `n = 4`: every graph on 4 vertices is within 3 edits of a graph with
positive modularity. -/
theorem modularity_edit_bound_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V = 4) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      HasPosMod H ∧ editDist G H ≤ 3 := by
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hn
  set v0 : V := e.symm 0
  set v1 : V := e.symm 1
  set v2 : V := e.symm 2
  set v3 : V := e.symm 3
  have h01 : v0 ≠ v1 := e.symm.injective.ne (by decide)
  have h02 : v0 ≠ v2 := e.symm.injective.ne (by decide)
  have h03 : v0 ≠ v3 := e.symm.injective.ne (by decide)
  have h12 : v1 ≠ v2 := e.symm.injective.ne (by decide)
  have h13 : v1 ≠ v3 := e.symm.injective.ne (by decide)
  have h23 : v2 ≠ v3 := e.symm.injective.ne (by decide)
  set M1 : Finset (Sym2 V) := {s(v0, v1), s(v2, v3)}
  set M2 : Finset (Sym2 V) := {s(v0, v2), s(v1, v3)}
  set M3 : Finset (Sym2 V) := {s(v0, v3), s(v1, v2)}
  have hM1_nd : ∀ x ∈ M1, ¬ x.IsDiag := by
    intro x hx; simp only [M1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h01, h23]
  have hM2_nd : ∀ x ∈ M2, ¬ x.IsDiag := by
    intro x hx; simp only [M2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h02, h13]
  have hM3_nd : ∀ x ∈ M3, ¬ x.IsDiag := by
    intro x hx; simp only [M3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h03, h12]
  have hM1_card : M1.card = 2 := by
    rw [Finset.card_pair]; intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact h02 h
    · exact h03 h
  have hM2_card : M2.card = 2 := by
    rw [Finset.card_pair]; intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact h01 h
    · exact h03 h
  have hM3_card : M3.card = 2 := by
    rw [Finset.card_pair]; intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact h01 h
    · exact h02 h
  have hdisj12 : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [M1, M2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp_all
  have hdisj13 : Disjoint M1 M3 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx3
    simp only [M1, M3, Finset.mem_insert, Finset.mem_singleton] at hx1 hx3
    rcases hx1 with rfl | rfl <;> rcases hx3 with h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp_all
  have hdisj23 : Disjoint M2 M3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    simp only [M2, M3, Finset.mem_insert, Finset.mem_singleton] at hx2 hx3
    rcases hx2 with rfl | rfl <;> rcases hx3 with h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp_all
  have hv_all : ∀ u : V, u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 := by
    intro u
    have hfin : e u = 0 ∨ e u = 1 ∨ e u = 2 ∨ e u = 3 := by
      have := (e u).isLt; omega
    rcases hfin with h | h | h | h
    · left; rw [← e.symm_apply_apply u, h]
    · right; left; rw [← e.symm_apply_apply u, h]
    · right; right; left; rw [← e.symm_apply_apply u, h]
    · right; right; right; rw [← e.symm_apply_apply u, h]
  have hall_sub : G.edgeFinset ⊆ (M1 ∪ M2) ∪ M3 := by
    intro x hx
    induction x using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := G.ne_of_adj (G.mem_edgeFinset.mp hx)
      simp only [Finset.mem_union, M1, M2, M3, Finset.mem_insert, Finset.mem_singleton]
      rcases hv_all u with rfl | rfl | rfl | rfl <;> rcases hv_all w with rfl | rfl | rfl | rfl
      · exact absurd rfl huw
      · left; left; left; rfl
      · left; right; left; rfl
      · right; left; rfl
      · left; left; left; exact Sym2.eq_swap
      · exact absurd rfl huw
      · right; right; rfl
      · left; right; right; rfl
      · left; right; left; exact Sym2.eq_swap
      · right; right; exact Sym2.eq_swap
      · exact absurd rfl huw
      · left; left; right; rfl
      · right; left; exact Sym2.eq_swap
      · left; right; right; exact Sym2.eq_swap
      · left; left; right; exact Sym2.eq_swap
      · exact absurd rfl huw
  by_cases hle5 : G.edgeFinset.card ≤ 5
  · have hsd : ∀ M : Finset (Sym2 V),
        (symmDiff G.edgeFinset M).card + 2 * (G.edgeFinset ∩ M).card = G.edgeFinset.card + M.card := by
      intro M
      have hdisj : Disjoint (G.edgeFinset \ M) (M \ G.edgeFinset) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      have h1 : (symmDiff G.edgeFinset M).card = (G.edgeFinset \ M).card + (M \ G.edgeFinset).card := by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
      have h2 := Finset.card_sdiff_add_card_inter G.edgeFinset M
      have h3 := Finset.card_sdiff_add_card_inter M G.edgeFinset
      rw [Finset.inter_comm] at h3
      omega
    have hinter_sum : (G.edgeFinset ∩ M1).card + (G.edgeFinset ∩ M2).card + (G.edgeFinset ∩ M3).card =
        G.edgeFinset.card := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj12),
          ← Finset.card_union_of_disjoint (Disjoint.mono
            (Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
              (Finset.inter_subset_right.trans Finset.subset_union_right))
            Finset.inter_subset_right (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩))]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        have hmem := hall_sub hx
        simp only [Finset.mem_union] at hmem
        rcases hmem with (h1 | h2) | h3
        · left; left; exact ⟨hx, h1⟩
        · left; right; exact ⟨hx, h2⟩
        · right; exact ⟨hx, h3⟩
    have hsum11 : (symmDiff G.edgeFinset M1).card + (symmDiff G.edgeFinset M2).card +
        (symmDiff G.edgeFinset M3).card ≤ 11 := by
      have s1 := hsd M1; rw [hM1_card] at s1
      have s2 := hsd M2; rw [hM2_card] at s2
      have s3 := hsd M3; rw [hM3_card] at s3
      omega
    by_cases h1 : (symmDiff G.edgeFinset M1).card ≤ 3
    · refine ⟨graphOfEdges M1, inferInstance, twoK2_posMod h01 h23 h02 h03 h12 h13, ?_⟩
      unfold editDist; rw [graphOfEdges_edgeFinset hM1_nd]; exact h1
    · by_cases h2 : (symmDiff G.edgeFinset M2).card ≤ 3
      · refine ⟨graphOfEdges M2, inferInstance, twoK2_posMod h02 h13 h01 h03 h12.symm h23, ?_⟩
        unfold editDist; rw [graphOfEdges_edgeFinset hM2_nd]; exact h2
      · have h3 : (symmDiff G.edgeFinset M3).card ≤ 3 := by omega
        refine ⟨graphOfEdges M3, inferInstance, twoK2_posMod h03 h12 h01 h02 h13.symm h23.symm, ?_⟩
        unfold editDist; rw [graphOfEdges_edgeFinset hM3_nd]; exact h3
  · have htot : ((M1 ∪ M2) ∪ M3).card = 6 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
          Finset.card_union_of_disjoint hdisj12, hM1_card, hM2_card, hM3_card]
    have hcard6 : G.edgeFinset.card = 6 := by
      have hle6 : G.edgeFinset.card ≤ 6 := htot ▸ Finset.card_le_card hall_sub
      omega
    have hEqAll : G.edgeFinset = (M1 ∪ M2) ∪ M3 :=
      Finset.eq_of_subset_of_card_le hall_sub (by rw [htot, hcard6])
    set P4 : Finset (Sym2 V) := {s(v0, v1), s(v1, v2), s(v2, v3)}
    have hP4_nd : ∀ x ∈ P4, ¬ x.IsDiag := by
      intro x hx; simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [h01, h12, h23]
    have hP4_sub : P4 ⊆ G.edgeFinset := by
      rw [hEqAll]
      intro x hx
      simp only [P4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        M1, M2, M3] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · left; left; left; rfl
      · right; right; rfl
      · left; left; right; rfl
    have hP4_card : P4.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact h12 hA
        · exact h13 hA
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact h01 hA
          · exact h02 hA
        · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact h02 hA
          · exact h03 hA
    refine ⟨graphOfEdges P4, inferInstance, ?_, ?_⟩
    · set H := graphOfEdges P4
      have hEF : H.edgeFinset = P4 := graphOfEdges_edgeFinset hP4_nd
      refine ⟨{v0, v1}, (twoPartMod_pos_iff H {v0, v1}).mpr ?_⟩
      have hmH : numEdges H = 3 := by unfold numEdges; rw [hEF, hP4_card]
      have hcutH : cutEdges H {v0, v1} = 1 := by
        unfold cutEdges
        rw [hEF]
        have hEq : P4.filter (fun x => (∃ u ∈ x, u ∈ ({v0, v1} : Finset V)) ∧
            (∃ w ∈ x, w ∉ ({v0, v1} : Finset V))) = {s(v1, v2)} := by
          ext x
          simp only [P4, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, ⟨u, hu, huA⟩, ⟨w, hw, hwA⟩⟩
            · simp only [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> exact absurd (by simp) hwA
            · rfl
            · simp only [Sym2.mem_iff] at hu
              rcases hu with rfl | rfl
              · exact absurd huA (by simp [h02.symm, h12.symm])
              · exact absurd huA (by simp [h03.symm, h13.symm])
          · rintro rfl
            exact ⟨Or.inr (Or.inl rfl), ⟨v1, by simp, by simp⟩,
              ⟨v2, by simp, by simp [h02.symm, h12.symm]⟩⟩
        rw [hEq, Finset.card_singleton]
      have hvolA : vol H {v0, v1} = 3 := by
        have hv0 : H.neighborFinset v0 = {v1} := by
          ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]; simp only [H, graphOfEdges, P4, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)⟩
            · rfl
            · exact absurd h h01
            · exact absurd h h01
            · exact absurd h h02
            · exact absurd h h02
            · exact absurd h h03
          · rintro rfl; simp [h01]
        have hv1 : H.neighborFinset v1 = {v0, v2} := by
          ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; simp only [H, graphOfEdges, P4, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨_, (⟨h, _⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)⟩
            · exact absurd h h01.symm
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd h h12
            · exact absurd h h12
            · exact absurd h h13
          · rintro (rfl | rfl)
            · simp [h01.symm]
            · simp [h12]
        unfold vol
        rw [Finset.sum_pair h01, ← H.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
            hv0, hv1, Finset.card_singleton, Finset.card_pair h02]
      have hvolAc : vol H ({v0, v1} : Finset V)ᶜ = 3 := by
        have := vol_add_vol_compl H {v0, v1}
        omega
      rw [hvolA, hvolAc, hmH, hcutH]; norm_num
    · unfold editDist
      rw [graphOfEdges_edgeFinset hP4_nd]
      have hsd : symmDiff G.edgeFinset P4 = G.edgeFinset \ P4 := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (h | ⟨hx, hnot⟩); exact h; exact absurd (hP4_sub hx) hnot
        · exact Or.inl
      rw [hsd, Finset.card_sdiff_of_subset hP4_sub, hcard6, hP4_card]

/-- Adding an isolated vertex preserves positive modularity and edit distance. -/
lemma isolated_vertex_lift {u : V} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hu : G.degree u = 0)
    (H0 : SimpleGraph {x : V // x ≠ u}) [DecidableRel H0.Adj]
    (hpos : HasPosMod H0) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      HasPosMod H ∧ editDist G H = editDist (G.induce {x : V | x ≠ u}) H0 := by
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ (hx : x ≠ u) (hy : y ≠ u), H0.Adj ⟨x, hx⟩ ⟨y, hy⟩
    symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, H0.adj_symm h⟩⟩
    loopless := ⟨fun x ⟨hx, _, h⟩ => H0.loopless.irrefl ⟨x, hx⟩ h⟩
  }
  let _ : DecidableRel H.Adj := fun x y => by
    by_cases hx : x = u
    · exact isFalse (fun ⟨h, _, _⟩ => h hx)
    · by_cases hy : y = u
      · exact isFalse (fun ⟨_, h, _⟩ => h hy)
      · exact decidable_of_iff (H0.Adj ⟨x, hx⟩ ⟨y, hy⟩)
          ⟨fun h => ⟨hx, hy, h⟩, fun ⟨_, _, h⟩ => h⟩
  refine ⟨H, inferInstance, ?_, ?_⟩
  · obtain ⟨A0, hA0⟩ := hpos
    rw [twoPartMod_pos_iff] at hA0
    let emb : {x : V // x ≠ u} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    set A := A0.map emb
    refine ⟨A, (twoPartMod_pos_iff H A).mpr ?_⟩
    have hdeg_eq : ∀ x : {x : V // x ≠ u}, H.degree x.1 = H0.degree x := by
      intro x
      rw [← H.card_neighborFinset_eq_degree, ← H0.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun y hy => ⟨y, ((H.mem_neighborFinset x.1 y).mp hy).2.1⟩)
      · intro y hy
        exact (H0.mem_neighborFinset x _).mpr ((H.mem_neighborFinset x.1 y).mp hy).2.2
      · intro y1 _ y2 _ h; exact congrArg Subtype.val h
      · intro y hy
        refine ⟨y.1, (H.mem_neighborFinset x.1 y.1).mpr ⟨x.2, y.2, (H0.mem_neighborFinset x y).mp hy⟩, rfl⟩
    have hdeg_u : H.degree u = 0 := by
      rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext y; simp [H]
    have hvolA : vol H A = vol H0 A0 := by
      unfold vol; rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun x _ => hdeg_eq x)
    have hmH : numEdges H = numEdges H0 := by
      have h1 := H.sum_degrees_eq_twice_card_edges
      have h2 := H0.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, H.degree v = ∑ x : {x : V // x ≠ u}, H0.degree x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdeg_u, zero_add]
        apply Finset.sum_bij (fun x hx => ⟨x, Finset.ne_of_mem_erase hx⟩)
        · intro x _; exact Finset.mem_univ _
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro y _; exact ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩
        · intro x hx; exact hdeg_eq ⟨x, Finset.ne_of_mem_erase hx⟩
      unfold numEdges; omega
    have hvolAc : vol H Aᶜ = vol H0 A0ᶜ := by
      have := vol_add_vol_compl H A
      have := vol_add_vol_compl H0 A0
      omega
    have hcut : cutEdges H A = cutEdges H0 A0 := by
      rw [cutEdges_eq_sum_deg, cutEdges_eq_sum_deg, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.card_bij (fun y hy => ⟨y, ((H.mem_neighborFinset x.1 y).mp (Finset.mem_sdiff.mp hy).1).2.1⟩)
      · intro y hy
        have hy' := Finset.mem_sdiff.mp hy
        have hadj := (H.mem_neighborFinset x.1 y).mp hy'.1
        exact Finset.mem_sdiff.mpr ⟨(H0.mem_neighborFinset x _).mpr hadj.2.2,
          fun hmem => hy'.2 (Finset.mem_map.mpr ⟨⟨y, hadj.2.1⟩, hmem, rfl⟩)⟩
      · intro y1 _ y2 _ h; exact congrArg Subtype.val h
      · intro y hy
        have hy' := Finset.mem_sdiff.mp hy
        have hadj := (H0.mem_neighborFinset x y).mp hy'.1
        refine ⟨y.1, Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr ⟨x.2, y.2, hadj⟩,
          fun hmem => ?_⟩, rfl⟩
        obtain ⟨z, hz, hzv⟩ := Finset.mem_map.mp hmem
        exact hy'.2 ((Subtype.ext hzv) ▸ hz)
    rw [hvolA, hvolAc, hmH, hcut]
    exact hA0
  · -- Edit distance equality via `Sym2.map Subtype.val` from `{x // x ≠ u}` to `V`.
    unfold editDist
    symm
    have hG_no_u : ∀ x, ¬ G.Adj u x := fun x hadj => by
      have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset u x).mpr hadj⟩
      omega
    apply Finset.card_bij (fun e _ => Sym2.map Subtype.val e)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset] at he ⊢
        rcases he with ⟨hG, hnotH⟩ | ⟨hH, hnotG⟩
        · left; exact ⟨hG, fun ⟨_, _, h⟩ => hnotH h⟩
        · right; exact ⟨⟨a.2, b.2, hH⟩, hnotG⟩
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset] at he
        have ha : a ≠ u := fun h => by
          subst h
          rcases he with ⟨hG, _⟩ | ⟨hH, _⟩
          · exact hG_no_u b hG
          · exact hH.1 rfl
        have hb : b ≠ u := fun h => by
          subst h
          rcases he with ⟨hG, _⟩ | ⟨hH, _⟩
          · exact hG_no_u a (G.adj_symm hG)
          · exact hH.2.1 rfl
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
        simp only [Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset]
        rcases he with ⟨hG, hnotH⟩ | ⟨hH, hnotG⟩
        · left; exact ⟨hG, fun hH0 => hnotH ⟨ha, hb, hH0⟩⟩
        · right; exact ⟨hH.2.2, hnotG⟩

/-- Case of at least two degree-1 vertices (`n ≥ 4`): at most 3 edits always suffice! -/
theorem two_leaves_edit_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V)
    (h2 : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 1)).card) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      HasPosMod H ∧ editDist G H ≤ 3 := by
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun v : V => G.degree v = 1)).card)
  have hdu : G.degree u = 1 := (Finset.mem_filter.mp hu).2
  have hdw : G.degree w = 1 := (Finset.mem_filter.mp hw).2
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree u ▸ hdu)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree w ▸ hdw)
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (by rw [hx]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hy]; simp)
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have hwy_ne : w ≠ y := G.ne_of_adj hwy
  by_cases hadj : G.Adj u w
  · have hcut : cutEdges G {u, w} = 0 := by
      rw [cutEdges_eq_sum_deg, Finset.sum_pair huw]
      have hx_eq : x = w := by
        have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
        rw [hx, Finset.mem_singleton] at hmem; exact hmem.symm
      have hy_eq : y = u := by
        have hmem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr (G.adj_symm hadj)
        rw [hy, Finset.mem_singleton] at hmem; exact hmem.symm
      rw [hx, hy, hx_eq, hy_eq]
      simp
    by_cases hrem : 0 < vol G ({u, w} : Finset V)ᶜ
    · refine ⟨G, inferInstance, posMod_of_zero_cut G {u, w} hcut ?_ hrem, ?_⟩
      · unfold vol; rw [Finset.sum_pair huw, hdu, hdw]; omega
      · unfold editDist; simp
    · have hcard_c : (({u, w} : Finset V)ᶜ).card ≥ 2 := by
        have := Finset.card_add_card_compl ({u, w} : Finset V)
        rw [Finset.card_pair huw] at this; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (({u, w} : Finset V)ᶜ).card)
      have hau : a ≠ u := by simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha; exact ha.1
      have haw : a ≠ w := by simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha; exact ha.2
      have hbu : b ≠ u := by simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb; exact hb.1
      have hbw : b ≠ w := by simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hb; exact hb.2
      set E : Finset (Sym2 V) := {s(u, w), s(a, b)}
      have hnd : ∀ e ∈ E, ¬ e.IsDiag := by
        intro e he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [huw, hab]
      refine ⟨graphOfEdges E, inferInstance, twoK2_posMod huw hab hau.symm hbu.symm haw.symm hbw.symm, ?_⟩
      have hGE : G.edgeFinset = {s(u, w)} := by
        ext e
        induction e using Sym2.ind with
        | _ p q =>
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
          constructor
          · intro hpq
            have hp_in : p ∈ ({u, w} : Finset V) := by
              by_contra hpc
              have hdp : 0 < G.degree p := by
                rw [← G.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨q, (G.mem_neighborFinset p q).mpr hpq⟩
              have hle : G.degree p ≤ vol G ({u, w} : Finset V)ᶜ :=
                Finset.single_le_sum (f := fun z => G.degree z) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_compl.mpr hpc)
              omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
            rcases hp_in with rfl | rfl
            · have hq : q = w := by
                have h1 : q ∈ G.neighborFinset p := (G.mem_neighborFinset p q).mpr hpq
                have h2 : w ∈ G.neighborFinset p := (G.mem_neighborFinset p w).mpr hadj
                rw [hx, Finset.mem_singleton] at h1 h2; rw [h1, h2]
              rw [hq]
            · have hq : q = u := by
                have h1 : q ∈ G.neighborFinset p := (G.mem_neighborFinset p q).mpr hpq
                have h2 : u ∈ G.neighborFinset p := (G.mem_neighborFinset p u).mpr (G.adj_symm hadj)
                rw [hy, Finset.mem_singleton] at h1 h2; rw [h1, h2]
              rw [hq, Sym2.eq_swap]
          · rintro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj
            · exact G.adj_symm hadj
      unfold editDist
      rw [hGE, graphOfEdges_edgeFinset hnd]
      have hsd : symmDiff ({s(u, w)} : Finset (Sym2 V)) E = {s(a, b)} := by
        ext e; simp only [E, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        have hne : s(a, b) ≠ s(u, w) := by
          intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hau h
          · exact haw h
        by_cases h1 : e = s(u, w) <;> by_cases h2 : e = s(a, b) <;> simp [h1, h2, hne, hne.symm]
      rw [hsd, Finset.card_singleton]; omega
  · have hxw : x ≠ w := fun h => hadj (h ▸ hux)
    have hyu : y ≠ u := fun h => hadj (G.adj_symm (h ▸ hwy))
    by_cases hrem : ∃ e ∈ G.edgeFinset, u ∉ e ∧ w ∉ e
    · set E := (G.edgeFinset \ {s(u, x), s(w, y)}) ∪ {s(u, w)}
      have hnd : ∀ e ∈ E, ¬ e.IsDiag := by
        intro e he
        simp only [E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at he
        rcases he with ⟨heG, _⟩ | rfl
        · exact G.not_isDiag_of_mem_edgeFinset heG
        · simp [huw]
      set H := graphOfEdges E
      have hEF : H.edgeFinset = E := graphOfEdges_edgeFinset hnd
      refine ⟨H, inferInstance, ?_, ?_⟩
      · refine posMod_of_zero_cut H {u, w} ?_ ?_ ?_
        · unfold cutEdges; rw [hEF]
          have hempty : E.filter (fun e => (∃ a ∈ e, a ∈ ({u, w} : Finset V)) ∧
              (∃ b ∈ e, b ∉ ({u, w} : Finset V))) = ∅ := by
            ext e
            induction e using Sym2.ind with
            | _ p q =>
              simp only [E, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
              rintro (⟨hG, hnot⟩ | hEq) ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
              · have hpq : G.Adj p q := G.mem_edgeFinset.mp hG
                simp only [Sym2.mem_iff] at ha hb
                rcases ha with rfl | rfl <;> rcases haA with rfl | rfl
                · have hq : q = x := by
                    have h := (G.mem_neighborFinset a q).mpr hpq; rw [hx, Finset.mem_singleton] at h; exact h
                  subst hq; exact hnot (Or.inl rfl)
                · have hq : q = y := by
                    have h := (G.mem_neighborFinset a q).mpr hpq; rw [hy, Finset.mem_singleton] at h; exact h
                  subst hq; exact hnot (Or.inr rfl)
                · have hp : p = x := by
                    have h := (G.mem_neighborFinset a p).mpr (G.adj_symm hpq); rw [hx, Finset.mem_singleton] at h; exact h
                  subst hp; exact hnot (Or.inl Sym2.eq_swap)
                · have hp : p = y := by
                    have h := (G.mem_neighborFinset a p).mpr (G.adj_symm hpq); rw [hy, Finset.mem_singleton] at h; exact h
                  subst hp; exact hnot (Or.inr Sym2.eq_swap)
              · rw [Sym2.eq_iff] at hEq
                simp only [Sym2.mem_iff] at hb
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with rfl | rfl <;>
                  exact hbA (by simp)
          rw [hempty, Finset.card_empty]
        · have hadjH : H.Adj u w := ⟨huw, by simp [E]⟩
          have hd : 0 < H.degree u := by
            rw [← H.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset u w).mpr hadjH⟩
          unfold vol
          exact lt_of_lt_of_le hd
            (Finset.single_le_sum (f := fun z => H.degree z) (fun _ _ => Nat.zero_le _)
              (Finset.mem_insert_self u {w}))
        · obtain ⟨e0, he0, hu0, hw0⟩ := hrem
          induction e0 using Sym2.ind with
          | _ p q =>
            have hp_ne : p ≠ u ∧ p ≠ w := ⟨fun h => hu0 (by simp [h]), fun h => hw0 (by simp [h])⟩
            have hq_ne : q ≠ u ∧ q ≠ w := ⟨fun h => hu0 (by simp [h]), fun h => hw0 (by simp [h])⟩
            have hpq_ne : p ≠ q := G.ne_of_adj (G.mem_edgeFinset.mp he0)
            have he0E : s(p, q) ∈ E := by
              simp only [E, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              left
              refine ⟨he0, ?_⟩
              rintro (h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hp_ne.1 rfl
              · exact hq_ne.1 rfl
              · exact hp_ne.2 rfl
              · exact hq_ne.2 rfl
            have hadjH : H.Adj p q := ⟨hpq_ne, he0E⟩
            have hd : 0 < H.degree p := by
              rw [← H.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨q, (H.mem_neighborFinset p q).mpr hadjH⟩
            have hpc : p ∈ ({u, w} : Finset V)ᶜ := by simp [hp_ne.1, hp_ne.2]
            unfold vol
            exact lt_of_lt_of_le hd
              (Finset.single_le_sum (f := fun z => H.degree z) (fun _ _ => Nat.zero_le _) hpc)
      · unfold editDist
        rw [hEF]
        have hsub : symmDiff G.edgeFinset E ⊆ {s(u, x), s(w, y), s(u, w)} := by
          intro e he
          simp only [E, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton] at he ⊢
          tauto
        calc (symmDiff G.edgeFinset E).card
            ≤ ({s(u, x), s(w, y), s(u, w)} : Finset (Sym2 V)).card := Finset.card_le_card hsub
          _ ≤ 3 := by
            calc ({s(u, x), s(w, y), s(u, w)} : Finset (Sym2 V)).card
                ≤ ({s(w, y), s(u, w)} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := by grw [Finset.card_insert_le]; simp
              _ = 3 := rfl
    · push Not at hrem
      have hGE : G.edgeFinset = {s(u, x), s(w, y)} := by
        ext e
        induction e using Sym2.ind with
        | _ p q =>
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hpq
            have hmem : u ∈ s(p, q) ∨ w ∈ s(p, q) := by
              by_contra h; push Not at h
              exact h.2 (hrem s(p, q) (G.mem_edgeFinset.mpr hpq) h.1)
            simp only [Sym2.mem_iff] at hmem
            rcases hmem with (rfl | rfl) | (rfl | rfl)
            · have hq : q = x := by
                have h := (G.mem_neighborFinset u q).mpr hpq; rw [hx, Finset.mem_singleton] at h; exact h
              left; rw [hq]
            · have hp : p = x := by
                have h := (G.mem_neighborFinset u p).mpr (G.adj_symm hpq); rw [hx, Finset.mem_singleton] at h; exact h
              left; rw [hp, Sym2.eq_swap]
            · have hq : q = y := by
                have h := (G.mem_neighborFinset w q).mpr hpq; rw [hy, Finset.mem_singleton] at h; exact h
              right; rw [hq]
            · have hp : p = y := by
                have h := (G.mem_neighborFinset w p).mpr (G.adj_symm hpq); rw [hy, Finset.mem_singleton] at h; exact h
              right; rw [hp, Sym2.eq_swap]
          · rintro (h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hux
            · exact G.adj_symm hux
            · exact hwy
            · exact G.adj_symm hwy
      by_cases hxy : x = y
      · have hlt : ({u, w, x} : Finset V).card < Fintype.card V := by
          have : ({u, w, x} : Finset V).card ≤ 3 := by
            calc ({u, w, x} : Finset V).card ≤ ({w, x} : Finset V).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := by grw [Finset.card_insert_le]; simp
              _ = 3 := rfl
          omega
        obtain ⟨z, hz⟩ : ∃ z : V, z ∉ ({u, w, x} : Finset V) := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ : Finset V) ⊆ {u, w, x} := fun v _ => hall v
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this; omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        set E : Finset (Sym2 V) := {s(u, z), s(w, x)}
        have hnd : ∀ e ∈ E, ¬ e.IsDiag := by
          intro e he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [(Ne.symm hz.1), hxw.symm]
        refine ⟨graphOfEdges E, inferInstance,
          twoK2_posMod (Ne.symm hz.1) hxw.symm huw hux_ne hz.2.1 hz.2.2, ?_⟩
        unfold editDist
        rw [hGE, graphOfEdges_edgeFinset hnd, ← hxy]
        have hsub : symmDiff ({s(u, x), s(w, x)} : Finset (Sym2 V)) E ⊆ {s(u, x), s(u, z)} := by
          intro e he
          simp only [E, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢
          tauto
        calc (symmDiff ({s(u, x), s(w, x)} : Finset (Sym2 V)) E).card
            ≤ ({s(u, x), s(u, z)} : Finset (Sym2 V)).card := Finset.card_le_card hsub
          _ ≤ 2 := by grw [Finset.card_insert_le]; simp
          _ ≤ 3 := by omega
      · have hnd : ∀ e ∈ ({s(u, x), s(w, y)} : Finset (Sym2 V)), ¬ e.IsDiag := by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [hux_ne, hwy_ne]
        have hpos := twoK2_posMod hux_ne hwy_ne huw hyu.symm hxw hxy
        refine ⟨graphOfEdges ({s(u, x), s(w, y)} : Finset (Sym2 V)), inferInstance, hpos, ?_⟩
        unfold editDist
        rw [graphOfEdges_edgeFinset hnd, hGE, symmDiff_self]; simp

/-- **Main Theorem (Affirmative Resolution of McDiarmid–Skerman Question 4)**:
For every finite simple graph `G` on `n ≥ 4` vertices, there exists a simple graph `H` on
the same vertex set with positive modularity (`HasPosMod H`, hence `q*(H) > 0`) at edge
edit distance at most `n / 2 + 1 = δ(K_n)`. -/
theorem mcDiarmid_skerman_question_4 :
    ∀ n : ℕ, 4 ≤ n →
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          HasPosMod H ∧ editDist G H ≤ n / 2 + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ hcard G _
    by_cases hn4 : n = 4
    · subst hn4
      simpa using modularity_edit_bound_four G hcard
    · have hn5 : 5 ≤ n := by omega
      by_cases hiso : ∃ u : V, G.degree u = 0
      · obtain ⟨u, hu⟩ := hiso
        have hcard' : Fintype.card {x : V // x ≠ u} = n - 1 := by
          rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
        obtain ⟨H0, _, hpos0, hdist0⟩ :=
          ih (n - 1) (by omega) (by omega) {x : V // x ≠ u} hcard' (G.induce {x : V | x ≠ u})
        obtain ⟨H, _, hpos, hdist⟩ := isolated_vertex_lift G hu H0 hpos0
        refine ⟨H, inferInstance, hpos, ?_⟩
        rw [hdist]
        exact le_trans hdist0 (by omega)
      · push Not at hiso
        have hno_iso : ∀ v : V, 1 ≤ G.degree v := fun v => Nat.pos_of_ne_zero (hiso v)
        by_cases h2 : 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 1)).card
        · obtain ⟨H, _, hpos, hdist⟩ := two_leaves_edit_bound G (by omega) h2
          exact ⟨H, inferInstance, hpos, le_trans hdist (by omega)⟩
        · have hle1 : (Finset.univ.filter (fun v : V => G.degree v = 1)).card ≤ 1 := by omega
          obtain ⟨H, _, _, hpos, hdist⟩ :=
            pure_deletion_bound_at_most_one_leaf G (by omega) hno_iso hle1
          exact ⟨H, inferInstance, hpos, hcard ▸ hdist⟩

end GeneralResolution

end ModularityEditDistance
