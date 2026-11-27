/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Ximing Wang.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import TxGraffitiConjecture1.Defs

/-!
# TxGraffiti Conjecture 1: a complete Lean 4 proof

*Reference:* [arxiv/2507.17780](https://arxiv.org/abs/2507.17780)
**In Reverie Together: Ten Years of Mathematical Discovery with a Machine
Collaborator** by *Randy Davila, Boris Brimkov, Ryan Pepper*

Conjecture 1, the oldest of the four TxGraffiti conjectures in the cited
collection (open since 2016), asserts that every nontrivial connected graph $G$
with maximum degree $\Delta \ge 2$ satisfies
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)},$$
where $\alpha$ is the independence number, $a$ the annihilation number, $R$ the
Havel–Hakimi residue, and $\Delta$ the maximum degree.

The conjecture was proved by C. Gupta
([arXiv:2606.29553](https://arxiv.org/abs/2606.29553), Theorem 3.1); an
independent proof is due to O. Kadrawi and V. E. Levit
([arXiv:2607.01438](https://arxiv.org/abs/2607.01438)). This file formalizes
the argument, using the definitions `SimpleGraph.annihilationNumber` and
`residue` from `google-deepmind/formal-conjectures` (copied in `TxGraffitiConjecture1.Defs`). The statement
`TxGraffitiConjecture1.tx_graffiti_conjecture_1` is the upstream
`Arxiv.«2507.17780».tx_graffiti_conjecture_1` with the namespace renamed.
-/

@[expose] public section

open SimpleGraph

namespace TxGraffitiConjecture1

section Helpers

/-! ### Part 1: Caro–Wei bound -/

private lemma indepNum_ge_one_add_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    1 + (G.induce {w : V | w ≠ v₀ ∧ ¬ G.Adj v₀ w}).indepNum ≤ G.indepNum := by
  classical
  set S : Set V := {w : V | w ≠ v₀ ∧ ¬ G.Adj v₀ w}
  obtain ⟨t, ht_indep, ht_card⟩ := (G.induce S).exists_isNIndepSet_indepNum
  have ht_s : (t.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V).card = t.card :=
    Finset.card_map _
  set I : Finset V := insert v₀ (t.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv₀_not_mem : v₀ ∉ t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x _ hx
    exact x.2.1 hx
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy
    simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hx hy
    rcases hx with rfl | ⟨x', hx', rfl⟩
    · rcases hy with rfl | ⟨y', hy', rfl⟩
      · exact (hxy rfl).elim
      · exact y'.2.2
    · rcases hy with rfl | ⟨y', hy', rfl⟩
      · intro hadj
        exact x'.2.2 hadj.symm
      · have hne : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
        exact ht_indep hx' hy' hne
  have hcard : I.card ≤ G.indepNum := hI_indep.card_le_indepNum
  rw [Finset.card_insert_of_notMem hv₀_not_mem, ht_s, ht_card] at hcard
  omega

private lemma caro_wei_aux : ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ n →
    ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) ≤ G.indepNum
  | 0, V, _, _, G, _, hcard => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    simp
  | n + 1, V, _, _, G, _, hcard => by
    classical
    by_cases hV : IsEmpty V
    · simp
    · have : Nonempty V := not_isEmpty_iff.mp hV
      obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ (fun v => G.degree v)
        Finset.univ_nonempty
      set N : Finset V := insert v₀ (G.neighborFinset v₀)
      set S : Set V := {w : V | w ≠ v₀ ∧ ¬ G.Adj v₀ w}
      set H := G.induce S
      have hN_card : N.card = G.degree v₀ + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
            card_neighborFinset_eq_degree]
      have hS_compl : ∀ w : V, w ∈ Nᶜ ↔ w ∈ S := by
        intro w
        simp only [N, S, Finset.mem_compl, Finset.mem_insert, mem_neighborFinset,
          Set.mem_ofPred_eq, not_or]
      have hS_card : Fintype.card S ≤ n := by
        have h1 : Fintype.card S = Nᶜ.card := by
          rw [Fintype.card_subtype]
          congr 1; ext w; simp [hS_compl]
        have h2 : N.card + Nᶜ.card = Fintype.card V := Finset.card_add_card_compl N
        omega
      have hIH : ∑ x : S, (1 : ℝ) / (H.degree x + 1 : ℝ) ≤ H.indepNum :=
        caro_wei_aux n H hS_card
      have hsum_split : ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) =
          (∑ v ∈ N, (1 : ℝ) / (G.degree v + 1 : ℝ)) +
          (∑ v ∈ Nᶜ, (1 : ℝ) / (G.degree v + 1 : ℝ)) := by
        rw [Finset.sum_add_sum_compl]
      have hsum_N : ∑ v ∈ N, (1 : ℝ) / (G.degree v + 1 : ℝ) ≤ 1 := by
        calc ∑ v ∈ N, (1 : ℝ) / (G.degree v + 1 : ℝ)
            ≤ ∑ _v ∈ N, (1 : ℝ) / (G.degree v₀ + 1 : ℝ) := by
              apply Finset.sum_le_sum
              intro v _
              have hle : G.degree v₀ ≤ G.degree v := hv₀_min v (Finset.mem_univ v)
              have hpos : (0 : ℝ) < (G.degree v₀ : ℝ) + 1 := by positivity
              exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hle 1)
          _ = (N.card : ℝ) * (1 / (G.degree v₀ + 1 : ℝ)) := by simp
          _ = 1 := by
              rw [hN_card]
              push_cast
              have hne : (G.degree v₀ : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hsum_Nc : ∑ v ∈ Nᶜ, (1 : ℝ) / (G.degree v + 1 : ℝ) ≤
          ∑ x : S, (1 : ℝ) / (H.degree x + 1 : ℝ) := by
        have hbij : ∑ v ∈ Nᶜ, (1 : ℝ) / (G.degree v + 1 : ℝ) =
            ∑ x : S, (1 : ℝ) / (G.degree x.1 + 1 : ℝ) := by
          refine Finset.sum_bij (fun v hv => ⟨v, (hS_compl v).mp hv⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact congrArg Subtype.val h
          · intro x _
            exact ⟨x.1, (hS_compl x.1).mpr x.2, Subtype.ext rfl⟩
          · intro _ _; rfl
        rw [hbij]
        apply Finset.sum_le_sum
        intro x _
        have hdeg_le : H.degree x ≤ G.degree x.1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          have hsub : (H.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
              G.neighborFinset x.1 := by
            intro y hy
            simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk] at hy ⊢
            rcases hy with ⟨z, hz, rfl⟩
            exact hz
          calc (H.neighborFinset x).card
              = ((H.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                (Finset.card_map _).symm
            _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hsub
        have hpos : (0 : ℝ) < (H.degree x : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hdeg_le 1)
      have hα : (1 : ℝ) + (H.indepNum : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast indepNum_ge_one_add_induce G v₀
      linarith

private lemma caro_wei {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) ≤ G.indepNum :=
  caro_wei_aux (Fintype.card V) G le_rfl

/-! ### Part 2: Annihilation-number Caro–Wei bound (Gupta Theorem 2.1) -/

private lemma multiset_sum_le_card_mul (T : Multiset ℕ) (M : ℕ) (h : ∀ d ∈ T, d ≤ M) :
    T.sum ≤ T.card * M := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ M := h a (Multiset.mem_cons_self _ _)
    have hs : s.sum ≤ s.card * M := ih fun d hd => h d (Multiset.mem_cons_of_mem hd)
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, Nat.one_mul]
    omega

private lemma annihilationNumber_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ (Fintype.card V - G.annihilationNumber) * G.maxDegree ∧
    G.annihilationNumber ≤ Fintype.card V := by
  have hmem : ∀ S ∈ (Finset.Iic (degreeMultiset G)).filter (fun S => Multiset.sum S ≤ G.edgeFinset.card),
      S.card ≤ Fintype.card V ∧ G.edgeFinset.card ≤ (Fintype.card V - S.card) * G.maxDegree := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_Iic] at hS
    rcases hS with ⟨hSle, hSsum⟩
    have hcard_deg : (degreeMultiset G).card = Fintype.card V := by
      simp [degreeMultiset]
    have hScard : S.card ≤ Fintype.card V := by
      rw [← hcard_deg]
      exact Multiset.card_le_card hSle
    refine ⟨hScard, ?_⟩
    set T := degreeMultiset G - S
    have hST : S + T = degreeMultiset G := add_tsub_cancel_of_le hSle
    have hTcard : T.card = Fintype.card V - S.card := by
      have := congrArg Multiset.card hST
      simp only [Multiset.card_add, hcard_deg] at this
      omega
    have hsum_deg : (degreeMultiset G).sum = 2 * G.edgeFinset.card := by
      have h1 : (degreeMultiset G).sum = ∑ v : V, G.degree v := rfl
      rw [h1, G.sum_degrees_eq_twice_card_edges]
    have hTsum_ge : G.edgeFinset.card ≤ T.sum := by
      have := congrArg Multiset.sum hST
      rw [Multiset.sum_add, hsum_deg] at this
      omega
    have hTsum_le : T.sum ≤ T.card * G.maxDegree := by
      refine multiset_sum_le_card_mul T G.maxDegree fun d hd => ?_
      have hd' : d ∈ degreeMultiset G := Multiset.mem_of_le (Multiset.sub_le_self _ _) hd
      simp only [degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hd'
      rcases hd' with ⟨v, rfl⟩
      exact G.degree_le_maxDegree v
    rw [hTcard] at hTsum_le
    omega
  have hne : ((Finset.Iic (degreeMultiset G)).filter (fun S => Multiset.sum S ≤ G.edgeFinset.card)).Nonempty := by
    refine ⟨0, ?_⟩
    simp
  have ha_le : G.annihilationNumber ≤ Fintype.card V := by
    unfold SimpleGraph.annihilationNumber
    exact Finset.sup_le fun S hS => (hmem S hS).1
  refine ⟨?_, ha_le⟩
  unfold SimpleGraph.annihilationNumber
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hne Multiset.card
  rw [hSeq]
  exact (hmem S hS).2

private lemma annihilation_le_caro_wei {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    (G.annihilationNumber : ℝ) ≤
      ((G.maxDegree : ℝ) + 1) / 2 * ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) := by
  have ⟨hm_le, ha_le⟩ := annihilationNumber_edge_bound G
  have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hΔ
  have hΔne : (G.maxDegree : ℝ) ≠ 0 := ne_of_gt hΔpos
  have ha_bound : (G.annihilationNumber : ℝ) ≤
      (Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) := by
    have hm_le' : (G.edgeFinset.card : ℝ) ≤
        ((Fintype.card V : ℝ) - (G.annihilationNumber : ℝ)) * (G.maxDegree : ℝ) := by
      have h1 : (G.edgeFinset.card : ℝ) ≤
          (((Fintype.card V - G.annihilationNumber : ℕ) : ℝ)) * (G.maxDegree : ℝ) := by
        exact_mod_cast hm_le
      rwa [Nat.cast_sub ha_le] at h1
    have hdiv : (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) ≤
        (Fintype.card V : ℝ) - (G.annihilationNumber : ℝ) :=
      (div_le_iff₀ hΔpos).mpr hm_le'
    linarith
  have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hdiff : ((G.maxDegree : ℝ) + 1) / 2 * (∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ)) -
      ((Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ)) =
      (1 / (2 * (G.maxDegree : ℝ))) *
        ∑ v : V, ((G.maxDegree : ℝ) - G.degree v) * ((G.maxDegree : ℝ) - G.degree v - 1) /
          (G.degree v + 1 : ℝ) := by
    have hcard_eq : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    have hm_eq : (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) =
        ∑ v : V, (G.degree v : ℝ) / (2 * (G.maxDegree : ℝ)) := by
      rw [← Finset.sum_div, hsum_deg]
      field_simp [hΔne]
    rw [hcard_eq, hm_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hdne : (G.degree v : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hΔne, hdne]
    ring
  have hnonneg : 0 ≤ ∑ v : V,
      ((G.maxDegree : ℝ) - G.degree v) * ((G.maxDegree : ℝ) - G.degree v - 1) /
        (G.degree v + 1 : ℝ) := by
    apply Finset.sum_nonneg
    intro v _
    have hle : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hnum : 0 ≤ ((G.maxDegree : ℝ) - G.degree v) * ((G.maxDegree : ℝ) - G.degree v - 1) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]; simp
      · have h1 : (0 : ℝ) ≤ (G.maxDegree : ℝ) - G.degree v := by
          have : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hle
          linarith
        have h2 : (0 : ℝ) ≤ (G.maxDegree : ℝ) - G.degree v - 1 := by
          have : (G.degree v : ℝ) + 1 ≤ (G.maxDegree : ℝ) := by exact_mod_cast hlt
          linarith
        exact mul_nonneg h1 h2
    exact div_nonneg hnum (by positivity)
  have hprod_nonneg : 0 ≤ (1 / (2 * (G.maxDegree : ℝ))) *
      ∑ v : V, ((G.maxDegree : ℝ) - G.degree v) * ((G.maxDegree : ℝ) - G.degree v - 1) /
        (G.degree v + 1 : ℝ) :=
    mul_nonneg (by positivity) hnonneg
  linarith

/-! ### Part 3: Connected Δ = 2 case -/

private lemma two_mul_indepNum_of_one_degenerate :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ n →
    (∀ (U : Finset V), U.Nonempty → ∃ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 1) →
    Fintype.card V ≤ 2 * G.indepNum
  | 0, V, _, _, G, _, hcard, _ => by omega
  | n + 1, V, _, _, G, _, hcard, hdeg => by
    classical
    by_cases hV : IsEmpty V
    · simp
    · have : Nonempty V := not_isEmpty_iff.mp hV
      obtain ⟨v₀, _, hv₀⟩ := hdeg Finset.univ Finset.univ_nonempty
      have hv₀_deg : G.degree v₀ ≤ 1 := by
        rw [← card_neighborFinset_eq_degree]
        simpa using hv₀
      set N : Finset V := insert v₀ (G.neighborFinset v₀)
      set S : Set V := {w : V | w ≠ v₀ ∧ ¬ G.Adj v₀ w}
      set H := G.induce S
      have hN_card : N.card ≤ 2 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
            card_neighborFinset_eq_degree]
        omega
      have hS_compl : ∀ w : V, w ∈ Nᶜ ↔ w ∈ S := by
        intro w
        simp only [N, S, Finset.mem_compl, Finset.mem_insert, mem_neighborFinset,
          Set.mem_ofPred_eq, not_or]
      have hS_card : Fintype.card S = Nᶜ.card := by
        rw [Fintype.card_subtype]
        congr 1; ext w; simp [hS_compl]
      have hcompl_add : N.card + Nᶜ.card = Fintype.card V := Finset.card_add_card_compl N
      have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨v₀, Finset.mem_insert_self _ _⟩
      have hS_le_n : Fintype.card S ≤ n := by omega
      have hH_deg : ∀ (U : Finset S), U.Nonempty → ∃ u ∈ U, (H.neighborFinset u ∩ U).card ≤ 1 := by
        intro U hU
        set U' : Finset V := U.map ⟨Subtype.val, Subtype.val_injective⟩
        have hU' : U'.Nonempty := hU.map
        obtain ⟨u', hu', hcard_u'⟩ := hdeg U' hU'
        simp only [U', Finset.mem_map, Function.Embedding.coeFn_mk] at hu'
        rcases hu' with ⟨u, hu, rfl⟩
        refine ⟨u, hu, ?_⟩
        have hsub : (H.neighborFinset u ∩ U).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            G.neighborFinset u.1 ∩ U' := by
          intro x hx
          simp only [Finset.mem_map, Finset.mem_inter, mem_neighborFinset,
            Function.Embedding.coeFn_mk, U'] at hx ⊢
          rcases hx with ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨hy1, ⟨y, hy2, rfl⟩⟩
        calc (H.neighborFinset u ∩ U).card
            = ((H.neighborFinset u ∩ U).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
              (Finset.card_map _).symm
          _ ≤ (G.neighborFinset u.1 ∩ U').card := Finset.card_le_card hsub
          _ ≤ 1 := hcard_u'
      have hIH : Fintype.card S ≤ 2 * H.indepNum :=
        two_mul_indepNum_of_one_degenerate n H hS_le_n hH_deg
      have hα : 1 + H.indepNum ≤ G.indepNum := indepNum_ge_one_add_induce G v₀
      omega

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card {w : V // w ≠ v₀} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun w : V => w ≠ v₀) = Finset.univ.erase v₀ := by
    ext w; simp [Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]

private lemma card_edges_le_sub_one_of_one_degenerate :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ n →
    (∀ (U : Finset V), U.Nonempty → ∃ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 1) →
    G.edgeFinset.card ≤ Fintype.card V - 1
  | 0, V, _, _, G, _, hcard, _ => by
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    have h0 : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with
      | _ x _ => exact IsEmpty.false x
    simp [h0]
  | n + 1, V, _, _, G, _, hcard, hdeg => by
    classical
    by_cases hV : IsEmpty V
    · have h0 : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with
        | _ x _ => exact IsEmpty.false x
      simp [h0]
    · have : Nonempty V := not_isEmpty_iff.mp hV
      obtain ⟨v₀, _, hv₀⟩ := hdeg Finset.univ Finset.univ_nonempty
      have hv₀_deg : G.degree v₀ ≤ 1 := by
        rw [← card_neighborFinset_eq_degree]; simpa using hv₀
      by_cases h1 : Fintype.card V ≤ 1
      · have hzero : G.edgeFinset.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hne : x ≠ y := G.ne_of_adj (mem_edgeFinset.mp he)
            have : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hne⟩
            omega
        omega
      · set S : Set V := {w : V | w ≠ v₀}
        set H := G.induce S
        have hS_card : Fintype.card S = Fintype.card V - 1 := card_subtype_ne v₀
        have hS_le_n : Fintype.card S ≤ n := by omega
        have hH_deg : ∀ (U : Finset S), U.Nonempty → ∃ u ∈ U, (H.neighborFinset u ∩ U).card ≤ 1 := by
          intro U hU
          set U' : Finset V := U.map ⟨Subtype.val, Subtype.val_injective⟩
          obtain ⟨u', hu', hcard_u'⟩ := hdeg U' hU.map
          simp only [U', Finset.mem_map, Function.Embedding.coeFn_mk] at hu'
          rcases hu' with ⟨u, hu, rfl⟩
          refine ⟨u, hu, ?_⟩
          have hsub : (H.neighborFinset u ∩ U).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
              G.neighborFinset u.1 ∩ U' := by
            intro x hx
            simp only [Finset.mem_map, Finset.mem_inter, mem_neighborFinset,
              Function.Embedding.coeFn_mk, U'] at hx ⊢
            rcases hx with ⟨y, ⟨hy1, hy2⟩, rfl⟩
            exact ⟨hy1, ⟨y, hy2, rfl⟩⟩
          calc (H.neighborFinset u ∩ U).card
              = ((H.neighborFinset u ∩ U).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
                (Finset.card_map _).symm
            _ ≤ (G.neighborFinset u.1 ∩ U').card := Finset.card_le_card hsub
            _ ≤ 1 := hcard_u'
        have hIH : H.edgeFinset.card ≤ Fintype.card S - 1 :=
          card_edges_le_sub_one_of_one_degenerate n H hS_le_n hH_deg
        have hsum_G : 2 * G.edgeFinset.card = ∑ v : V, G.degree v :=
          G.sum_degrees_eq_twice_card_edges.symm
        have hsum_H : 2 * H.edgeFinset.card = ∑ x : S, H.degree x :=
          H.sum_degrees_eq_twice_card_edges.symm
        have hdeg_rel : ∑ x : S, H.degree x + G.degree v₀ = ∑ x : S, G.degree x.1 := by
          have hpt : ∀ x : S, G.degree x.1 = H.degree x + (if G.Adj v₀ x.1 then 1 else 0) := by
            intro x
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            have hcard_map : (H.neighborFinset x).card =
                ((G.neighborFinset x.1).erase v₀).card := by
              refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
              · intro y hy
                simp only [mem_neighborFinset, Finset.mem_erase] at hy ⊢
                exact ⟨y.2, hy⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro y hy
                simp only [Finset.mem_erase, mem_neighborFinset] at hy
                exact ⟨⟨y, hy.1⟩, by simpa [H] using hy.2, rfl⟩
            rw [hcard_map]
            split_ifs with hadj
            · have hvmem : v₀ ∈ G.neighborFinset x.1 := (mem_neighborFinset G x.1 v₀).mpr hadj.symm
              exact (Finset.card_erase_add_one hvmem).symm
            · have hvnot : v₀ ∉ G.neighborFinset x.1 := fun h => hadj ((mem_neighborFinset G x.1 v₀).mp h).symm
              rw [Finset.erase_eq_of_notMem hvnot, add_zero]
          have hsum_adj : ∑ x : S, (if G.Adj v₀ x.1 then 1 else 0) = G.degree v₀ := by
            rw [← card_neighborFinset_eq_degree, Finset.sum_boole]
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset] at hx ⊢
              exact hx
            · intro a _ b _ h; exact Subtype.ext h
            · intro y hy
              rw [mem_neighborFinset] at hy
              exact ⟨⟨y, G.ne_of_adj hy.symm⟩, by simp [hy], rfl⟩
          calc ∑ x : S, H.degree x + G.degree v₀
              = ∑ x : S, H.degree x + ∑ x : S, (if G.Adj v₀ x.1 then 1 else 0) := by rw [hsum_adj]
            _ = ∑ x : S, (H.degree x + (if G.Adj v₀ x.1 then 1 else 0)) := (Finset.sum_add_distrib).symm
            _ = ∑ x : S, G.degree x.1 := Finset.sum_congr rfl fun x _ => (hpt x).symm
        have hsum_split : ∑ v : V, G.degree v = G.degree v₀ + ∑ x : S, G.degree x.1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
          congr 1
          refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact congrArg Subtype.val h
          · intro x _
            exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
          · intro _ _; rfl
        omega

private lemma exists_boundary_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (v₀ : V) (U : Finset V) (hU : U.Nonempty) (hv₀ : v₀ ∉ U) :
    ∃ u ∈ U, ∃ w ∉ U, G.Adj u w := by
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨p⟩ := hConn v₀ u₀
  induction p with
  | nil => exact (hv₀ hu₀).elim
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ U
    · exact ⟨b, hb, a, hv₀, hadj.symm⟩
    · exact ih hb hu₀

private lemma annihilationNumber_le_indepNum_of_maxDegree_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hDeg : G.maxDegree = 2) :
    G.annihilationNumber ≤ G.indepNum := by
  classical
  have : Nonempty V := hConn.nonempty
  have hcard_ge_3 : 3 ≤ Fintype.card V := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hdeg_v : G.degree v = 2 := by rw [← hv, hDeg]
    have hlt := G.degree_lt_card_verts v
    omega
  by_cases hreg : ∀ v : V, G.degree v = 2
  · have hm : G.edgeFinset.card = Fintype.card V := by
      have h := G.sum_degrees_eq_twice_card_edges
      simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
      omega
    have ha_le : G.annihilationNumber ≤ Fintype.card V / 2 := by
      unfold SimpleGraph.annihilationNumber
      apply Finset.sup_le
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_Iic] at hS
      have hall2 : ∀ d ∈ S, d = 2 := by
        intro d hd
        have hd' : d ∈ degreeMultiset G := Multiset.mem_of_le hS.1 hd
        simp only [degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hd'
        rcases hd' with ⟨v, rfl⟩
        exact hreg v
      have hSsum : S.sum = 2 * S.card := by
        have : S = Multiset.replicate S.card 2 := Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
        conv_lhs => rw [this]
        simp [mul_comm]
      omega
    obtain ⟨v₀⟩ := ‹Nonempty V›
    set S : Set V := {w : V | w ≠ v₀}
    set H := G.induce S
    have hH_1deg : ∀ (U : Finset S), U.Nonempty → ∃ u ∈ U, (H.neighborFinset u ∩ U).card ≤ 1 := by
      intro U hU
      set U' : Finset V := U.map ⟨Subtype.val, Subtype.val_injective⟩
      have hv₀_not : v₀ ∉ U' := by
        simp only [U', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx; exact x.2 hx
      obtain ⟨u', hu', w, hw_not, hadj⟩ := exists_boundary_vertex G hConn v₀ U' hU.map hv₀_not
      simp only [U', Finset.mem_map, Function.Embedding.coeFn_mk] at hu'
      rcases hu' with ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      have hsub : (H.neighborFinset u ∩ U).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          (G.neighborFinset u.1).erase w := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_inter, mem_neighborFinset,
          Function.Embedding.coeFn_mk, Finset.mem_erase] at hx ⊢
        rcases hx with ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨fun heq => hw_not ?_, hy1⟩
        rw [← heq]
        exact Finset.mem_map.mpr ⟨y, hy2, rfl⟩
      have hw_mem : w ∈ G.neighborFinset u.1 := (mem_neighborFinset G u.1 w).mpr hadj
      calc (H.neighborFinset u ∩ U).card
          = ((H.neighborFinset u ∩ U).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            (Finset.card_map _).symm
        _ ≤ ((G.neighborFinset u.1).erase w).card := Finset.card_le_card hsub
        _ = G.degree u.1 - 1 := by
            rw [Finset.card_erase_of_mem hw_mem, card_neighborFinset_eq_degree]
        _ = 1 := by rw [hreg u.1]
    have hS_card : Fintype.card S = Fintype.card V - 1 := card_subtype_ne v₀
    have hH_α : Fintype.card S ≤ 2 * H.indepNum :=
      two_mul_indepNum_of_one_degenerate (Fintype.card S) H le_rfl hH_1deg
    have hα_le : H.indepNum ≤ G.indepNum := by
      obtain ⟨t, ht_indep, ht_card⟩ := H.exists_isNIndepSet_indepNum
      have ht_indep' : G.IsIndepSet ((t.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        rcases hx with ⟨x', hx', rfl⟩
        rcases hy with ⟨y', hy', rfl⟩
        exact ht_indep hx' hy' (fun h => hxy (congrArg Subtype.val h))
      have hle := ht_indep'.card_le_indepNum
      rw [Finset.card_map, ht_card] at hle
      exact hle
    omega
  · push Not at hreg
    obtain ⟨v₀, hv₀_ne⟩ := hreg
    have hv₀_le1 : G.degree v₀ ≤ 1 := by
      have := G.degree_le_maxDegree v₀
      omega
    have hG_1deg : ∀ (U : Finset V), U.Nonempty → ∃ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 1 := by
      intro U hU
      by_cases hv₀ : v₀ ∈ U
      · refine ⟨v₀, hv₀, ?_⟩
        calc (G.neighborFinset v₀ ∩ U).card
            ≤ (G.neighborFinset v₀).card := Finset.card_le_card Finset.inter_subset_left
          _ = G.degree v₀ := card_neighborFinset_eq_degree G v₀
          _ ≤ 1 := hv₀_le1
      · obtain ⟨u, hu, w, hw_not, hadj⟩ := exists_boundary_vertex G hConn v₀ U hU hv₀
        refine ⟨u, hu, ?_⟩
        have hsub : G.neighborFinset u ∩ U ⊆ (G.neighborFinset u).erase w := by
          intro x hx
          simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase] at hx ⊢
          exact ⟨fun heq => hw_not (heq ▸ hx.2), hx.1⟩
        have hw_mem : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr hadj
        have hdu : G.degree u ≤ 2 := by rw [← hDeg]; exact G.degree_le_maxDegree u
        calc (G.neighborFinset u ∩ U).card
            ≤ ((G.neighborFinset u).erase w).card := Finset.card_le_card hsub
          _ = G.degree u - 1 := by
              rw [Finset.card_erase_of_mem hw_mem, card_neighborFinset_eq_degree]
          _ ≤ 1 := by omega
    have hα : Fintype.card V ≤ 2 * G.indepNum :=
      two_mul_indepNum_of_one_degenerate (Fintype.card V) G le_rfl hG_1deg
    have hm_le : G.edgeFinset.card ≤ Fintype.card V - 1 :=
      card_edges_le_sub_one_of_one_degenerate (Fintype.card V) G le_rfl hG_1deg
    have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := by
      intro v
      have hne : ∃ w : V, w ≠ v := by
        by_contra hall
        push Not at hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
        omega
      obtain ⟨w, hw⟩ := hne
      obtain ⟨p⟩ := hConn v w
      cases p with
      | nil => exact (hw rfl).elim
      | @cons _ b _ hadj _ =>
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (mem_neighborFinset G v b).mpr hadj⟩
    have hsum_deg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hm_ge : Fintype.card V - 1 ≤ G.edgeFinset.card := by
      suffices h : ∀ (k : ℕ), 1 ≤ k → k ≤ Fintype.card V →
          ∃ (U : Finset V) (E : Finset (Sym2 V)),
            U.card = k ∧ E ⊆ G.edgeFinset ∧ E.card = k - 1 ∧
            ∀ e ∈ E, ∀ x ∈ e, x ∈ U by
        obtain ⟨_, E, _, hEsub, hEcard, _⟩ := h (Fintype.card V) (by omega) le_rfl
        have := Finset.card_le_card hEsub
        omega
      intro k hk1 hkn
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨{v₀}, ∅, by simp, Finset.empty_subset _, by simp, by simp⟩
        · obtain ⟨U, E, hUcard, hEsub, hEcard, hEU⟩ := ih (by omega) (by omega)
          have hUc_ne : (Uᶜ : Finset V).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            have h1 := Finset.card_add_card_compl U
            rw [h, Finset.card_empty, add_zero, hUcard] at h1
            omega
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
          obtain ⟨w, hw_compl, u, hu_not_compl, hadj⟩ :=
            exists_boundary_vertex G hConn u₀ Uᶜ hUc_ne (by simpa using hu₀)
          have hw_notU : w ∉ U := Finset.mem_compl.mp hw_compl
          have hu_U : u ∈ U := by simpa using hu_not_compl
          set e0 : Sym2 V := s(u, w)
          have he0_mem : e0 ∈ G.edgeFinset := mem_edgeFinset.mpr hadj.symm
          have he0_notE : e0 ∉ E := by
            intro he0
            exact hw_notU (hEU e0 he0 w (by simp [e0]))
          refine ⟨insert w U, insert e0 E, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hw_notU, hUcard]
          · exact Finset.insert_subset_iff.mpr ⟨he0_mem, hEsub⟩
          · rw [Finset.card_insert_of_notMem he0_notE, hEcard]; omega
          · intro e he x hx
            rcases Finset.mem_insert.mp he with rfl | heE
            · simp only [e0, Sym2.mem_iff] at hx
              rcases hx with hx_u | hx_w
              · rw [hx_u]; exact Finset.mem_insert_of_mem hu_U
              · rw [hx_w]; exact Finset.mem_insert_self w U
            · exact Finset.mem_insert_of_mem (hEU e heE x hx)
    have hm_eq : G.edgeFinset.card = Fintype.card V - 1 := le_antisymm hm_le hm_ge
    have hcount1 : (degreeMultiset G).count 1 ≤ 2 := by
      have h1 : ∑ v : V, (2 - G.degree v) = 2 := by
        have hle2 : ∀ v : V, G.degree v ≤ 2 := fun v => by rw [← hDeg]; exact G.degree_le_maxDegree v
        have hsum_add : ∑ v : V, (2 - G.degree v) + ∑ v : V, G.degree v = ∑ _v : V, 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hle2 v)
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_add
        omega
      have hcount_eq : (degreeMultiset G).count 1 = (Finset.univ.filter (fun v : V => G.degree v = 1)).card := by
        simp only [degreeMultiset, Multiset.count_map]
        have hfilt : (Finset.univ.val.filter fun a : V => 1 = G.degree a) =
            (Finset.univ.filter fun v : V => G.degree v = 1).val := by
          rw [Finset.filter_val]
          congr 1; ext v; exact eq_comm
        rw [hfilt]
        rfl
      rw [hcount_eq]
      have hle_sum : (Finset.univ.filter (fun v : V => G.degree v = 1)).card ≤
          ∑ v : V, (2 - G.degree v) := by
        calc (Finset.univ.filter (fun v : V => G.degree v = 1)).card
            = ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = 1), (2 - G.degree v) := by
              rw [Finset.card_eq_sum_ones]
              refine Finset.sum_congr rfl fun v hv => ?_
              have hv1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
              omega
          _ ≤ ∑ v ∈ Finset.univ, (2 - G.degree v) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have ha_le : G.annihilationNumber ≤ (Fintype.card V + 1) / 2 := by
      unfold SimpleGraph.annihilationNumber
      apply Finset.sup_le
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_Iic] at hS
      have hS_count1 : S.count 1 ≤ 2 := le_trans (Multiset.count_le_of_le 1 hS.1) hcount1
      have hS_pos : ∀ d ∈ S, 1 ≤ d := by
        intro d hd
        have hd' : d ∈ degreeMultiset G := Multiset.mem_of_le hS.1 hd
        simp only [degreeMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hd'
        rcases hd' with ⟨v, rfl⟩
        exact hdeg_pos v
      have hS_sum_ge : 2 * S.card ≤ S.sum + S.count 1 := by
        clear hS hS_count1
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have ha1 : 1 ≤ a := hS_pos a (Multiset.mem_cons_self _ _)
          have hs_pos : ∀ d ∈ s, 1 ≤ d := fun d hd => hS_pos d (Multiset.mem_cons_of_mem hd)
          have ih' := ih hs_pos
          simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
          split_ifs with haeq
          · omega
          · omega
      omega
    omega

/-! ### Part 4: Havel–Hakimi residue bound (`residue G ≤ G.indepNum`) -/

private def SortedDesc (s : List ℕ) : Prop := s.Pairwise (· ≥ ·)

private def sortDesc (s : List ℕ) : List ℕ := s.mergeSort (· ≥ ·)

private lemma sortDesc_sorted (s : List ℕ) : SortedDesc (sortDesc s) := by
  unfold SortedDesc sortDesc
  have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; by_cases h : a ≥ b; simp [h]; simp [h]; omega) s
  exact h.imp fun {a b} hab => of_decide_eq_true hab

private lemma sortDesc_perm (s : List ℕ) : (sortDesc s).Perm s :=
  List.mergeSort_perm s (· ≥ ·)

private lemma sortedDesc_eq_of_perm {a b : List ℕ} (ha : SortedDesc a) (hb : SortedDesc b)
    (hp : a.Perm b) : a = b :=
  hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) ha hb

private lemma sortDesc_eq_self {s : List ℕ} (hs : SortedDesc s) : sortDesc s = s :=
  sortedDesc_eq_of_perm (sortDesc_sorted s) hs (sortDesc_perm s)

private lemma sortedDesc_getElem_antitone {s : List ℕ} (hs : SortedDesc s)
    {i j : ℕ} (hi : i < s.length) (hj : j < s.length) (hij : i ≤ j) : s[j] ≤ s[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hs i j hi hj hlt

private noncomputable def degSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List ℕ :=
  (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)

private lemma degSeq_sorted {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SortedDesc (degSeq G) :=
  Multiset.pairwise_sort _ _

private lemma degSeq_coe {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((degSeq G : List ℕ) : Multiset ℕ) = Finset.univ.val.map (fun v => G.degree v) :=
  Multiset.sort_eq _ (· ≥ ·)

private lemma degSeq_length {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degSeq G).length = Fintype.card V := by
  have hc := congrArg Multiset.card (degSeq_coe G)
  simpa using hc

private lemma degSeq_eq_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ≃ V)
    [DecidableRel (G.comap e).Adj] :
    degSeq (G.comap e) = degSeq G := by
  apply sortedDesc_eq_of_perm (degSeq_sorted _) (degSeq_sorted _)
  rw [← Multiset.coe_eq_coe, degSeq_coe, degSeq_coe]
  have hdeg : ∀ w : W, (G.comap e).degree w = G.degree (e w) := by
    intro w
    classical
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_neighborFinset, comap_adj] at hx ⊢
      exact hx
    · intro a _ b _ h; exact e.injective h
    · intro y hy
      rw [mem_neighborFinset] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [mem_neighborFinset, comap_adj, Equiv.apply_symm_apply]
      exact hy
  simp only [hdeg]
  have hmap : Finset.univ.val.map (fun w : W => G.degree (e w)) =
      (Finset.univ.val.map e).map (fun v : V => G.degree v) := by
    rw [Multiset.map_map]; rfl
  rw [hmap]
  congr 1
  have : Finset.univ.map e.toEmbedding = (Finset.univ : Finset V) := by
    ext v; simp
  exact congrArg Finset.val this

private def IsGraphic (s : List ℕ) : Prop :=
  SortedDesc s ∧ ∃ (G : SimpleGraph (Fin s.length)) (_ : DecidableRel G.Adj), degSeq G = s

private lemma degSeq_isGraphic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphic (degSeq G) := by
  refine ⟨degSeq_sorted G, ?_⟩
  let e : Fin (degSeq G).length ≃ V :=
    (Equiv.cast (by rw [degSeq_length])).trans (Fintype.equivFin V).symm
  let _inst : DecidableRel (G.comap e).Adj :=
    fun x y => inferInstanceAs (Decidable (G.Adj (e x) (e y)))
  exact ⟨G.comap e, _inst, degSeq_eq_of_equiv G e⟩

private lemma isGraphic_head_le {d : ℕ} {rest : List ℕ} (hs : IsGraphic (d :: rest)) :
    d ≤ rest.length ∧ ∀ x ∈ rest.take d, 1 ≤ x := by
  classical
  rcases hs with ⟨hsorted, G, _, hG⟩
  have hd_mem : d ∈ ((degSeq G : List ℕ) : Multiset ℕ) := by
    rw [hG]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..)
  rw [degSeq_coe] at hd_mem
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hd_mem
  obtain ⟨v₀, hv₀⟩ := hd_mem
  have hd_le : d ≤ rest.length := by
    have := G.degree_lt_card_verts v₀
    simp only [Fintype.card_fin, List.length_cons] at this
    omega
  refine ⟨hd_le, ?_⟩
  have hrest_coe : (rest : Multiset ℕ) = (Finset.univ.erase v₀).val.map (fun v => G.degree v) := by
    have h1 : ((d :: rest : List ℕ) : Multiset ℕ) = Finset.univ.val.map (fun v => G.degree v) :=
      (congrArg (fun l : List ℕ => (l : Multiset ℕ)) hG.symm).trans (degSeq_coe G)
    have h2 : Finset.univ.val = v₀ ::ₘ (Finset.univ.erase v₀).val := by
      have := Finset.insert_val_of_notMem (Finset.notMem_erase v₀ Finset.univ)
      rw [Finset.insert_erase (Finset.mem_univ v₀)] at this
      exact this
    rw [h2, Multiset.map_cons, hv₀] at h1
    exact (Multiset.cons_inj_right d).mp h1
  have hpos_count : d ≤ (rest.filter (fun x => decide (1 ≤ x))).length := by
    have hnb_sub : G.neighborFinset v₀ ⊆ (Finset.univ.erase v₀).filter (fun v => 1 ≤ G.degree v) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨(G.ne_of_adj hw).symm, ?_⟩
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v₀, (mem_neighborFinset G w v₀).mpr hw.symm⟩
    have hcard_nb : d ≤ ((Finset.univ.erase v₀).filter (fun v => 1 ≤ G.degree v)).card := by
      rw [← hv₀, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hnb_sub
    have hfilt_eq : (rest.filter (fun x => decide (1 ≤ x))).length =
        ((Finset.univ.erase v₀).filter (fun v => 1 ≤ G.degree v)).card := by
      have h1 : ((rest.filter (fun x => decide (1 ≤ x)) : List ℕ) : Multiset ℕ) =
          (rest : Multiset ℕ).filter (fun x => 1 ≤ x) := by
        simp [Multiset.filter_coe]
      have h2 := congrArg Multiset.card h1
      rw [Multiset.coe_card, hrest_coe, Multiset.filter_map, Multiset.card_map] at h2
      rw [h2, ← Finset.filter_val]
      rfl
    omega
  have hrest_sorted : SortedDesc rest := (List.pairwise_cons.mp hsorted).2
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [List.getElem_take]
  have hi_lt : i < d := by rw [List.length_take] at hi; omega
  have hi_rest : i < rest.length := lt_of_lt_of_le hi_lt hd_le
  by_contra hlt
  have hzero : rest[i] = 0 := by omega
  have hfilt_le : (rest.filter (fun y => decide (1 ≤ y))).length ≤ i := by
    have hsplit : rest = rest.take i ++ rest.drop i := (List.take_append_drop i rest).symm
    have hdrop0 : (rest.drop i).filter (fun y => decide (1 ≤ y)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      have hle := sortedDesc_getElem_antitone hrest_sorted hi_rest (by rw [List.length_drop] at hj; omega)
        (Nat.le_add_right i j)
      simp only [decide_eq_true_eq]
      omega
    calc (rest.filter (fun y => decide (1 ≤ y))).length
        = ((rest.take i ++ rest.drop i).filter (fun y => decide (1 ≤ y))).length := by rw [← hsplit]
      _ = (rest.take i |>.filter (fun y => decide (1 ≤ y))).length +
          (rest.drop i |>.filter (fun y => decide (1 ≤ y))).length := by
            rw [List.filter_append, List.length_append]
      _ = (rest.take i |>.filter (fun y => decide (1 ≤ y))).length := by rw [hdrop0]; simp
      _ ≤ (rest.take i).length := List.length_filter_le _ _
      _ ≤ i := by rw [List.length_take]; omega
  omega

/-- Robin Hood transfer preserves `IsGraphic`. -/
private lemma isGraphic_robin_hood {s : List ℕ} (hs : IsGraphic s)
    {a b : ℕ} (hab : b + 2 ≤ a) (ha : a ∈ s) (hb : b ∈ s) :
    IsGraphic (sortDesc ((s.erase a).erase b ++ [a - 1, b + 1])) := by
  classical
  rcases hs with ⟨_, G, _, hG⟩
  have hmem_deg : ∀ x ∈ s, ∃ v : Fin s.length, G.degree v = x := by
    intro x hx
    have hx' : x ∈ ((degSeq G : List ℕ) : Multiset ℕ) := by
      rw [hG]; exact Multiset.mem_coe.mpr hx
    rw [degSeq_coe] at hx'
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx'
    exact hx'
  obtain ⟨u, hu⟩ := hmem_deg a ha
  obtain ⟨w, hw⟩ := hmem_deg b hb
  have huw : u ≠ w := by intro h; subst h; omega
  have hcard_lt : ((G.neighborFinset w).erase u).card < ((G.neighborFinset u).erase w).card := by
    have h1 : ((G.neighborFinset w).erase u).card ≤ G.degree w := by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_erase_le
    have h2 : G.degree u - 1 ≤ ((G.neighborFinset u).erase w).card := by
      rw [← card_neighborFinset_eq_degree]
      by_cases hmem : w ∈ G.neighborFinset u
      · rw [Finset.card_erase_of_mem hmem]
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    omega
  obtain ⟨z, hz_u, hz_not_w⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_erase, mem_neighborFinset] at hz_u hz_not_w
  rcases hz_u with ⟨hzw, hadj_uz⟩
  have hzu : z ≠ u := (G.ne_of_adj hadj_uz).symm
  have hnot_wz : ¬ G.Adj w z := fun h => hz_not_w ⟨hzu, h⟩
  let G1 : SimpleGraph (Fin s.length) := {
    Adj := fun x y =>
      (G.Adj x y ∧ ¬ ((x = u ∧ y = z) ∨ (x = z ∧ y = u))) ∨
      (x = w ∧ y = z) ∨ (x = z ∧ y = w)
    symm := ⟨fun x y h => by
      rcases h with ⟨hadj, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hadj.symm, fun h => hne (by tauto)⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    loopless := ⟨fun x h => by
      rcases h with ⟨hadj, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact G.loopless.irrefl x hadj
      · exact hzw h.symm
      · exact hzw h⟩
  }
  have hdeg_G1 : ∀ x : Fin s.length,
      G1.degree x = if x = u then G.degree u - 1 else if x = w then G.degree w + 1 else G.degree x := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    by_cases hxu : x = u
    · rw [hxu, if_pos rfl]
      have hnb : G1.neighborFinset u = (G.neighborFinset u).erase z := by
        ext y
        simp only [mem_neighborFinset, Finset.mem_erase, G1]
        constructor
        · rintro (⟨hadj, hne⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact ⟨fun hyz => hne (Or.inl ⟨trivial, hyz⟩), hadj⟩
          · exact (huw h1).elim
          · exact (hzu h1.symm).elim
        · rintro ⟨hyz, hadj⟩
          exact Or.inl ⟨hadj, by intro h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hyz h1; exact hzu h1.symm⟩
      rw [hnb, Finset.card_erase_of_mem ((mem_neighborFinset G u z).mpr hadj_uz),
          card_neighborFinset_eq_degree]
    · by_cases hxw : x = w
      · rw [hxw, if_neg huw.symm, if_pos rfl]
        have hnb : G1.neighborFinset w = insert z (G.neighborFinset w) := by
          ext y
          simp only [mem_neighborFinset, Finset.mem_insert, G1]
          constructor
          · rintro (⟨hadj, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩)
            · exact Or.inr hadj
            · exact Or.inl rfl
            · exact (hzw h1.symm).elim
          · rintro (rfl | hadj)
            · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            · exact Or.inl ⟨hadj, by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact huw h1.symm; exact hzw h1.symm⟩
        rw [hnb, Finset.card_insert_of_notMem (by simp [hnot_wz]), card_neighborFinset_eq_degree]
      · rw [if_neg hxu, if_neg hxw]
        by_cases hxz : x = z
        · rw [hxz]
          have hnb : G1.neighborFinset z = insert w ((G.neighborFinset z).erase u) := by
            ext y
            simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G1]
            constructor
            · rintro (⟨hadj, hne⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩)
              · exact Or.inr ⟨fun hyu => hne (Or.inr ⟨trivial, hyu⟩), hadj⟩
              · exact (hzw h1).elim
              · exact Or.inl rfl
            · rintro (rfl | ⟨hyu, hadj⟩)
              · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
              · exact Or.inl ⟨hadj, by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h1⟩; exact hzu h1; exact hyu h1⟩
          have hw_not : w ∉ (G.neighborFinset z).erase u := by
            simp only [Finset.mem_erase, mem_neighborFinset, not_and]
            intro _ hadj; exact hnot_wz hadj.symm
          have hu_mem : u ∈ G.neighborFinset z := (mem_neighborFinset G z u).mpr hadj_uz.symm
          rw [hnb, Finset.card_insert_of_notMem hw_not, Finset.card_erase_add_one hu_mem,
              card_neighborFinset_eq_degree]
        · have hnb : G1.neighborFinset x = G.neighborFinset x := by
            ext y
            simp only [mem_neighborFinset, G1]
            constructor
            · rintro (⟨hadj, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact hadj
              · exact (hxw h1).elim
              · exact (hxz h1).elim
            · intro hadj
              exact Or.inl ⟨hadj, by tauto⟩
          rw [hnb, card_neighborFinset_eq_degree]
  have hdeg_eq : degSeq G1 = sortDesc ((s.erase a).erase b ++ [a - 1, b + 1]) := by
    apply sortedDesc_eq_of_perm (degSeq_sorted G1) (sortDesc_sorted _)
    refine List.Perm.trans ?_ (sortDesc_perm _).symm
    rw [← Multiset.coe_eq_coe, degSeq_coe]
    have hrest_u : Finset.univ.val = u ::ₘ w ::ₘ ((Finset.univ.erase u).erase w).val := by
      have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩
      have h1 : Finset.univ.val = u ::ₘ (Finset.univ.erase u).val := by
        have := Finset.insert_val_of_notMem (Finset.notMem_erase u Finset.univ)
        rw [Finset.insert_erase (Finset.mem_univ u)] at this
        exact this
      have h2 : (Finset.univ.erase u).val = w ::ₘ ((Finset.univ.erase u).erase w).val := by
        have := Finset.insert_val_of_notMem (Finset.notMem_erase w (Finset.univ.erase u))
        rw [Finset.insert_erase hw_mem] at this
        exact this
      rw [h1, h2]
    have hG_m : (s : Multiset ℕ) = a ::ₘ b ::ₘ ((Finset.univ.erase u).erase w).val.map (fun x => G.degree x) := by
      have h1 : (s : Multiset ℕ) = Finset.univ.val.map (fun x => G.degree x) :=
        (congrArg (fun l : List ℕ => (l : Multiset ℕ)) hG.symm).trans (degSeq_coe G)
      rw [h1, hrest_u]
      simp [hu, hw]
    have hG1_m : Finset.univ.val.map (fun x => G1.degree x) =
        (a - 1) ::ₘ (b + 1) ::ₘ ((Finset.univ.erase u).erase w).val.map (fun x => G.degree x) := by
      rw [hrest_u]
      simp only [Multiset.map_cons, hdeg_G1, if_neg huw.symm, hu, hw, ite_true]
      congr 2
      refine Multiset.map_congr rfl fun x hx => ?_
      have hx' : x ∈ (Finset.univ.erase u).erase w := hx
      simp only [Finset.mem_erase] at hx'
      rw [if_neg hx'.2.1, if_neg hx'.1]
    have herase : (((s.erase a).erase b ++ [a - 1, b + 1] : List ℕ) : Multiset ℕ) =
        (a - 1) ::ₘ (b + 1) ::ₘ ((Finset.univ.erase u).erase w).val.map (fun x => G.degree x) := by
      have h1 : ((s.erase a : List ℕ) : Multiset ℕ) = (s : Multiset ℕ).erase a :=
        (Multiset.coe_erase s a).symm
      have h2 : (((s.erase a).erase b : List ℕ) : Multiset ℕ) = ((s : Multiset ℕ).erase a).erase b := by
        rw [← Multiset.coe_erase, h1]
      rw [← Multiset.coe_add, h2, hG_m, Multiset.erase_cons_head, Multiset.erase_cons_head]
      change (((Finset.univ.erase u).erase w).val.map (fun x => G.degree x)) +
          ((a - 1) ::ₘ (b + 1) ::ₘ 0) = _
      rw [add_comm]
      simp [Multiset.cons_add]
    rw [hG1_m, herase]
  have hG1_graph := degSeq_isGraphic G1
  rwa [hdeg_eq] at hG1_graph

/-- Existence of a realization of the same degree sequence with the Havel–Hakimi property at `v₀`,
proved by elementary induction on the gap `n^2 - ∑ w ∈ N(v₀), deg w`. -/
private lemma exists_hh_realization {n : ℕ} (v₀ : Fin n) :
    ∀ (k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n * n - ∑ w ∈ G.neighborFinset v₀, G.degree w ≤ k →
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
      (∀ x, G'.degree x = G.degree x) ∧
      (∀ y ∈ G'.neighborFinset v₀, ∀ x : Fin n, x ≠ v₀ → x ∉ G'.neighborFinset v₀ →
        G'.degree x ≤ G'.degree y)
  | 0, G, _, hk => by
    classical
    refine ⟨G, inferInstance, fun _ => rfl, ?_⟩
    intro y hy x hxne hxnot
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ w ∈ G.neighborFinset v₀, G.degree w < n * n := by
      have hle : ∑ w ∈ G.neighborFinset v₀, G.degree w ≤ ∑ _w ∈ G.neighborFinset v₀, (n - 1) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have := G.degree_lt_card_verts w
        simp only [Fintype.card_fin] at this
        omega
      simp only [Finset.sum_const, smul_eq_mul] at hle
      have hcard : (G.neighborFinset v₀).card ≤ n := by
        simpa using Finset.card_le_univ (G.neighborFinset v₀)
      have hn_pos : 0 < n := Fin.pos v₀
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
      have hlt' : (G.neighborFinset v₀).card * (n - 1) < n * n := by
        nlinarith
      omega
    omega
  | k + 1, G, _, hk => by
    classical
    by_cases hHH : ∀ y ∈ G.neighborFinset v₀, ∀ x : Fin n, x ≠ v₀ → x ∉ G.neighborFinset v₀ →
        G.degree x ≤ G.degree y
    · exact ⟨G, inferInstance, fun _ => rfl, hHH⟩
    · push Not at hHH
      obtain ⟨y, hy, x, hxne, hxnot, hlt⟩ := hHH
      have hadj_v0y : G.Adj v₀ y := (mem_neighborFinset G v₀ y).mp hy
      have hnot_v0x : ¬ G.Adj v₀ x := fun h => hxnot ((mem_neighborFinset G v₀ x).mpr h)
      have hxy : x ≠ y := fun h => hxnot (h ▸ hy)
      have hyv0 : y ≠ v₀ := (G.ne_of_adj hadj_v0y).symm
      have hdy_pos : 1 ≤ G.degree y := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v₀, (mem_neighborFinset G y v₀).mpr hadj_v0y.symm⟩
      have hcard_lt : ((G.neighborFinset y).erase v₀).card < ((G.neighborFinset x).erase y).card := by
        have h1 : ((G.neighborFinset y).erase v₀).card = G.degree y - 1 := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G y v₀).mpr hadj_v0y.symm),
              card_neighborFinset_eq_degree]
        have h2 : G.degree x - 1 ≤ ((G.neighborFinset x).erase y).card := by
          rw [← card_neighborFinset_eq_degree]
          by_cases hmem : y ∈ G.neighborFinset x
          · rw [Finset.card_erase_of_mem hmem]
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        omega
      obtain ⟨z, hz_x, hz_not_y⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_erase, mem_neighborFinset] at hz_x hz_not_y
      rcases hz_x with ⟨hzy, hadj_xz⟩
      have hzx : z ≠ x := (G.ne_of_adj hadj_xz).symm
      have hzv0 : z ≠ v₀ := fun h => hnot_v0x (h ▸ hadj_xz.symm)
      have hnot_yz : ¬ G.Adj y z := fun h => hz_not_y ⟨hzv0, h⟩
      let G1 : SimpleGraph (Fin n) := {
        Adj := fun a b =>
          (G.Adj a b ∧ ¬ ((a = v₀ ∧ b = y) ∨ (a = y ∧ b = v₀) ∨
                          (a = x ∧ b = z) ∨ (a = z ∧ b = x))) ∨
          (a = v₀ ∧ b = x) ∨ (a = x ∧ b = v₀) ∨
          (a = y ∧ b = z) ∨ (a = z ∧ b = y)
        symm := ⟨fun a b h => by
          rcases h with ⟨hadj, hne⟩ | h
          · exact Or.inl ⟨hadj.symm, by tauto⟩
          · exact Or.inr (by tauto)⟩
        loopless := ⟨fun a h => by
          rcases h with ⟨hadj, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact G.loopless.irrefl a hadj
          · exact hxne h.symm
          · exact hxne h
          · exact hzy h.symm
          · exact hzy h⟩
      }
      have hnb_v0 : G1.neighborFinset v₀ = insert x ((G.neighborFinset v₀).erase y) := by
        ext b
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G1]
        constructor
        · rintro (⟨hadj, hne⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact Or.inr ⟨fun hby => hne (Or.inl ⟨trivial, hby⟩), hadj⟩
          · exact Or.inl rfl
          · exact (hxne h1.symm).elim
          · exact (hyv0 h1.symm).elim
          · exact (hzv0 h1.symm).elim
        · rintro (rfl | ⟨hby, hadj⟩)
          · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
          · exact Or.inl ⟨hadj, by intro h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; exact hby h1; exact hyv0 h1.symm; exact hxne h1.symm; exact hzv0 h1.symm⟩
      have hG1_deg : ∀ a : Fin n, G1.degree a = G.degree a := by
        intro a
        rw [← card_neighborFinset_eq_degree]
        by_cases ha_v0 : a = v₀
        · rw [ha_v0]
          have hx_not : x ∉ (G.neighborFinset v₀).erase y := fun h => hxnot (Finset.mem_of_mem_erase h)
          rw [hnb_v0, Finset.card_insert_of_notMem hx_not, Finset.card_erase_add_one hy,
              card_neighborFinset_eq_degree]
        · by_cases ha_x : a = x
          · rw [ha_x]
            have hnb : G1.neighborFinset x = insert v₀ ((G.neighborFinset x).erase z) := by
              ext b
              simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G1]
              constructor
              · rintro (⟨hadj, hne⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact Or.inr ⟨fun hbz => hne (Or.inr (Or.inr (Or.inl ⟨trivial, hbz⟩))), hadj⟩
                · exact (hxne h1).elim
                · exact Or.inl rfl
                · exact (hxy h1).elim
                · exact (hzx h1.symm).elim
              · rintro (rfl | ⟨hbz, hadj⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
                · exact Or.inl ⟨hadj, by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩; exact hxne h1; exact hxy h1; exact hbz h1; exact hzx h1.symm⟩
            have hv0_not : v₀ ∉ (G.neighborFinset x).erase z := by
              simp only [Finset.mem_erase, mem_neighborFinset, not_and]
              intro _ hadj; exact hnot_v0x hadj.symm
            rw [hnb, Finset.card_insert_of_notMem hv0_not,
                Finset.card_erase_add_one ((mem_neighborFinset G x z).mpr hadj_xz),
                card_neighborFinset_eq_degree]
          · by_cases ha_y : a = y
            · rw [ha_y]
              have hnb : G1.neighborFinset y = insert z ((G.neighborFinset y).erase v₀) := by
                ext b
                simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G1]
                constructor
                · rintro (⟨hadj, hne⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩)
                  · exact Or.inr ⟨fun hbv => hne (Or.inr (Or.inl ⟨trivial, hbv⟩)), hadj⟩
                  · exact (hyv0 h1).elim
                  · exact (hxy h1.symm).elim
                  · exact Or.inl rfl
                  · exact (hzy h1.symm).elim
                · rintro (rfl | ⟨hbv, hadj⟩)
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩)))
                  · exact Or.inl ⟨hadj, by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; exact hyv0 h1; exact hbv h1; exact hxy h1.symm; exact hzy h1.symm⟩
              have hz_not : z ∉ (G.neighborFinset y).erase v₀ := by
                simp only [Finset.mem_erase, mem_neighborFinset, not_and]
                intro _ hadj; exact hnot_yz hadj
              rw [hnb, Finset.card_insert_of_notMem hz_not,
                  Finset.card_erase_add_one ((mem_neighborFinset G y v₀).mpr hadj_v0y.symm),
                  card_neighborFinset_eq_degree]
            · by_cases ha_z : a = z
              · rw [ha_z]
                have hnb : G1.neighborFinset z = insert y ((G.neighborFinset z).erase x) := by
                  ext b
                  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G1]
                  constructor
                  · rintro (⟨hadj, hne⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩)
                    · exact Or.inr ⟨fun hbx => hne (Or.inr (Or.inr (Or.inr ⟨trivial, hbx⟩))), hadj⟩
                    · exact (hzv0 h1).elim
                    · exact (hzx h1).elim
                    · exact (hzy h1).elim
                    · exact Or.inl rfl
                  · rintro (rfl | ⟨hbx, hadj⟩)
                    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))
                    · exact Or.inl ⟨hadj, by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩; exact hzv0 h1; exact hzy h1; exact hzx h1; exact hbx h1⟩
                have hy_not : y ∉ (G.neighborFinset z).erase x := by
                  simp only [Finset.mem_erase, mem_neighborFinset, not_and]
                  intro _ hadj; exact hnot_yz hadj.symm
                rw [hnb, Finset.card_insert_of_notMem hy_not,
                    Finset.card_erase_add_one ((mem_neighborFinset G z x).mpr hadj_xz.symm),
                    card_neighborFinset_eq_degree]
              · have hnb : G1.neighborFinset a = G.neighborFinset a := by
                  ext b
                  simp only [mem_neighborFinset, G1]
                  constructor
                  · rintro (⟨hadj, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact hadj
                    · exact (ha_v0 h1).elim
                    · exact (ha_x h1).elim
                    · exact (ha_y h1).elim
                    · exact (ha_z h1).elim
                  · intro hadj
                    exact Or.inl ⟨hadj, by tauto⟩
                rw [hnb, card_neighborFinset_eq_degree]
      have hsum_G1 : ∑ w ∈ G1.neighborFinset v₀, G1.degree w =
          (∑ w ∈ G.neighborFinset v₀, G.degree w) - G.degree y + G.degree x := by
        have hx_not : x ∉ (G.neighborFinset v₀).erase y := fun h => hxnot (Finset.mem_of_mem_erase h)
        have h1 : ∑ w ∈ G1.neighborFinset v₀, G1.degree w =
            ∑ w ∈ insert x ((G.neighborFinset v₀).erase y), G.degree w := by
          rw [hnb_v0]
          exact Finset.sum_congr rfl fun w _ => hG1_deg w
        rw [h1, Finset.sum_insert hx_not]
        have h2 := Finset.add_sum_erase (G.neighborFinset v₀) (fun w => G.degree w) hy
        omega
      have hle_y : G.degree y ≤ ∑ w ∈ G.neighborFinset v₀, G.degree w :=
        Finset.single_le_sum (f := fun w => G.degree w) (fun _ _ => Nat.zero_le _) hy
      have hsum_gt : ∑ w ∈ G.neighborFinset v₀, G.degree w < ∑ w ∈ G1.neighborFinset v₀, G1.degree w := by
        omega
      have hsum_le_nn : ∑ w ∈ G1.neighborFinset v₀, G1.degree w ≤ n * n := by
        calc ∑ w ∈ G1.neighborFinset v₀, G1.degree w
            ≤ ∑ _w ∈ G1.neighborFinset v₀, n :=
              Finset.sum_le_sum fun w _ => le_of_lt (by simpa using G1.degree_lt_card_verts w)
          _ = (G1.neighborFinset v₀).card * n := by simp
          _ ≤ n * n := Nat.mul_le_mul_right n (by simpa using Finset.card_le_univ (G1.neighborFinset v₀))
      have hk1 : n * n - ∑ w ∈ G1.neighborFinset v₀, G1.degree w ≤ k := by omega
      obtain ⟨G', _, hG'_deg, hG'_HH⟩ := exists_hh_realization v₀ k G1 hk1
      exact ⟨G', inferInstance, fun a => (hG'_deg a).trans (hG1_deg a), hG'_HH⟩

/-- Havel–Hakimi reduction preserves `IsGraphic`. -/
private lemma isGraphic_hh_step {d : ℕ} {rest : List ℕ} (hs : IsGraphic (d :: rest)) :
    IsGraphic (havelHakimiStep (d :: rest)) := by
  classical
  rcases hs with ⟨hsorted, G0, _, hG0⟩
  have hd_mem : d ∈ ((degSeq G0 : List ℕ) : Multiset ℕ) := by
    rw [hG0]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..)
  rw [degSeq_coe] at hd_mem
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hd_mem
  obtain ⟨v₀, hv₀⟩ := hd_mem
  obtain ⟨G, _, hG_deg, hHH_prop⟩ :=
    exists_hh_realization v₀ ((d :: rest).length * (d :: rest).length) G0 (Nat.sub_le _ _)
  have hG_v0 : G.degree v₀ = d := by rw [hG_deg, hv₀]
  set S : Set (Fin (d :: rest).length) := {w | w ≠ v₀}
  set H := G.induce S
  have hH_graph := degSeq_isGraphic H
  suffices hH_eq : degSeq H = havelHakimiStep (d :: rest) by rwa [hH_eq] at hH_graph
  have hrest_coe : (rest : Multiset ℕ) = (Finset.univ.erase v₀).val.map (fun v => G.degree v) := by
    have hdeg_eq : degSeq G = degSeq G0 := by
      apply sortedDesc_eq_of_perm (degSeq_sorted G) (degSeq_sorted G0)
      rw [← Multiset.coe_eq_coe, degSeq_coe, degSeq_coe]
      congr 1; funext x; exact hG_deg x
    have h1 : ((d :: rest : List ℕ) : Multiset ℕ) = Finset.univ.val.map (fun v => G.degree v) :=
      (congrArg (fun l : List ℕ => (l : Multiset ℕ)) (hdeg_eq.trans hG0).symm).trans (degSeq_coe G)
    have h2 : Finset.univ.val = v₀ ::ₘ (Finset.univ.erase v₀).val := by
      have := Finset.insert_val_of_notMem (Finset.notMem_erase v₀ Finset.univ)
      rw [Finset.insert_erase (Finset.mem_univ v₀)] at this
      exact this
    rw [h2, Multiset.map_cons, hG_v0] at h1
    exact (Multiset.cons_inj_right d).mp h1
  set A : Finset (Fin (d :: rest).length) := G.neighborFinset v₀
  set B : Finset (Fin (d :: rest).length) := (Finset.univ.erase v₀) \ A
  have hA_sub : A ⊆ Finset.univ.erase v₀ := fun w hw =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G v₀ w).mp hw)).symm, Finset.mem_univ _⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_val : (Finset.univ.erase v₀).val = A.val + B.val := by
    have h1 : A.disjUnion B hAB_disj = Finset.univ.erase v₀ := by
      rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset hA_sub]
    exact (congrArg Finset.val h1).symm
  have hA_card : A.card = d := by rw [card_neighborFinset_eq_degree, hG_v0]
  set LA := (A.val.map fun w => G.degree w).sort (· ≥ ·)
  set LB := (B.val.map fun w => G.degree w).sort (· ≥ ·)
  have hLA_len : LA.length = d := by
    have h1 : (LA : Multiset ℕ).card = (A.val.map fun w => G.degree w).card :=
      congrArg Multiset.card (Multiset.sort_eq (A.val.map fun w => G.degree w) (· ≥ ·))
    rw [Multiset.coe_card, Multiset.card_map] at h1
    exact h1.trans hA_card
  have hrest_eq_append : rest = LA ++ LB := by
    apply sortedDesc_eq_of_perm (List.pairwise_cons.mp hsorted).2
    · unfold SortedDesc
      rw [List.pairwise_append]
      refine ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
      intro a ha b hb
      have ha' : a ∈ A.val.map (fun w => G.degree w) := by
        rw [← Multiset.sort_eq (A.val.map fun w => G.degree w) (· ≥ ·)]; exact Multiset.mem_coe.mpr ha
      have hb' : b ∈ B.val.map (fun w => G.degree w) := by
        rw [← Multiset.sort_eq (B.val.map fun w => G.degree w) (· ≥ ·)]; exact Multiset.mem_coe.mpr hb
      simp only [Multiset.mem_map, Finset.mem_val] at ha' hb'
      rcases ha' with ⟨y, hy, rfl⟩
      rcases hb' with ⟨x, hx, rfl⟩
      simp only [B, Finset.mem_sdiff, Finset.mem_erase] at hx
      exact hHH_prop y hy x hx.1.1 hx.2
    · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
          hrest_coe, hAB_val, Multiset.map_add]
  have hsplit_eq : rest.splitAt d = (LA, LB) := by
    rw [List.splitAt_eq, hrest_eq_append, List.take_left' hLA_len, List.drop_left' hLA_len]
  have hHH_eq : havelHakimiStep (d :: rest) = sortDesc (LA.map (· - 1) ++ LB) := by
    simp only [havelHakimiStep, sortDesc, hsplit_eq]
  rw [hHH_eq]
  apply sortedDesc_eq_of_perm (degSeq_sorted H) (sortDesc_sorted _)
  refine List.Perm.trans ?_ (sortDesc_perm _).symm
  rw [← Multiset.coe_eq_coe, degSeq_coe]
  have hH_deg : ∀ x : S, H.degree x = if x.1 ∈ A then G.degree x.1 - 1 else G.degree x.1 := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hcard_map : (H.neighborFinset x).card = ((G.neighborFinset x.1).erase v₀).card := by
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy; simp only [mem_neighborFinset, Finset.mem_erase] at hy ⊢; exact ⟨y.2, hy⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro y hy; simp only [Finset.mem_erase, mem_neighborFinset] at hy
        exact ⟨⟨y, hy.1⟩, by simpa [H] using hy.2, rfl⟩
    rw [hcard_map]
    split_ifs with hxA
    · have hvmem : v₀ ∈ G.neighborFinset x.1 :=
        (mem_neighborFinset G x.1 v₀).mpr ((mem_neighborFinset G v₀ x.1).mp hxA).symm
      rw [Finset.card_erase_of_mem hvmem]
    · have hvnot : v₀ ∉ G.neighborFinset x.1 := fun h =>
        hxA ((mem_neighborFinset G v₀ x.1).mpr ((mem_neighborFinset G x.1 v₀).mp h).symm)
      rw [Finset.erase_eq_of_notMem hvnot]
  have hH_coe : Finset.univ.val.map (fun x : S => H.degree x) =
      (A.val.map fun w => G.degree w - 1) + (B.val.map fun w => G.degree w) := by
    have hbij : Finset.univ.val.map (fun x : S => H.degree x) =
        (Finset.univ.erase v₀).val.map (fun w => if w ∈ A then G.degree w - 1 else G.degree w) := by
      have heq : (Finset.univ : Finset S).val.map Subtype.val = (Finset.univ.erase v₀).val := by
        have : (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ = Finset.univ.erase v₀ := by
          ext w; simp [S]
        simpa [Finset.map_val] using congrArg Finset.val this
      rw [← heq, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => hH_deg x
    rw [hbij, hAB_val, Multiset.map_add]
    congr 1
    · refine Multiset.map_congr rfl fun w hw => by simp [Finset.mem_val.mp hw]
    · refine Multiset.map_congr rfl fun w hw => ?_
      have hw' : w ∈ B := Finset.mem_val.mp hw
      have hnotA : w ∉ A := (Finset.mem_sdiff.mp hw').2
      simp [hnotA]
  have hLA_map : ((LA.map (· - 1) : List ℕ) : Multiset ℕ) = A.val.map (fun w => G.degree w - 1) := by
    rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]; rfl
  have hLB_coe : (LB : Multiset ℕ) = B.val.map (fun w => G.degree w) := Multiset.sort_eq _ _
  rw [hH_coe, ← hLA_map, ← hLB_coe, Multiset.coe_add]

/-! ### Part 4B: `decTop`, `incVal`, `decVal`, dominance order, elimination sequences, and Triesch's theorem -/

private def decTop (d : ℕ) (s : List ℕ) : List ℕ :=
  sortDesc ((s.take d).map (· - 1) ++ s.drop d)

private lemma havelHakimiStep_eq_decTop (d : ℕ) (rest : List ℕ) :
    havelHakimiStep (d :: rest) = decTop d rest := by
  simp [havelHakimiStep, decTop, sortDesc, List.splitAt_eq]

private lemma decTop_sorted (d : ℕ) (s : List ℕ) : SortedDesc (decTop d s) :=
  sortDesc_sorted _

private lemma decTop_length (d : ℕ) (s : List ℕ) : (decTop d s).length = s.length := by
  unfold decTop
  rw [(sortDesc_perm _).length_eq, List.length_append, List.length_map, List.length_take,
      List.length_drop]
  omega

private lemma decTop_coe (d : ℕ) (s : List ℕ) :
    ((decTop d s : List ℕ) : Multiset ℕ) =
      ((s.take d).map (· - 1) : Multiset ℕ) + (s.drop d : Multiset ℕ) := by
  unfold decTop
  rw [Multiset.coe_eq_coe.mpr (sortDesc_perm _), Multiset.coe_add]

private lemma decTop_zero {s : List ℕ} (hs : SortedDesc s) : decTop 0 s = s := by
  unfold decTop
  simpa using sortDesc_eq_self hs

private def incVal (s : List ℕ) (v : ℕ) : List ℕ :=
  sortDesc (s.erase v ++ [v + 1])

private def decVal (s : List ℕ) (v : ℕ) : List ℕ :=
  sortDesc (s.erase v ++ [v - 1])

private lemma incVal_sorted (s : List ℕ) (v : ℕ) : SortedDesc (incVal s v) := sortDesc_sorted _
private lemma decVal_sorted (s : List ℕ) (v : ℕ) : SortedDesc (decVal s v) := sortDesc_sorted _

private lemma incVal_coe (s : List ℕ) (v : ℕ) :
    ((incVal s v : List ℕ) : Multiset ℕ) = (v + 1) ::ₘ (s : Multiset ℕ).erase v := by
  unfold incVal
  rw [Multiset.coe_eq_coe.mpr (sortDesc_perm _), ← Multiset.coe_add, ← Multiset.coe_erase]
  change (s : Multiset ℕ).erase v + ((v + 1) ::ₘ 0) = _
  rw [add_comm]
  simp

private lemma decVal_coe (s : List ℕ) (v : ℕ) :
    ((decVal s v : List ℕ) : Multiset ℕ) = (v - 1) ::ₘ (s : Multiset ℕ).erase v := by
  unfold decVal
  rw [Multiset.coe_eq_coe.mpr (sortDesc_perm _), ← Multiset.coe_add, ← Multiset.coe_erase]
  change (s : Multiset ℕ).erase v + ((v - 1) ::ₘ 0) = _
  rw [add_comm]
  simp

private lemma incVal_length {s : List ℕ} {v : ℕ} (hv : v ∈ s) : (incVal s v).length = s.length := by
  have h := congrArg Multiset.card (incVal_coe s v)
  rw [Multiset.coe_card, Multiset.card_cons, Multiset.card_erase_of_mem (Multiset.mem_coe.mpr hv),
      Multiset.coe_card, Nat.pred_eq_sub_one] at h
  have hpos : 0 < s.length := List.length_pos_of_mem hv
  omega

private lemma decVal_length {s : List ℕ} {v : ℕ} (hv : v ∈ s) : (decVal s v).length = s.length := by
  have h := congrArg Multiset.card (decVal_coe s v)
  rw [Multiset.coe_card, Multiset.card_cons, Multiset.card_erase_of_mem (Multiset.mem_coe.mpr hv),
      Multiset.coe_card, Nat.pred_eq_sub_one] at h
  have hpos : 0 < s.length := List.length_pos_of_mem hv
  omega

private lemma incVal_sum {s : List ℕ} {v : ℕ} (hv : v ∈ s) : (incVal s v).sum = s.sum + 1 := by
  have h := congrArg Multiset.sum (incVal_coe s v)
  rw [Multiset.sum_coe, Multiset.sum_cons] at h
  have h2 := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hv))
  rw [Multiset.sum_cons, Multiset.sum_coe] at h2
  omega

private lemma decVal_sum {s : List ℕ} {v : ℕ} (hv : v ∈ s) (hv1 : 1 ≤ v) :
    (decVal s v).sum + 1 = s.sum := by
  have h := congrArg Multiset.sum (decVal_coe s v)
  rw [Multiset.sum_coe, Multiset.sum_cons] at h
  have h2 := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hv))
  rw [Multiset.sum_cons, Multiset.sum_coe] at h2
  omega

private lemma incVal_decVal_eq {s : List ℕ} (hs : SortedDesc s) {v : ℕ} (hv : v ∈ s) (hv1 : 1 ≤ v) :
    incVal (decVal s v) (v - 1) = s := by
  apply sortedDesc_eq_of_perm (incVal_sorted _ _) hs
  rw [← Multiset.coe_eq_coe, incVal_coe, decVal_coe, Multiset.erase_cons_head,
      Nat.sub_add_cancel hv1, Multiset.cons_erase (Multiset.mem_coe.mpr hv)]

private lemma incVal_decVal_succ_eq {s : List ℕ} (hs : SortedDesc s) {v : ℕ}
    (hv1 : v + 1 ∈ s) :
    incVal (decVal s (v + 1)) v = s := by
  apply sortedDesc_eq_of_perm (incVal_sorted _ _) hs
  rw [← Multiset.coe_eq_coe, incVal_coe, decVal_coe]
  simp only [Nat.add_sub_cancel]
  rw [Multiset.erase_cons_head, Multiset.cons_erase (Multiset.mem_coe.mpr hv1)]

private lemma incVal_cons_of_lt {c : ℕ} {rest : List ℕ} (hs : SortedDesc (c :: rest))
    {v : ℕ} (hlt : v < c) :
    incVal (c :: rest) v = c :: incVal rest v := by
  have hsorted_rhs : SortedDesc (c :: incVal rest v) := by
    unfold SortedDesc
    rw [List.pairwise_cons]
    refine ⟨?_, incVal_sorted rest v⟩
    intro x hx
    have hx' : x ∈ ((incVal rest v : List ℕ) : Multiset ℕ) := Multiset.mem_coe.mpr hx
    rw [incVal_coe, Multiset.mem_cons] at hx'
    rcases hx' with rfl | hx''
    · omega
    · exact (List.pairwise_cons.mp hs).1 x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx''))
  apply sortedDesc_eq_of_perm (incVal_sorted _ _) hsorted_rhs
  rw [← Multiset.coe_eq_coe, incVal_coe]
  change (v + 1) ::ₘ (c ::ₘ (rest : Multiset ℕ)).erase v = c ::ₘ ((incVal rest v : List ℕ) : Multiset ℕ)
  rw [incVal_coe, Multiset.erase_cons_tail _ (by omega), Multiset.cons_swap]

private lemma incVal_cons_self {c : ℕ} {rest : List ℕ} (hs : SortedDesc (c :: rest)) :
    incVal (c :: rest) c = (c + 1) :: rest := by
  have hsorted_rhs : SortedDesc ((c + 1) :: rest) := by
    unfold SortedDesc
    rw [List.pairwise_cons]
    refine ⟨fun x hx => Nat.le_succ_of_le ((List.pairwise_cons.mp hs).1 x hx),
            (List.pairwise_cons.mp hs).2⟩
  apply sortedDesc_eq_of_perm (incVal_sorted _ _) hsorted_rhs
  rw [← Multiset.coe_eq_coe, incVal_coe]
  change (c + 1) ::ₘ (c ::ₘ (rest : Multiset ℕ)).erase c = (c + 1) ::ₘ (rest : Multiset ℕ)
  rw [Multiset.erase_cons_head]

private lemma incVal_comm {s : List ℕ} {u v : ℕ} (hu : u ∈ s) (hv : v ∈ s.erase u) :
    incVal (incVal s u) v = incVal (incVal s v) u := by
  apply sortedDesc_eq_of_perm (incVal_sorted _ _) (incVal_sorted _ _)
  rw [← Multiset.coe_eq_coe, incVal_coe, incVal_coe, incVal_coe, incVal_coe]
  have hv_m : v ∈ (s : Multiset ℕ).erase u := by
    rw [Multiset.coe_erase]; exact Multiset.mem_coe.mpr hv
  have hu_m : u ∈ (s : Multiset ℕ) := Multiset.mem_coe.mpr hu
  set R := ((s : Multiset ℕ).erase u).erase v
  have hs_eq : (s : Multiset ℕ) = u ::ₘ v ::ₘ R := by
    rw [Multiset.cons_erase hv_m, Multiset.cons_erase hu_m]
  rw [hs_eq, Multiset.erase_cons_head]
  have h1 : ((u + 1) ::ₘ v ::ₘ R).erase v = (u + 1) ::ₘ R := by
    by_cases h : u + 1 = v
    · rw [h, Multiset.erase_cons_head]
    · rw [Multiset.erase_cons_tail _ h, Multiset.erase_cons_head]
  have h2 : (u ::ₘ v ::ₘ R).erase v = u ::ₘ R := by
    rw [Multiset.cons_swap, Multiset.erase_cons_head]
  have h3 : ((v + 1) ::ₘ u ::ₘ R).erase u = (v + 1) ::ₘ R := by
    by_cases h : v + 1 = u
    · rw [h, Multiset.erase_cons_head]
    · rw [Multiset.erase_cons_tail _ h, Multiset.erase_cons_head]
  rw [h1, h2, h3, Multiset.cons_swap]

private lemma decTop_succ {s : List ℕ} {d : ℕ} (hd : d < s.length) :
    decTop (d + 1) s = decVal (decTop d s) s[d] ∧ s[d] ∈ decTop d s := by
  have hmem_drop : s[d] ∈ s.drop d := by
    rw [List.drop_eq_getElem_cons hd]
    exact List.mem_cons_self ..
  have hmem_dec : s[d] ∈ decTop d s := by
    rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
    exact Or.inr (Multiset.mem_coe.mpr hmem_drop)
  refine ⟨?_, hmem_dec⟩
  apply sortedDesc_eq_of_perm (decTop_sorted _ _) (decVal_sorted _ _)
  rw [← Multiset.coe_eq_coe, decTop_coe, decVal_coe, decTop_coe]
  rw [List.take_succ_eq_append_getElem hd, List.map_append, List.map_singleton,
      List.drop_eq_getElem_cons hd]
  rw [← Multiset.coe_add]
  change (((s.take d).map (· - 1) : Multiset ℕ) + ((s[d] - 1) ::ₘ 0)) + (s.drop (d + 1) : Multiset ℕ) =
    (s[d] - 1) ::ₘ (((s.take d).map (· - 1) : Multiset ℕ) + (s[d] ::ₘ (s.drop (d + 1) : Multiset ℕ))).erase s[d]
  conv_rhs => rw [Multiset.add_cons, Multiset.erase_cons_head]
  simp only [Multiset.add_cons, Multiset.add_zero, Multiset.cons_add]

private lemma decTop_incVal {s : List ℕ} (hs : SortedDesc s) {d : ℕ} (hd : d ≤ s.length)
    (hpos : ∀ x ∈ s.take d, 1 ≤ x) {v : ℕ} (hv : v ∈ s) :
    if 0 < d ∧ ∀ h' : d - 1 < s.length, s[d - 1]'h' ≤ v then
      decTop d (incVal s v) = incVal (decTop d s) (v - 1) ∧ v - 1 ∈ decTop d s
    else
      decTop d (incVal s v) = incVal (decTop d s) v ∧ v ∈ decTop d s := by
  split_ifs with hcond
  · rcases hcond with ⟨hd_pos, hge⟩
    have hd1_lt : d - 1 < s.length := by omega
    have hsd_le_v : s[d - 1]'hd1_lt ≤ v := hge hd1_lt
    -- v ∈ s.take d (either v = s[d-1] ∈ s.take d, or v > s[d-1] so v ∉ s.drop d)
    have hv_take : v ∈ s.take d := by
      rcases eq_or_lt_of_le hsd_le_v with heq | hlt
      · rw [← heq]
        rw [List.mem_iff_getElem]
        exact ⟨d - 1, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      · have hsplit := List.take_append_drop d s
        rw [← hsplit, List.mem_append] at hv
        rcases hv with h1 | h2
        · exact h1
        · rw [List.mem_iff_getElem] at h2
          rcases h2 with ⟨j, hj, rfl⟩
          simp only [List.getElem_drop] at hlt
          have hdj : d + j < s.length := by rw [List.length_drop] at hj; omega
          have hanti := sortedDesc_getElem_antitone hs hd1_lt hdj (by omega)
          omega
    have hv1 : 1 ≤ v := hpos v hv_take
    have hv_dec : v - 1 ∈ decTop d s := by
      rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
      exact Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hv_take))
    -- Show incVal s v = incVal (s.take d) v ++ s.drop d
    have hinc_split : incVal s v = incVal (s.take d) v ++ s.drop d := by
      have hsorted_rhs : SortedDesc (incVal (s.take d) v ++ s.drop d) := by
        unfold SortedDesc
        rw [List.pairwise_append]
        refine ⟨incVal_sorted _ _, hs.sublist (List.drop_sublist d s), ?_⟩
        intro a ha b hb
        have hb_le : b ≤ s[d - 1]'hd1_lt := by
          rw [List.mem_iff_getElem] at hb
          rcases hb with ⟨j, hj, rfl⟩
          rw [List.getElem_drop]
          exact sortedDesc_getElem_antitone hs hd1_lt (by rw [List.length_drop] at hj; omega) (by omega)
        have ha_ge : s[d - 1]'hd1_lt ≤ a := by
          have ha' : a ∈ ((incVal (s.take d) v : List ℕ) : Multiset ℕ) := Multiset.mem_coe.mpr ha
          rw [incVal_coe, Multiset.mem_cons] at ha'
          rcases ha' with rfl | ha''
          · omega
          · have ha_take : a ∈ s.take d := Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha'')
            rw [List.mem_iff_getElem] at ha_take
            rcases ha_take with ⟨i, hi, rfl⟩
            rw [List.getElem_take]
            have hi' : i < d := by rw [List.length_take] at hi; omega
            exact sortedDesc_getElem_antitone hs (by omega) hd1_lt (by omega)
        exact le_trans hb_le ha_ge
      apply sortedDesc_eq_of_perm (incVal_sorted _ _) hsorted_rhs
      rw [← Multiset.coe_eq_coe, incVal_coe, ← Multiset.coe_add, incVal_coe, Multiset.cons_add]
      congr 1
      have hsplit_m : (s : Multiset ℕ) = (s.take d : Multiset ℕ) + (s.drop d : Multiset ℕ) := by
        rw [Multiset.coe_add, List.take_append_drop]
      rw [hsplit_m, Multiset.erase_add_left_pos _ (Multiset.mem_coe.mpr hv_take)]
    have hlen_left : (incVal (s.take d) v).length = d := by
      rw [incVal_length hv_take, List.length_take]; omega
    refine ⟨?_, hv_dec⟩
    apply sortedDesc_eq_of_perm (decTop_sorted _ _) (incVal_sorted _ _)
    rw [← Multiset.coe_eq_coe, decTop_coe, incVal_coe, decTop_coe, hinc_split,
        List.take_left' hlen_left, List.drop_left' hlen_left]
    have hmap_inc : (((incVal (s.take d) v).map (· - 1) : List ℕ) : Multiset ℕ) =
        v ::ₘ (((s.take d).map (· - 1) : List ℕ) : Multiset ℕ).erase (v - 1) := by
      rw [← Multiset.map_coe, incVal_coe, Multiset.map_cons, Nat.add_sub_cancel]
      congr 1
      have h1 : (s.take d : Multiset ℕ) = v ::ₘ (s.take d : Multiset ℕ).erase v :=
        (Multiset.cons_erase (Multiset.mem_coe.mpr hv_take)).symm
      have h2 := congrArg (Multiset.map (· - 1)) h1
      rw [Multiset.map_cons] at h2
      rw [← Multiset.map_coe, h2, Multiset.erase_cons_head]
    rw [hmap_inc, Multiset.cons_add, Nat.sub_add_cancel hv1,
        Multiset.erase_add_left_pos _ (Multiset.mem_coe.mpr (List.mem_map_of_mem hv_take))]
  · -- Case 2: d = 0 or v < s[d - 1]
    have hv_drop : v ∈ s.drop d := by
      by_cases hd0 : d = 0
      · subst hd0; simpa using hv
      · have hd1_lt : d - 1 < s.length := by omega
        have hv_lt : v < s[d - 1]'hd1_lt := by
          by_contra hge
          push Not at hge
          exact hcond ⟨by omega, fun _ => hge⟩
        have hsplit := List.take_append_drop d s
        rw [← hsplit, List.mem_append] at hv
        rcases hv with h1 | h2
        · rw [List.mem_iff_getElem] at h1
          rcases h1 with ⟨i, hi, hv_eq⟩
          rw [List.getElem_take] at hv_eq
          have hi' : i < s.length := by rw [List.length_take] at hi; omega
          have hi_d : i < d := by rw [List.length_take] at hi; omega
          have hanti := sortedDesc_getElem_antitone hs hi' hd1_lt (by omega)
          omega
        · exact h2
    have hv_dec : v ∈ decTop d s := by
      rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
      exact Or.inr (Multiset.mem_coe.mpr hv_drop)
    have hinc_split : incVal s v = s.take d ++ incVal (s.drop d) v := by
      have hsorted_rhs : SortedDesc (s.take d ++ incVal (s.drop d) v) := by
        unfold SortedDesc
        rw [List.pairwise_append]
        refine ⟨hs.sublist (List.take_sublist d s), incVal_sorted _ _, ?_⟩
        intro a ha b hb
        by_cases hd0 : d = 0
        · subst hd0; simp at ha
        · have hd1_lt : d - 1 < s.length := by omega
          have hv_lt : v < s[d - 1]'hd1_lt := by
            by_contra hge; push Not at hge; exact hcond ⟨by omega, fun _ => hge⟩
          have ha_ge : s[d - 1]'hd1_lt ≤ a := by
            rw [List.mem_iff_getElem] at ha
            rcases ha with ⟨i, hi, rfl⟩
            rw [List.getElem_take]
            have hi' : i < d := by rw [List.length_take] at hi; omega
            exact sortedDesc_getElem_antitone hs (by omega) hd1_lt (by omega)
          have hb_le : b ≤ s[d - 1]'hd1_lt := by
            have hb' : b ∈ ((incVal (s.drop d) v : List ℕ) : Multiset ℕ) := Multiset.mem_coe.mpr hb
            rw [incVal_coe, Multiset.mem_cons] at hb'
            rcases hb' with rfl | hb''
            · omega
            · have hb_drop : b ∈ s.drop d := Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hb'')
              rw [List.mem_iff_getElem] at hb_drop
              rcases hb_drop with ⟨j, hj, rfl⟩
              rw [List.getElem_drop]
              exact sortedDesc_getElem_antitone hs hd1_lt (by rw [List.length_drop] at hj; omega) (by omega)
          exact le_trans hb_le ha_ge
      apply sortedDesc_eq_of_perm (incVal_sorted _ _) hsorted_rhs
      rw [← Multiset.coe_eq_coe, incVal_coe, ← Multiset.coe_add, incVal_coe, Multiset.add_cons]
      congr 1
      have hsplit_m : (s : Multiset ℕ) = (s.take d : Multiset ℕ) + (s.drop d : Multiset ℕ) := by
        rw [Multiset.coe_add, List.take_append_drop]
      rw [hsplit_m, Multiset.erase_add_right_pos _ (Multiset.mem_coe.mpr hv_drop)]
    have hlen_left : (s.take d).length = d := by rw [List.length_take]; omega
    refine ⟨?_, hv_dec⟩
    apply sortedDesc_eq_of_perm (decTop_sorted _ _) (incVal_sorted _ _)
    rw [← Multiset.coe_eq_coe, decTop_coe, incVal_coe, decTop_coe, hinc_split,
        List.take_left' hlen_left, List.drop_left' hlen_left, incVal_coe, Multiset.add_cons,
        Multiset.erase_add_right_pos _ (Multiset.mem_coe.mpr hv_drop)]

/-! #### Dominance order and elimination sequence -/

private def Dom (π σ : List ℕ) : Prop :=
  π.length = σ.length ∧ π.sum = σ.sum ∧ ∀ k, (σ.take k).sum ≤ (π.take k).sum

private lemma Dom.refl (s : List ℕ) : Dom s s := ⟨rfl, rfl, fun _ => le_rfl⟩

private lemma Dom.trans {a b c : List ℕ} (h1 : Dom a b) (h2 : Dom b c) : Dom a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun k => le_trans (h2.2.2 k) (h1.2.2 k)⟩

private lemma Dom.cons {d : ℕ} {a b : List ℕ} (h : Dom a b) : Dom (d :: a) (d :: b) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k' => simp only [List.take_succ_cons, List.sum_cons]; have := h.2.2 k'; omega

private def elimSeq : List ℕ → List ℕ
  | [] => []
  | 0 :: s => 0 :: s
  | d :: rest => d :: elimSeq (havelHakimiStep (d :: rest))
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

private lemma elimSeq_nil : elimSeq [] = [] := by rw [elimSeq]
private lemma elimSeq_zero (s : List ℕ) : elimSeq (0 :: s) = 0 :: s := by rw [elimSeq]
private lemma elimSeq_succ (d : ℕ) (rest : List ℕ) :
    elimSeq ((d + 1) :: rest) = (d + 1) :: elimSeq (havelHakimiStep ((d + 1) :: rest)) := by
  rw [elimSeq]; exact Nat.succ_ne_zero d

private lemma residueAux_nil : residueAux [] = 0 := by unfold residueAux; rfl
private lemma residueAux_zero (s : List ℕ) : residueAux (0 :: s) = s.length + 1 := by
  unfold residueAux; simp; omega
private lemma residueAux_succ (d : ℕ) (rest : List ℕ) :
    residueAux ((d + 1) :: rest) = residueAux (havelHakimiStep ((d + 1) :: rest)) := by
  conv_lhs => unfold residueAux
  simp

private lemma elimSeq_length_aux : ∀ (n : ℕ) (s : List ℕ), s.length ≤ n → (elimSeq s).length = s.length
  | 0, s, hlen => by
    cases s with
    | nil => simp [elimSeq_nil]
    | cons _ _ => simp at hlen
  | n + 1, s, hlen => by
    cases s with
    | nil => simp [elimSeq_nil]
    | cons d rest =>
      cases d with
      | zero => simp [elimSeq_zero]
      | succ d' =>
        rw [elimSeq_succ, List.length_cons, List.length_cons]
        have hlen_hh : (havelHakimiStep ((d' + 1) :: rest)).length ≤ n := by
          rw [havelHakimiStep_length_cons]; simp at hlen; omega
        rw [elimSeq_length_aux n _ hlen_hh, havelHakimiStep_length_cons]

private lemma elimSeq_length (s : List ℕ) : (elimSeq s).length = s.length :=
  elimSeq_length_aux s.length s le_rfl

private lemma map_sub_one_sum : ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x) →
    (L.map (· - 1)).sum + L.length = L.sum
  | [], _ => by simp
  | x :: xs, hpos => by
    have hx1 : 1 ≤ x := hpos x (List.mem_cons_self ..)
    have hxs := map_sub_one_sum xs fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma elimSeq_sum : ∀ (n : ℕ) (s : List ℕ), s.length ≤ n → IsGraphic s →
    2 * (elimSeq s).sum = s.sum
  | 0, s, hlen, _ => by
    cases s with
    | nil => simp [elimSeq_nil]
    | cons _ _ => simp at hlen
  | n + 1, s, hlen, hgr => by
    cases s with
    | nil => simp [elimSeq_nil]
    | cons d rest =>
      cases d with
      | zero =>
        have hzero : ∀ x ∈ rest, x = 0 := fun x hx =>
          Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hgr.1).1 x hx)
        have hsum0 : rest.sum = 0 := List.sum_eq_zero_iff.mpr hzero
        simp [elimSeq_zero, hsum0]
      | succ d' =>
        have ⟨hd_le, hpos⟩ := isGraphic_head_le hgr
        have hhh_gr : IsGraphic (havelHakimiStep ((d' + 1) :: rest)) := isGraphic_hh_step hgr
        have hhh_len : (havelHakimiStep ((d' + 1) :: rest)).length ≤ n := by
          rw [havelHakimiStep_length_cons]; simp at hlen; omega
        have hIH := elimSeq_sum n (havelHakimiStep ((d' + 1) :: rest)) hhh_len hhh_gr
        have hhh_sum : (havelHakimiStep ((d' + 1) :: rest)).sum + (d' + 1) = rest.sum := by
          rw [havelHakimiStep_eq_decTop]
          have h1 := congrArg Multiset.sum (decTop_coe (d' + 1) rest)
          rw [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe] at h1
          have htake_sum := map_sub_one_sum (rest.take (d' + 1)) hpos
          have hlen_t : (rest.take (d' + 1)).length = d' + 1 := by rw [List.length_take]; omega
          have hsplit : (rest.take (d' + 1)).sum + (rest.drop (d' + 1)).sum = rest.sum := by
            rw [← List.sum_append, List.take_append_drop]
          omega
        rw [elimSeq_succ, List.sum_cons, List.sum_cons]
        omega

private lemma residueAux_le_length_aux : ∀ (n : ℕ) (s : List ℕ), s.length ≤ n → residueAux s ≤ s.length
  | 0, s, hlen => by
    cases s with
    | nil => simp [residueAux_nil]
    | cons _ _ => simp at hlen
  | n + 1, s, hlen => by
    cases s with
    | nil => simp [residueAux_nil]
    | cons d rest =>
      cases d with
      | zero => simp [residueAux_zero]
      | succ d' =>
        rw [residueAux_succ]
        have hlen_hh : (havelHakimiStep ((d' + 1) :: rest)).length ≤ n := by
          rw [havelHakimiStep_length_cons]; simp at hlen; omega
        have ih := residueAux_le_length_aux n _ hlen_hh
        rw [havelHakimiStep_length_cons] at ih
        simp only [List.length_cons]
        omega

private lemma residueAux_le_length (s : List ℕ) : residueAux s ≤ s.length :=
  residueAux_le_length_aux s.length s le_rfl

private lemma elimSeq_take_depth_sum_aux : ∀ (n : ℕ) (s : List ℕ), s.length ≤ n → SortedDesc s →
    ((elimSeq s).take (s.length - residueAux s)).sum = (elimSeq s).sum ∧
    ∀ i (hi : i < s.length - residueAux s), 1 ≤ (elimSeq s)[i]'(by rw [elimSeq_length]; omega)
  | 0, s, hlen, _ => by
    cases s with
    | nil => simp [elimSeq_nil, residueAux_nil]
    | cons _ _ => simp at hlen
  | n + 1, s, hlen, hs => by
    cases s with
    | nil => simp [elimSeq_nil, residueAux_nil]
    | cons d rest =>
      cases d with
      | zero =>
        have hzero : ∀ x ∈ rest, x = 0 := fun x hx =>
          Nat.eq_zero_of_le_zero ((List.pairwise_cons.mp hs).1 x hx)
        have hsum0 : rest.sum = 0 := List.sum_eq_zero_iff.mpr hzero
        simp [elimSeq_zero, residueAux_zero, hsum0]
      | succ d' =>
        have hhh_sorted : SortedDesc (havelHakimiStep ((d' + 1) :: rest)) := by
          rw [havelHakimiStep_eq_decTop]; exact decTop_sorted _ _
        have hlen_hh : (havelHakimiStep ((d' + 1) :: rest)).length = rest.length :=
          havelHakimiStep_length_cons (d' + 1) rest
        obtain ⟨ih_sum, ih_pos⟩ := elimSeq_take_depth_sum_aux n _ (by simp at hlen; omega) hhh_sorted
        have hres_le : residueAux (havelHakimiStep ((d' + 1) :: rest)) ≤ rest.length := by
          rw [← hlen_hh]; exact residueAux_le_length _
        have hsub : ((d' + 1) :: rest).length - residueAux ((d' + 1) :: rest) =
            (havelHakimiStep ((d' + 1) :: rest)).length -
              residueAux (havelHakimiStep ((d' + 1) :: rest)) + 1 := by
          rw [residueAux_succ, List.length_cons, hlen_hh]; omega
        refine ⟨?_, ?_⟩
        · rw [elimSeq_succ, hsub]
          simp only [List.take_succ_cons, List.sum_cons, ih_sum]
        · intro i hi
          simp only [elimSeq_succ]
          cases i with
          | zero => simp only [List.getElem_cons_zero]; omega
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact ih_pos i' (by omega)

private lemma elimSeq_take_depth_sum (s : List ℕ) (hs : SortedDesc s) :
    ((elimSeq s).take (s.length - residueAux s)).sum = (elimSeq s).sum ∧
    ∀ i (hi : i < s.length - residueAux s), 1 ≤ (elimSeq s)[i]'(by rw [elimSeq_length]; omega) :=
  elimSeq_take_depth_sum_aux s.length s le_rfl hs

private lemma dom_elimSeq_implies_residue_le {π σ : List ℕ}
    (hπ : SortedDesc π) (hσ : SortedDesc σ) (hdom : Dom (elimSeq π) (elimSeq σ)) :
    residueAux σ ≤ residueAux π := by
  have hlen : π.length = σ.length := by
    have := hdom.1
    rw [elimSeq_length, elimSeq_length] at this
    exact this
  set k := σ.length - residueAux σ
  have hσ_sum := (elimSeq_take_depth_sum σ hσ).1
  have ⟨hπ_sum, hπ_pos⟩ := elimSeq_take_depth_sum π hπ
  have htake_eq : ((elimSeq π).take k).sum = (elimSeq π).sum := by
    have h1 : (elimSeq σ).sum ≤ ((elimSeq π).take k).sum := by
      rw [← hσ_sum]; exact hdom.2.2 k
    have h2 : ((elimSeq π).take k).sum ≤ (elimSeq π).sum := by
      have := List.take_append_drop k (elimSeq π)
      have h3 := congrArg List.sum this
      rw [List.sum_append] at h3
      omega
    have h3 : (elimSeq π).sum = (elimSeq σ).sum := hdom.2.1
    omega
  have hk_ge : π.length - residueAux π ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk_lt_len : k < (elimSeq π).length := by rw [elimSeq_length]; omega
    have hpos_k : 1 ≤ (elimSeq π)[k]'hk_lt_len := hπ_pos k hlt
    have hsplit : ((elimSeq π).take k).sum + ((elimSeq π).drop k).sum = (elimSeq π).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hdrop_pos : 1 ≤ ((elimSeq π).drop k).sum := by
      rw [List.drop_eq_getElem_cons hk_lt_len, List.sum_cons]
      omega
    omega
  have hπ_le := residueAux_le_length π
  have hσ_le := residueAux_le_length σ
  omega

/-! #### Excess characterization of dominance and Muirhead decomposition -/

private def excess (s : List ℕ) (t : ℕ) : ℕ :=
  (s.map (fun x => x - t)).sum

private lemma excess_eq_of_perm {s₁ s₂ : List ℕ} (h : s₁.Perm s₂) (t : ℕ) :
    excess s₁ t = excess s₂ t := by
  unfold excess
  exact (h.map (fun x => x - t)).sum_eq

private lemma excess_cons (a : ℕ) (s : List ℕ) (t : ℕ) :
    excess (a :: s) t = (a - t) + excess s t := rfl

private lemma excess_append (s₁ s₂ : List ℕ) (t : ℕ) :
    excess (s₁ ++ s₂) t = excess s₁ t + excess s₂ t := by
  unfold excess
  rw [List.map_append, List.sum_append]

private lemma sum_map_sub_add_mul : ∀ (L : List ℕ) (t : ℕ),
    (∀ x ∈ L, t ≤ x) → (L.map (fun x => x - t)).sum + L.length * t = L.sum
  | [], _, _ => by simp
  | x :: xs, t, hge => by
    have hx : t ≤ x := hge x (List.mem_cons_self ..)
    have hxs := sum_map_sub_add_mul xs t fun y hy => hge y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private lemma sum_le_map_sub_add_mul : ∀ (L : List ℕ) (t : ℕ),
    L.sum ≤ (L.map (fun x => x - t)).sum + L.length * t
  | [], _ => by simp
  | x :: xs, t => by
    have hxs := sum_le_map_sub_add_mul xs t
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private lemma take_sum_eq_excess_add {s : List ℕ} (hs : SortedDesc s) {k : ℕ} (hk : k ≤ s.length) :
    let t := if h : k < s.length then s[k]'h else 0
    (s.take k).sum = excess s t + k * t := by
  intro t
  have hsplit : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
  have hex : excess s t = excess (s.take k) t + excess (s.drop k) t := by
    conv_lhs => rw [hsplit]
    exact excess_append _ _ _
  have htake_ge : ∀ x ∈ s.take k, t ≤ x := by
    intro x hx
    by_cases hlt : k < s.length
    · have ht : t = s[k]'hlt := dif_pos hlt
      rw [ht]
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi' : i < k := by rw [List.length_take] at hi; omega
      exact sortedDesc_getElem_antitone hs (by omega) hlt (by omega)
    · have ht : t = 0 := dif_neg hlt
      omega
  have hdrop_zero : excess (s.drop k) t = 0 := by
    unfold excess
    apply List.sum_eq_zero_iff.mpr
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    by_cases hlt : k < s.length
    · have ht : t = s[k]'hlt := dif_pos hlt
      rw [ht]
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      have hkj : k + j < s.length := by rw [List.length_drop] at hj; omega
      have hle := sortedDesc_getElem_antitone hs hlt hkj (by omega)
      omega
    · have hnil : s.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hx
      simp at hx
  have h1 := sum_map_sub_add_mul (s.take k) t htake_ge
  have hlen : (s.take k).length = k := by rw [List.length_take]; omega
  rw [hlen] at h1
  simp only [excess] at hex hdrop_zero ⊢
  omega

private lemma take_sum_le_excess_add (s : List ℕ) {k : ℕ} (hk : k ≤ s.length) (t : ℕ) :
    (s.take k).sum ≤ excess s t + k * t := by
  have h1 := sum_le_map_sub_add_mul (s.take k) t
  have hlen : (s.take k).length = k := by rw [List.length_take]; omega
  rw [hlen] at h1
  have hsplit : excess s t = excess (s.take k) t + excess (s.drop k) t := by
    conv_lhs => rw [← List.take_append_drop k s]
    exact excess_append _ _ _
  simp only [excess] at hsplit ⊢
  omega

private lemma dom_of_excess {π σ : List ℕ} (hπ : SortedDesc π)
    (hlen : π.length = σ.length) (hsum : π.sum = σ.sum)
    (hex : ∀ t, excess σ t ≤ excess π t) : Dom π σ := by
  refine ⟨hlen, hsum, fun k => ?_⟩
  by_cases hk : k ≤ π.length
  · set t := if h : k < π.length then π[k]'h else 0
    have h1 : (π.take k).sum = excess π t + k * t := take_sum_eq_excess_add hπ hk
    have h2 : (σ.take k).sum ≤ excess σ t + k * t := take_sum_le_excess_add σ (by omega) t
    have h3 := hex t
    omega
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), hsum]

private lemma excess_incVal {s : List ℕ} {v : ℕ} (hv : v ∈ s) (t : ℕ) :
    excess (incVal s v) t = excess s t + (if t ≤ v then 1 else 0) := by
  have hperm : (incVal s v).Perm ((v + 1) :: s.erase v) := by
    rw [← Multiset.coe_eq_coe, incVal_coe, Multiset.coe_erase]
    rfl
  have hperm2 : s.Perm (v :: s.erase v) := by
    rw [← Multiset.coe_eq_coe]
    change (s : Multiset ℕ) = v ::ₘ (s.erase v : Multiset ℕ)
    rw [← Multiset.coe_erase]
    exact (Multiset.cons_erase (Multiset.mem_coe.mpr hv)).symm
  rw [excess_eq_of_perm hperm t, excess_eq_of_perm hperm2 t, excess_cons, excess_cons]
  split_ifs <;> omega

private lemma dom_incVal_of_le {s : List ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hle : b ≤ a) :
    Dom (incVal s a) (incVal s b) := by
  apply dom_of_excess (incVal_sorted s a)
  · rw [incVal_length ha, incVal_length hb]
  · rw [incVal_sum ha, incVal_sum hb]
  · intro t
    rw [excess_incVal ha t, excess_incVal hb t]
    split_ifs <;> omega

private lemma dom_of_robin_hood {s : List ℕ} (hs : SortedDesc s) {u v : ℕ}
    (hu : u ∈ s) (hv : v ∈ s.erase u) (hgap : v + 2 ≤ u) :
    Dom s (incVal (decVal s u) v) := by
  have hv_dec : v ∈ decVal s u := by
    rw [← Multiset.mem_coe, decVal_coe, Multiset.mem_cons]
    exact Or.inr (by rw [Multiset.coe_erase]; exact Multiset.mem_coe.mpr hv)
  have hu1_dec : u - 1 ∈ decVal s u := by
    rw [← Multiset.mem_coe, decVal_coe]
    exact Multiset.mem_cons_self _ _
  have heq : incVal (decVal s u) (u - 1) = s := incVal_decVal_eq hs hu (by omega)
  conv_lhs => rw [← heq]
  exact dom_incVal_of_le hu1_dec hv_dec (by omega)

private def sumSq (s : List ℕ) : ℕ :=
  (s.map (fun x => x * x)).sum

private lemma sumSq_eq_of_perm {s₁ s₂ : List ℕ} (h : s₁.Perm s₂) : sumSq s₁ = sumSq s₂ :=
  (h.map (fun x => x * x)).sum_eq

private lemma sumSq_robin_hood_lt {s : List ℕ} {u v : ℕ}
    (hu : u ∈ s) (hv : v ∈ s.erase u) (hgap : v + 2 ≤ u) :
    sumSq (incVal (decVal s u) v) < sumSq s := by
  have hu_m : u ∈ (s : Multiset ℕ) := Multiset.mem_coe.mpr hu
  have hv_m : v ∈ (s : Multiset ℕ).erase u := by
    rw [Multiset.coe_erase]; exact Multiset.mem_coe.mpr hv
  set R := ((s : Multiset ℕ).erase u).erase v
  have hs_m : (s : Multiset ℕ) = u ::ₘ v ::ₘ R := by
    rw [Multiset.cons_erase hv_m, Multiset.cons_erase hu_m]
  have hdec_m : ((decVal s u : List ℕ) : Multiset ℕ) = (u - 1) ::ₘ v ::ₘ R := by
    rw [decVal_coe, hs_m, Multiset.erase_cons_head]
  have htau_m : ((incVal (decVal s u) v : List ℕ) : Multiset ℕ) = (v + 1) ::ₘ (u - 1) ::ₘ R := by
    rw [incVal_coe, hdec_m]
    have hne : u - 1 ≠ v := by omega
    rw [Multiset.erase_cons_tail _ hne, Multiset.erase_cons_head]
  rcases Quotient.exists_rep R with ⟨r, hr⟩
  have hperm_s : s.Perm (u :: v :: r) := by
    rw [← Multiset.coe_eq_coe, hs_m, ← hr]; rfl
  have hperm_tau : (incVal (decVal s u) v).Perm ((v + 1) :: (u - 1) :: r) := by
    rw [← Multiset.coe_eq_coe, htau_m, ← hr]; rfl
  rw [sumSq_eq_of_perm hperm_s, sumSq_eq_of_perm hperm_tau]
  unfold sumSq
  simp only [List.map_cons, List.sum_cons]
  have hsq : (v + 1) * (v + 1) + (u - 1) * (u - 1) < u * u + v * v := by
    have : u = (u - 1) + 1 := by omega
    nlinarith
  omega

private lemma take_sum_set_eq {s : List ℕ} {i : ℕ} (hi : i < s.length) (x : ℕ) (k : ℕ) :
    ((s.set i x).take k).sum + (if i < k then s[i]'hi else 0) =
    (s.take k).sum + (if i < k then x else 0) := by
  induction s generalizing i k with
  | nil => simp at hi
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases i with
      | zero => simp [List.set, List.take_succ_cons, List.sum_cons]; omega
      | succ i' =>
        simp only [List.set, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
        have hih := ih (i := i') (by simp at hi; omega) k'
        have hiff : i' + 1 < k' + 1 ↔ i' < k' := by omega
        simp only [hiff]
        omega

private lemma dom_decomp {π σ : List ℕ} (hπ : SortedDesc π) (hσ : SortedDesc σ)
    (hdom : Dom π σ) (hne : π ≠ σ) :
    ∃ (i j : ℕ) (hi : i < π.length) (hj : j < π.length),
      i < j ∧ π[j]'hj + 2 ≤ π[i]'hi ∧
      (∀ k (hk : k < π.length), i < k → π[k]'hk < π[i]'hi) ∧
      let τ := incVal (decVal π (π[i]'hi)) (π[j]'hj)
      τ = (π.set i (π[i]'hi - 1)).set j (π[j]'hj + 1) ∧
      Dom π τ ∧ Dom τ σ ∧ sumSq τ < sumSq π := by
  classical
  have hlen : π.length = σ.length := hdom.1
  have hsum : π.sum = σ.sum := hdom.2.1
  -- Step 1: Find first index a where π[a] ≠ σ[a]
  have hex_diff : ∃ k, ∃ (hk : k < π.length), π[k]'hk ≠ σ[k]'(by omega) := by
    by_contra hall
    push Not at hall
    apply hne
    exact List.ext_getElem hlen fun k hk1 hk2 => hall k hk1
  set a := Nat.find hex_diff
  have ha_spec : ∃ (ha : a < π.length), π[a]'ha ≠ σ[a]'(by omega) := Nat.find_spec hex_diff
  obtain ⟨ha, ha_ne⟩ := ha_spec
  have ha_min : ∀ k (hk : k < a), π[k]'(by omega) = σ[k]'(by omega) := by
    intro k hk
    by_contra hne_k
    exact Nat.find_min hex_diff hk ⟨by omega, hne_k⟩
  have htake_a : π.take a = σ.take a := by
    apply List.ext_getElem (by rw [List.length_take, List.length_take]; omega)
    intro k hk1 hk2
    rw [List.getElem_take, List.getElem_take]
    have hk_lt : k < a := by rw [List.length_take] at hk1; omega
    exact ha_min k hk_lt
  have hσa_lt : σ[a]'(by omega) < π[a]'ha := by
    have h1 := hdom.2.2 (a + 1)
    rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem (by omega : a < σ.length),
        List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton, htake_a] at h1
    omega
  -- Step 2: Find smallest index j0 > a with π[j0] < σ[j0]
  have hex_j0 : ∃ k, a < k ∧ ∃ (hk : k < π.length), π[k]'hk < σ[k]'(by omega) := by
    by_contra hall
    push Not at hall
    -- Then ∀ k < π.length, σ[k] ≤ π[k], and σ[a] < π[a], contradicting π.sum = σ.sum
    have hge_all : ∀ k (hk : k < π.length), σ[k]'(by omega) ≤ π[k]'hk := by
      intro k hk
      rcases lt_trichotomy k a with hlt | rfl | hgt
      · exact le_of_eq (ha_min k hlt).symm
      · omega
      · exact hall k hgt hk
    have hsum_lt : ∀ m (hm : m ≤ π.length), (σ.take m).sum + (if a < m then 1 else 0) ≤ (π.take m).sum := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        rw [List.take_succ_eq_append_getElem (by omega : m < σ.length),
            List.take_succ_eq_append_getElem (by omega : m < π.length),
            List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton]
        have hkm := hge_all m (by omega)
        by_cases hma : m = a
        · subst hma; simp only [lt_irrefl, ↓reduceIte, lt_add_iff_pos_right, Nat.zero_lt_one] at ih' ⊢; omega
        · split_ifs at ih' ⊢ <;> omega
    have := hsum_lt π.length le_rfl
    rw [List.take_of_length_le le_rfl, List.take_of_length_le (by omega : σ.length ≤ π.length)] at this
    simp only [ha, ↓reduceIte] at this
    omega
  set j0 := Nat.find hex_j0
  obtain ⟨ha_lt_j0, hj0, hj0_lt⟩ := Nat.find_spec hex_j0
  have hj0_min : ∀ k (hk : k < j0), a < k → σ[k]'(by omega) ≤ π[k]'(by omega) := by
    intro k hk hgt
    by_contra hlt2
    push Not at hlt2
    exact Nat.find_min hex_j0 hk ⟨hgt, by omega, hlt2⟩
  -- Strict prefix inequality for all k with a < k ≤ j0
  have hstrict_prefix : ∀ k, a < k → k ≤ j0 → (σ.take k).sum < (π.take k).sum := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk'a : k' = a
      · subst hk'a
        rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem (by omega : a < σ.length),
            List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton, htake_a]
        omega
      · have hih := ih (by omega) (by omega)
        rw [List.take_succ_eq_append_getElem (by omega : k' < σ.length),
            List.take_succ_eq_append_getElem (by omega : k' < π.length),
            List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton]
        have hle := hj0_min k' (by omega) (by omega)
        omega
  -- Gap: π[j0] + 2 ≤ π[a]
  have ha_σ : a < σ.length := by omega
  have hj0_σ : j0 < σ.length := by omega
  have hσ_j0_le : σ[j0]'hj0_σ ≤ σ[a]'ha_σ :=
    sortedDesc_getElem_antitone hσ ha_σ hj0_σ (by omega)
  have hσa_lt' : σ[a]'ha_σ < π[a]'ha := hσa_lt
  have hj0_lt' : π[j0]'hj0 < σ[j0]'hj0_σ := hj0_lt
  have hgap0 : π[j0]'hj0 + 2 ≤ π[a]'ha := by omega
  -- Step 3: i = last index with π[i] = π[a] (find first index with π[k] < π[a], subtract 1)
  have hex_drop : ∃ k, ∃ (hk : k < π.length), π[k]'hk < π[a]'ha := ⟨j0, hj0, by omega⟩
  set k_drop := Nat.find hex_drop
  obtain ⟨hk_drop, hk_drop_lt⟩ := Nat.find_spec hex_drop
  have ha_lt_kdrop : a < k_drop := by
    by_contra hle; push Not at hle
    have := sortedDesc_getElem_antitone hπ hk_drop ha hle
    omega
  set i := k_drop - 1
  have hi : i < π.length := by omega
  have ha_le_i : a ≤ i := by omega
  have hi_eq : π[i]'hi = π[a]'ha := by
    have hle : π[i]'hi ≤ π[a]'ha := sortedDesc_getElem_antitone hπ ha hi ha_le_i
    have hnot : ¬ (π[i]'hi < π[a]'ha) := by
      intro hlt
      exact Nat.find_min hex_drop (by omega : i < k_drop) ⟨hi, hlt⟩
    omega
  have hi_last : ∀ k (hk : k < π.length), i < k → π[k]'hk < π[i]'hi := by
    intro k hk hgt
    have hkd : k_drop ≤ k := by omega
    have h1 : π[k]'hk ≤ π[k_drop]'hk_drop := sortedDesc_getElem_antitone hπ hk_drop hk hkd
    rw [hi_eq]; exact lt_of_le_of_lt h1 hk_drop_lt
  -- Step 4: j = first index with π[j] = π[j0]
  have hex_j : ∃ k, ∃ (hk : k < π.length), π[k]'hk = π[j0]'hj0 := ⟨j0, hj0, rfl⟩
  set j := Nat.find hex_j
  obtain ⟨hj, hj_eq⟩ := Nat.find_spec hex_j
  have hj_le_j0 : j ≤ j0 := Nat.find_min' hex_j ⟨hj0, rfl⟩
  have hi_lt_j : i < j := by
    by_contra hle; push Not at hle
    have := sortedDesc_getElem_antitone hπ hj hi hle
    omega
  have hj_first : ∀ k (hk : k < π.length), k < j → π[j]'hj < π[k]'hk := by
    intro k hk hlt
    have hge : π[j]'hj ≤ π[k]'hk := sortedDesc_getElem_antitone hπ hk hj (by omega)
    have hne_k : π[k]'hk ≠ π[j0]'hj0 := by
      intro heq
      exact Nat.find_min hex_j hlt ⟨hk, heq⟩
    rw [hj_eq] at hge ⊢; omega
  have hgap : π[j]'hj + 2 ≤ π[i]'hi := by rw [hi_eq, hj_eq]; exact hgap0
  -- Step 5: Show L = (π.set i (π[i]-1)).set j (π[j]+1) is SortedDesc and equals τ
  set L := (π.set i (π[i]'hi - 1)).set j (π[j]'hj + 1)
  have hL_len : L.length = π.length := by simp [L]
  have hL_get : ∀ k (hk : k < π.length),
      L[k]'(by omega) = if k = j then π[j]'hj + 1 else if k = i then π[i]'hi - 1 else π[k]'hk := by
    intro k hk
    dsimp only [L]
    by_cases hkj : k = j
    · subst hkj; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      simp only [hkj, ↓reduceIte]
      by_cases hki : k = i
      · subst hki; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega)]
        simp [hki]
  have hL_sorted : SortedDesc L := by
    unfold SortedDesc
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    rw [hL_get p (by omega), hL_get q (by omega)]
    have hp' : p < π.length := by omega
    have hq' : q < π.length := by omega
    have hpq_orig := sortedDesc_getElem_antitone hπ hp' hq' (by omega)
    by_cases hpj : p = j
    · subst hpj
      have hqj : q ≠ j := by omega
      have hqi : q ≠ i := by omega
      simp only [↓reduceIte, hqj, hqi]
      have := sortedDesc_getElem_antitone hπ hj hq' (by omega)
      omega
    · by_cases hqj : q = j
      · subst hqj
        by_cases hpi : p = i
        · subst hpi; simp only [hpj, ↓reduceIte]; omega
        · simp only [hpj, hpi, ↓reduceIte]
          have := hj_first p hp' (by omega)
          omega
      · by_cases hpi : p = i
        · subst hpi
          have hqi : q ≠ i := by omega
          simp only [hpj, hqj, hqi, ↓reduceIte]
          have := hi_last q hq' (by omega)
          omega
        · by_cases hqi : q = i
          · subst hqi
            simp only [hpj, hqj, hpi, ↓reduceIte]
            have := sortedDesc_getElem_antitone hπ hp' hi (by omega)
            omega
          · simp only [hpj, hqj, hpi, hqi, ↓reduceIte]
            exact hpq_orig
  -- Multiset equality: L is a permutation of incVal (decVal π π[i]) π[j]
  have hu_mem : π[i]'hi ∈ π := List.getElem_mem hi
  have hv_erase : π[j]'hj ∈ π.erase (π[i]'hi) := by
    have hne_ij : π[j]'hj ≠ π[i]'hi := by omega
    rw [List.mem_erase_of_ne hne_ij]
    exact List.getElem_mem hj
  set τ := incVal (decVal π (π[i]'hi)) (π[j]'hj)
  have hL_perm_τ : L.Perm τ := by
    -- Show via Multiset: (π.set k x : Multiset ℕ) = x ::ₘ (π : Multiset ℕ).erase π[k]
    have hset_coe : ∀ (s : List ℕ) (k : ℕ) (hk : k < s.length) (x : ℕ),
        ((s.set k x : List ℕ) : Multiset ℕ) = x ::ₘ (s : Multiset ℕ).erase (s[k]'hk) := by
      intro s k hk x
      induction s generalizing k with
      | nil => simp at hk
      | cons b rest ih =>
        cases k with
        | zero => simp [List.set]
        | succ k' =>
          simp only [List.set, List.getElem_cons_succ]
          change b ::ₘ ((rest.set k' x : List ℕ) : Multiset ℕ) =
            x ::ₘ (b ::ₘ (rest : Multiset ℕ)).erase (rest[k']'(by simp at hk; omega))
          rw [ih k' (by simp at hk; omega)]
          have hmem : rest[k']'(by simp at hk; omega) ∈ (rest : Multiset ℕ) :=
            Multiset.mem_coe.mpr (List.getElem_mem _)
          by_cases hbe : rest[k']'(by simp at hk; omega) = b
          · rw [hbe, Multiset.erase_cons_head, Multiset.cons_swap]
            congr 1
            rw [← hbe, Multiset.cons_erase hmem]
          · rw [Multiset.erase_cons_tail _ (Ne.symm hbe), Multiset.cons_swap]
    rw [← Multiset.coe_eq_coe]
    dsimp only [τ, L]
    rw [incVal_coe, decVal_coe]
    have hj_len : j < (π.set i (π[i]'hi - 1)).length := by rw [List.length_set]; exact hj
    rw [hset_coe (π.set i (π[i]'hi - 1)) j hj_len (π[j]'hj + 1)]
    have hget_j : (π.set i (π[i]'hi - 1))[j]'hj_len = π[j]'hj := by
      rw [List.getElem_set_ne (by omega)]
    rw [hget_j, hset_coe π i hi (π[i]'hi - 1)]
  have hτ_eq_L : τ = L := sortedDesc_eq_of_perm (incVal_sorted _ _) hL_sorted hL_perm_τ.symm
  -- Step 6: Dom τ σ
  have hdom_τσ : Dom τ σ := by
    have hlen_τ : τ.length = σ.length := by rw [hτ_eq_L, hL_len, hlen]
    have hsum_τ : τ.sum = σ.sum := by
      have hv_dec : π[j]'hj ∈ decVal π (π[i]'hi) := by
        rw [← Multiset.mem_coe, decVal_coe, Multiset.mem_cons]
        exact Or.inr (by rw [Multiset.coe_erase]; exact Multiset.mem_coe.mpr hv_erase)
      have h1 := incVal_sum hv_dec
      have h2 := decVal_sum hu_mem (by omega)
      change (incVal (decVal π (π[i]'hi)) (π[j]'hj)).sum = σ.sum; omega
    refine ⟨hlen_τ, hsum_τ, fun k => ?_⟩
    rw [hτ_eq_L]
    dsimp only [L]
    have hj_len' : j < (π.set i (π[i]'hi - 1)).length := by rw [List.length_set]; exact hj
    have h1 := take_sum_set_eq (s := π.set i (π[i]'hi - 1)) (i := j) hj_len' (π[j]'hj + 1) k
    have hget_j : (π.set i (π[i]'hi - 1))[j]'hj_len' = π[j]'hj := by rw [List.getElem_set_ne (by omega)]
    rw [hget_j] at h1
    have h2 := take_sum_set_eq (s := π) (i := i) hi (π[i]'hi - 1) k
    have hdom_k := hdom.2.2 k
    by_cases hki : i < k
    · by_cases hkj : j < k
      · simp only [hki, hkj, ↓reduceIte] at h1 h2; omega
      · simp only [hki, hkj, ↓reduceIte] at h1 h2
        have hstr := hstrict_prefix k (by omega) (by omega)
        omega
    · have hkj : ¬ j < k := by omega
      simp only [hki, hkj, ↓reduceIte] at h1 h2
      omega
  exact ⟨i, j, hi, hj, hi_lt_j, hgap, hi_last, hτ_eq_L,
    dom_of_robin_hood hπ hu_mem hv_erase hgap, hdom_τσ, sumSq_robin_hood_lt hu_mem hv_erase hgap⟩

/-! #### Triesch's Dominance Theorem via the `GoodPlusTwo` invariant -/

private lemma sortedDesc_getElem_ge_of_sub {s : List ℕ} (hs : SortedDesc s)
    {sub : Multiset ℕ} (hsub : sub ≤ (s : Multiset ℕ)) {k c : ℕ}
    (hcard : k + 1 ≤ sub.card) (hge : ∀ x ∈ sub, c ≤ x) :
    ∃ (hk : k < s.length), c ≤ s[k]'hk := by
  have hk_lt : k < s.length := by
    have := Multiset.card_le_card hsub
    rw [Multiset.coe_card] at this
    omega
  refine ⟨hk_lt, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub_filt : (sub.filter (fun x => c ≤ x)).card = sub.card := by
    rw [Multiset.filter_eq_self.mpr (fun x hx => hge x hx)]
  have hsplit : (s : Multiset ℕ) = (s.take k : Multiset ℕ) + (s.drop k : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have hdrop_filt : ((s.drop k : Multiset ℕ).filter (fun x => c ≤ x)) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx
    have hx' : x ∈ s.drop k := Multiset.mem_coe.mp hx
    rw [List.mem_iff_getElem] at hx'
    rcases hx' with ⟨j, hj, rfl⟩
    rw [List.getElem_drop]
    have hkj : k + j < s.length := by rw [List.length_drop] at hj; omega
    have hle := sortedDesc_getElem_antitone hs hk_lt hkj (by omega)
    omega
  have hle_card : (sub.filter (fun x => c ≤ x)).card ≤ ((s : Multiset ℕ).filter (fun x => c ≤ x)).card :=
    Multiset.card_le_card (Multiset.filter_le_filter _ hsub)
  rw [hsplit, Multiset.filter_add, hdrop_filt, add_zero] at hle_card
  have htake_le : ((s.take k : Multiset ℕ).filter (fun x => c ≤ x)).card ≤ (s.take k).length := by
    calc ((s.take k : Multiset ℕ).filter (fun x => c ≤ x)).card
        ≤ (s.take k : Multiset ℕ).card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ = (s.take k).length := Multiset.coe_card _
  have hlen_take : (s.take k).length ≤ k := List.length_take_le k s
  omega

private lemma sortedDesc_head_ge_mem {s : List ℕ} (hs : SortedDesc s) {x : ℕ} (hx : x ∈ s) :
    x ≤ s[0]'(List.length_pos_of_mem hx) := by
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact sortedDesc_getElem_antitone hs (by omega) hi (Nat.zero_le i)

private lemma incVal_head_ge {s : List ℕ} {v : ℕ} (hv : v ∈ s) :
    s[0]'(List.length_pos_of_mem hv) ≤ (incVal s v)[0]'(by rw [incVal_length hv]; exact List.length_pos_of_mem hv) := by
  have hlen : 0 < s.length := List.length_pos_of_mem hv
  by_cases heq : s[0]'hlen = v
  · have hmem : v + 1 ∈ incVal s v := by
      rw [← Multiset.mem_coe, incVal_coe]; exact Multiset.mem_cons_self _ _
    have := sortedDesc_head_ge_mem (incVal_sorted s v) hmem
    omega
  · have hmem : s[0]'hlen ∈ incVal s v := by
      rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons]
      exact Or.inr ((Multiset.mem_erase_of_ne heq).mpr (Multiset.mem_coe.mpr (List.getElem_mem hlen)))
    exact sortedDesc_head_ge_mem (incVal_sorted s v) hmem

private lemma incVal_head_le_succ {s : List ℕ} (hs : SortedDesc s) {v : ℕ} (hv : v ∈ s) :
    (incVal s v)[0]'(by rw [incVal_length hv]; exact List.length_pos_of_mem hv) ≤
      s[0]'(List.length_pos_of_mem hv) + 1 := by
  have hmem : (incVal s v)[0]'(by rw [incVal_length hv]; exact List.length_pos_of_mem hv) ∈ incVal s v :=
    List.getElem_mem _
  rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hmem
  rcases hmem with h1 | h2
  · have := sortedDesc_head_ge_mem hs hv; omega
  · have := sortedDesc_head_ge_mem hs (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h2)); omega

private lemma dom_hh_step_of_case1 {d : ℕ} {rest : List ℕ}
    (hπ : IsGraphic (d :: rest)) {u v : ℕ} (hu : u ∈ rest) (hv : v ∈ rest.erase u) (hgap : v + 2 ≤ u) :
    Dom (havelHakimiStep (d :: rest)) (havelHakimiStep (d :: incVal (decVal rest u) v)) := by
  rw [havelHakimiStep_eq_decTop, havelHakimiStep_eq_decTop]
  have hrest_sorted : SortedDesc rest := (List.pairwise_cons.mp hπ.1).2
  rcases isGraphic_head_le hπ with ⟨hd_le, hpos⟩
  set M := decVal rest u
  have hM_sorted : SortedDesc M := decVal_sorted rest u
  have hM_len : M.length = rest.length := decVal_length hu
  have hu1_mem : u - 1 ∈ M := by
    rw [← Multiset.mem_coe, decVal_coe]; exact Multiset.mem_cons_self _ _
  have hv_mem : v ∈ M := by
    rw [← Multiset.mem_coe, decVal_coe, Multiset.mem_cons]
    exact Or.inr (by rw [Multiset.coe_erase]; exact Multiset.mem_coe.mpr hv)
  have hrest_eq : rest = incVal M (u - 1) := (incVal_decVal_eq hrest_sorted hu (by omega)).symm
  have hM_pos : ∀ x ∈ M.take d, 1 ≤ x := by
    intro x hx
    by_cases h0 : d = 0
    · subst h0; simp at hx
    · -- Every element of rest.take d is ≥ 1; M is obtained from rest by u → u - 1 ≥ 1
      have hge1 : ∀ y ∈ (rest.take d : Multiset ℕ), 1 ≤ y := fun y hy => hpos y (Multiset.mem_coe.mp hy)
      -- Count of elements ≥ 1 in M equals count of elements ≥ 1 in rest (since u ≥ 2, u - 1 ≥ 1)
      have hM_ge_rest : ((rest.take d : Multiset ℕ)).card ≤ ((M : Multiset ℕ).filter (fun y => 1 ≤ y)).card := by
        have hfilt_eq : ((M : Multiset ℕ).filter (fun y => 1 ≤ y)).card =
            ((rest : Multiset ℕ).filter (fun y => 1 ≤ y)).card := by
          dsimp only [M]
          rw [decVal_coe]
          have hu1_pos : 1 ≤ u - 1 := by omega
          have hu_pos : 1 ≤ u := by omega
          rw [Multiset.filter_cons_of_pos _ hu1_pos]
          have hu_m : u ∈ (rest : Multiset ℕ) := Multiset.mem_coe.mpr hu
          conv_rhs => rw [← Multiset.cons_erase hu_m, Multiset.filter_cons_of_pos _ hu_pos]
          simp only [Multiset.card_cons]
        rw [hfilt_eq]
        have hsub : (rest.take d : Multiset ℕ) ≤ (rest : Multiset ℕ) := by
          conv_rhs => rw [← List.take_append_drop d rest, ← Multiset.coe_add]
          exact Multiset.le_add_right _ _
        have h1 : ((rest.take d : Multiset ℕ).filter (fun y => 1 ≤ y)).card = (rest.take d : Multiset ℕ).card := by
          rw [Multiset.filter_eq_self.mpr (fun y hy => hge1 y hy)]
        rw [← h1]
        exact Multiset.card_le_card (Multiset.filter_le_filter _ hsub)
      have hcard_d : d ≤ ((M : Multiset ℕ).filter (fun y => 1 ≤ y)).card := by
        rw [Multiset.coe_card, List.length_take] at hM_ge_rest
        omega
      obtain ⟨hd1, hMd1⟩ := sortedDesc_getElem_ge_of_sub hM_sorted (Multiset.filter_le _ _) (k := d - 1)
        (by omega : (d - 1) + 1 ≤ ((M : Multiset ℕ).filter (fun y => 1 ≤ y)).card)
        (fun y hy => (Multiset.mem_filter.mp hy).2)
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi' : i < M.length := by rw [List.length_take] at hi; omega
      have hi_d : i < d := by rw [List.length_take] at hi; omega
      have hanti := sortedDesc_getElem_antitone hM_sorted hi' hd1 (by omega)
      exact le_trans hMd1 hanti
  have h1 := decTop_incVal hM_sorted (by omega : d ≤ M.length) hM_pos hu1_mem
  have h2 := decTop_incVal hM_sorted (by omega : d ≤ M.length) hM_pos hv_mem
  rw [hrest_eq]
  split_ifs at h1 with hc1
  · split_ifs at h2 with hc2
    · rw [h1.1, h2.1]; exact dom_incVal_of_le h1.2 h2.2 (by omega)
    · rw [h1.1, h2.1]; exact dom_incVal_of_le h1.2 h2.2 (by omega)
  · split_ifs at h2 with hc2
    · exfalso; exact hc1 ⟨hc2.1, fun h' => le_trans (hc2.2 h') (by omega)⟩
    · rw [h1.1, h2.1]; exact dom_incVal_of_le h1.2 h2.2 (by omega)

private def GoodPlusTwo (A B : List ℕ) : Prop :=
  IsGraphic A ∧ IsGraphic B ∧
  ∃ x y, ∃ (hx : x ∈ A) (hy : y ∈ incVal A x) (hB : B = incVal (incVal A x) y),
  ∃ hA : 0 < A.length,
    B[0]'(by rw [hB, incVal_length hy, incVal_length hx]; exact hA) ≤ A[0]'hA + 1 ∧
    ∃ hA1 : A[0]'hA + 1 < A.length, min x y ≤ A[A[0]'hA + 1]'hA1

private lemma goodPlusTwo_of_case2 {d z : ℕ} {rest : List ℕ}
    (hπ : IsGraphic (d :: rest)) (hτ : IsGraphic ((d - 1) :: incVal rest z))
    (hz : z ∈ rest) (hgap : z + 2 ≤ d) (hstrict : ∀ w ∈ rest, w < d) :
    GoodPlusTwo (havelHakimiStep (d :: rest)) (havelHakimiStep ((d - 1) :: incVal rest z)) := by
  have hd2 : 2 ≤ d := by omega
  have hrest_sorted : SortedDesc rest := (List.pairwise_cons.mp hπ.1).2
  rcases isGraphic_head_le hπ with ⟨hd_le, hpos⟩
  have hA_gr : IsGraphic (havelHakimiStep (d :: rest)) := isGraphic_hh_step hπ
  have hB_gr : IsGraphic (havelHakimiStep ((d - 1) :: incVal rest z)) := isGraphic_hh_step hτ
  rw [havelHakimiStep_eq_decTop] at hA_gr hB_gr
  rw [havelHakimiStep_eq_decTop, havelHakimiStep_eq_decTop]
  set A := decTop d rest
  set B := decTop (d - 1) (incVal rest z)
  set M := decTop (d - 1) rest
  have hd1_lt : d - 1 < rest.length := by omega
  have hd_eq : d - 1 + 1 = d := by omega
  have hsucc := decTop_succ hd1_lt
  rw [hd_eq] at hsucc
  -- A = decVal M (rest[d - 1]) and rest[d - 1] ∈ M
  have hrd1_pos : 1 ≤ rest[d - 1]'hd1_lt := by
    apply hpos
    rw [List.mem_iff_getElem]
    exact ⟨d - 1, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  set x := rest[d - 1]'hd1_lt - 1
  have hx_mem : x ∈ A := by
    dsimp only [A]; rw [hsucc.1, ← Multiset.mem_coe, decVal_coe]; exact Multiset.mem_cons_self _ _
  have hM_eq : M = incVal A x := by
    dsimp only [A, M]; rw [hsucc.1]
    exact (incVal_decVal_eq (decTop_sorted _ _) hsucc.2 hrd1_pos).symm
  -- Apply decTop_incVal to rest with d - 1 and z
  have hpos1 : ∀ w ∈ rest.take (d - 1), 1 ≤ w := fun w hw =>
    hpos w (List.Sublist.subset (List.take_sublist_take_left (by omega)) hw)
  have hinc := decTop_incVal hrest_sorted (by omega : d - 1 ≤ rest.length) hpos1 hz
  -- Extract y ∈ M with B = incVal M y and y ≤ z
  have hy_exists : ∃ y, y ∈ M ∧ B = incVal M y ∧ y ≤ z ∧
      (∀ (hA0 : 0 < A.length), x = A[0]'hA0 → y ≠ A[0]'hA0 + 1) := by
    split_ifs at hinc with hcond
    · refine ⟨z - 1, hinc.2, hinc.1, by omega, ?_⟩
      intro hA0 hxA heq
      -- x = rest[d-1] - 1 = A[0], y = z - 1 = A[0] + 1 ⇒ z = rest[d-1] + 1
      -- But rest[0] - 1 ∈ A so rest[0] - 1 ≤ A[0] = rest[d-1] - 1 ⇒ rest[0] = rest[d-1]
      -- And z ∈ rest ⇒ z ≤ rest[0] = rest[d-1], contradicting z = rest[d-1] + 1
      have h0_lt : 0 < rest.length := by omega
      have hr0_mem : rest[0]'h0_lt - 1 ∈ A := by
        rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
        left
        refine Multiset.mem_coe.mpr (List.mem_map_of_mem ?_)
        rw [List.mem_iff_getElem]
        exact ⟨0, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      have hr0_le : rest[0]'h0_lt - 1 ≤ A[0]'hA0 := sortedDesc_head_ge_mem (decTop_sorted _ _) hr0_mem
      have hz_le : z ≤ rest[0]'h0_lt := sortedDesc_head_ge_mem hrest_sorted hz
      omega
    · refine ⟨z, hinc.2, hinc.1, le_rfl, ?_⟩
      intro hA0 hxA heq
      -- hcond is false; since d ≥ 2, d - 1 > 0, so z < rest[d - 2]
      have hd2_lt : d - 2 < rest.length := by omega
      have hz_lt : z < rest[d - 2]'hd2_lt := by
        by_contra hge; push Not at hge
        refine hcond ⟨by omega, fun h' => ?_⟩
        have heq_idx : d - 1 - 1 = d - 2 := by omega
        simpa only [heq_idx] using hge
      have hr2_mem : rest[d - 2]'hd2_lt - 1 ∈ A := by
        rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
        left
        refine Multiset.mem_coe.mpr (List.mem_map_of_mem ?_)
        rw [List.mem_iff_getElem]
        exact ⟨d - 2, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      have hr2_le : rest[d - 2]'hd2_lt - 1 ≤ A[0]'hA0 := sortedDesc_head_ge_mem (decTop_sorted _ _) hr2_mem
      have hhr2_pos : 1 ≤ rest[d - 2]'hd2_lt := by
        apply hpos; rw [List.mem_iff_getElem]
        exact ⟨d - 2, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      omega
  obtain ⟨y, hy_mem, hB_eq, hy_le_z, hy_no_jump⟩ := hy_exists
  rw [hM_eq] at hy_mem hB_eq
  have hA_len : A.length = rest.length := decTop_length d rest
  have hA_pos : 0 < A.length := by omega
  have hB_len : B.length = A.length := by rw [hB_eq, incVal_length hy_mem, incVal_length hx_mem]
  -- Prove B[0] ≤ A[0] + 1
  have hB0_le : B[0]'(by omega) ≤ A[0]'hA_pos + 1 := by
    have hM0_le : (incVal A x)[0]'(by rw [incVal_length hx_mem]; exact hA_pos) ≤ A[0]'hA_pos + 1 :=
      incVal_head_le_succ (decTop_sorted _ _) hx_mem
    have hB0_mem : B[0]'(by omega) ∈ incVal (incVal A x) y := by rw [← hB_eq]; exact List.getElem_mem _
    rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hB0_mem
    rcases hB0_mem with h1 | h2
    · -- B[0] = y + 1; need y ≤ A[0]
      have hy_le_M0 : y ≤ (incVal A x)[0]'(by rw [incVal_length hx_mem]; exact hA_pos) :=
        sortedDesc_head_ge_mem (incVal_sorted _ _) hy_mem
      by_cases hy_eq : y = A[0]'hA_pos + 1
      · -- Then M[0] = A[0] + 1, so x = A[0]
        have hx_eq : x = A[0]'hA_pos := by
          have hM0_mem : (incVal A x)[0]'(by rw [incVal_length hx_mem]; exact hA_pos) ∈ incVal A x :=
            List.getElem_mem _
          rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hM0_mem
          rcases hM0_mem with hm1 | hm2
          · omega
          · have hle_A0 : (incVal A x)[0]'(by rw [incVal_length hx_mem]; exact hA_pos) ≤ A[0]'hA_pos :=
              sortedDesc_head_ge_mem (decTop_sorted _ _) (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hm2))
            omega
        exact absurd hy_eq (hy_no_jump hA_pos hx_eq)
      · omega
    · have := sortedDesc_head_ge_mem (incVal_sorted _ _) (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h2))
      omega
  -- Prove A[0] + 1 < A.length and min x y ≤ A[A[0] + 1]
  have hA0_le : A[0]'hA_pos ≤ d - 1 := by
    have hmem : A[0]'hA_pos ∈ A := List.getElem_mem _
    rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add] at hmem
    rcases hmem with h1 | h2
    · rw [Multiset.mem_coe, List.mem_map] at h1
      rcases h1 with ⟨w, hw, hw_eq⟩
      have := hstrict w (List.mem_of_mem_take hw)
      omega
    · have := hstrict _ (List.mem_of_mem_drop (Multiset.mem_coe.mp h2))
      omega
  by_cases hA0_top : A[0]'hA_pos = d - 1
  · -- Case A[0] = d - 1: must come from rest.drop d, so d < rest.length and rest[d] = d - 1
    have hA0_in_drop : d - 1 ∈ rest.drop d := by
      have hmem : A[0]'hA_pos ∈ A := List.getElem_mem _
      rw [hA0_top, ← Multiset.mem_coe, decTop_coe, Multiset.mem_add] at hmem
      rcases hmem with h1 | h2
      · rw [Multiset.mem_coe, List.mem_map] at h1
        rcases h1 with ⟨w, hw, hw_eq⟩
        have := hstrict w (List.mem_of_mem_take hw)
        omega
      · exact Multiset.mem_coe.mp h2
    have hd_lt : d < rest.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hA0_in_drop
      simp at hA0_in_drop
    have hrd_eq : rest[d]'hd_lt = d - 1 := by
      have hle1 : rest[d]'hd_lt ≤ d - 1 := by have := hstrict _ (List.getElem_mem hd_lt); omega
      rw [List.mem_iff_getElem] at hA0_in_drop
      rcases hA0_in_drop with ⟨j, hj, hj_eq⟩
      rw [List.getElem_drop] at hj_eq
      have hdj : d + j < rest.length := by rw [List.length_drop] at hj; omega
      have hanti := sortedDesc_getElem_antitone hrest_sorted hd_lt hdj (by omega)
      omega
    -- All elements in rest.take d are = d - 1, so (rest.take d).map (·-1) has d elements = d - 2,
    -- plus rest[d] = d - 1 ≥ d - 2 in rest.drop d → d + 1 elements of A are ≥ d - 2!
    set sub : Multiset ℕ := (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ) + ((d - 1) ::ₘ 0)
    have hsub : sub ≤ (A : Multiset ℕ) := by
      dsimp only [sub, A]
      rw [decTop_coe]
      exact add_le_add_right (Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hA0_in_drop)) _

    have hcard : d + 1 ≤ sub.card := by
      simp [sub, List.length_take]; omega
    have hge : ∀ w ∈ sub, d - 2 ≤ w := by
      intro w hw
      simp only [sub, Multiset.mem_add, Multiset.mem_coe, List.mem_map, Multiset.mem_cons,
        Multiset.notMem_zero, or_false] at hw
      rcases hw with ⟨u, hu, rfl⟩ | rfl
      · rw [List.mem_iff_getElem] at hu
        rcases hu with ⟨i, hi, rfl⟩
        rw [List.getElem_take]
        have hi_len : i < rest.length := by rw [List.length_take] at hi; omega
        have hi' : i < d := by rw [List.length_take] at hi; omega
        have hanti := sortedDesc_getElem_antitone hrest_sorted hi_len hd_lt (by omega)
        omega
      · omega
    obtain ⟨hA1, hAd_ge⟩ := sortedDesc_getElem_ge_of_sub (decTop_sorted _ _) hsub (k := d) hcard hge
    have hA1' : A[0]'hA_pos + 1 < A.length := by omega
    refine ⟨hA_gr, hB_gr, x, y, hx_mem, hy_mem, hB_eq, hA_pos, hB0_le, hA1', ?_⟩
    have heq_idx : A[A[0]'hA_pos + 1]'hA1' = A[d]'hA1 := by congr 1; omega
    rw [heq_idx]
    exact le_trans (min_le_right x y) (le_trans (by omega : y ≤ d - 2) hAd_ge)
  · -- Case A[0] ≤ d - 2: (rest.take d).map (·-1) has d elements all ≥ x = rest[d-1] - 1
    set sub : Multiset ℕ := (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ)
    have hsub : sub ≤ (A : Multiset ℕ) := by
      dsimp only [sub, A]; rw [decTop_coe]; exact Multiset.le_add_right _ _
    have hcard : d ≤ sub.card := by
      simp [sub, List.length_take]; omega
    have hge : ∀ w ∈ sub, x ≤ w := by
      intro w hw
      simp only [sub, Multiset.mem_coe, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      rw [List.mem_iff_getElem] at hu
      rcases hu with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi_len : i < rest.length := by rw [List.length_take] at hi; omega
      have hi' : i < d := by rw [List.length_take] at hi; omega
      have hanti := sortedDesc_getElem_antitone hrest_sorted hi_len hd1_lt (by omega)
      omega
    obtain ⟨hd1_A, hAd1_ge⟩ := sortedDesc_getElem_ge_of_sub (decTop_sorted _ _) hsub (k := d - 1)
      (by omega) hge
    have hA1' : A[0]'hA_pos + 1 < A.length := by omega
    have hanti := sortedDesc_getElem_antitone (decTop_sorted _ _) hA1' hd1_A (by omega)
    refine ⟨hA_gr, hB_gr, x, y, hx_mem, hy_mem, hB_eq, hA_pos, hB0_le, hA1', ?_⟩
    exact le_trans (min_le_left x y) (le_trans hAd1_ge hanti)

private lemma goodPlusTwo_hh_step {A B : List ℕ} (hG : GoodPlusTwo A B)
    (hhead : ∀ (hA : 0 < A.length) (hB : 0 < B.length), B[0]'hB = A[0]'hA) :
    GoodPlusTwo (havelHakimiStep A) (havelHakimiStep B) := by
  obtain ⟨hA_gr, hB_gr, x, y, hx_mem, hy_mem, hB_eq, hA_pos, _, hA1, hmin_le⟩ := hG
  have hB_len : B.length = A.length := by rw [hB_eq, incVal_length hy_mem, incVal_length hx_mem]
  have hB_pos : 0 < B.length := by omega
  have hB0_eq : B[0]'hB_pos = A[0]'hA_pos := hhead hA_pos hB_pos
  -- Decompose A = a :: restA, B = a :: restB with a > 0
  cases A with
  | nil => simp at hA_pos
  | cons a restA =>
    have hrestA_sorted : SortedDesc restA := (List.pairwise_cons.mp hA_gr.1).2
    have ha_pos : 0 < a := by
      by_contra ha0
      have ha0' : a = 0 := by omega
      subst ha0'
      have hB0_zero : B[0]'hB_pos = 0 := hB0_eq
      have hB_sum0 : B.sum = 0 := List.sum_eq_zero_iff.mpr fun w hw => by
        have := sortedDesc_head_ge_mem hB_gr.1 hw; omega
      have hB_sum : B.sum = (0 :: restA).sum + 2 := by
        rw [hB_eq, incVal_sum hy_mem, incVal_sum hx_mem]
      omega
    -- Since B[0] = a = A[0], we have x < a and y < a
    have hM_len : (incVal (a :: restA) x).length = (a :: restA).length := incVal_length hx_mem
    have hM0_ge : a ≤ (incVal (a :: restA) x)[0]'(by omega) := incVal_head_ge hx_mem
    have hB0_ge : (incVal (a :: restA) x)[0]'(by omega) ≤ B[0]'hB_pos := by
      have := incVal_head_ge hy_mem
      simpa [hB_eq] using this
    have hM0_eq : (incVal (a :: restA) x)[0]'(by omega) = a := by
      simp only [List.getElem_cons_zero] at hB0_eq; omega
    have hx_lt : x < a := by
      have hmem : x + 1 ∈ incVal (a :: restA) x := by
        rw [← Multiset.mem_coe, incVal_coe]; exact Multiset.mem_cons_self _ _
      have := sortedDesc_head_ge_mem (incVal_sorted _ _) hmem
      omega
    have hx_restA : x ∈ restA := by
      rcases List.mem_cons.mp hx_mem with rfl | h
      · omega
      · exact h
    have hM_eq : incVal (a :: restA) x = a :: incVal restA x :=
      incVal_cons_of_lt hA_gr.1 hx_lt
    have hy_lt : y < a := by
      have hmem : y + 1 ∈ B := by
        rw [hB_eq, ← Multiset.mem_coe, incVal_coe]; exact Multiset.mem_cons_self _ _
      have := sortedDesc_head_ge_mem hB_gr.1 hmem
      simp only [List.getElem_cons_zero] at hB0_eq
      omega
    have hy_restM : y ∈ incVal restA x := by
      rw [hM_eq] at hy_mem
      rcases List.mem_cons.mp hy_mem with rfl | h
      · omega
      · exact h
    have hB_cons : B = a :: incVal (incVal restA x) y := by
      rw [hB_eq, hM_eq]
      have hM_sorted : SortedDesc (a :: incVal restA x) := by rw [← hM_eq]; exact incVal_sorted _ _
      exact incVal_cons_of_lt hM_sorted hy_lt
    -- Now compute havelHakimiStep A and havelHakimiStep B
    have hA'_gr : IsGraphic (havelHakimiStep (a :: restA)) := isGraphic_hh_step hA_gr
    have hB_gr' : IsGraphic (a :: incVal (incVal restA x) y) := by rwa [← hB_cons]
    have hB'_gr : IsGraphic (havelHakimiStep (a :: incVal (incVal restA x) y)) := isGraphic_hh_step hB_gr'
    rw [hB_cons]
    rw [havelHakimiStep_eq_decTop] at hA'_gr hB'_gr
    rw [havelHakimiStep_eq_decTop, havelHakimiStep_eq_decTop]
    set restM := incVal restA x
    set restB := incVal restM y
    set A' := decTop a restA
    set M' := decTop a restM
    set B' := decTop a restB
    rcases isGraphic_head_le hA_gr with ⟨ha_le, hposA⟩
    have hrestM_len : restM.length = restA.length := incVal_length hx_restA
    have hposM : ∀ w ∈ restM.take a, 1 ≤ w := by
      intro w hw
      have hM_ge : ((restA.take a : Multiset ℕ)).card ≤ ((restM : Multiset ℕ).filter (fun z => 1 ≤ z)).card := by
        have hsub_A : (restA.take a : Multiset ℕ) ≤ (restA : Multiset ℕ) := by
          conv_rhs => rw [← List.take_append_drop a restA, ← Multiset.coe_add]
          exact Multiset.le_add_right _ _
        have h1 : ((restA.take a : Multiset ℕ).filter (fun z => 1 ≤ z)).card = (restA.take a : Multiset ℕ).card := by
          rw [Multiset.filter_eq_self.mpr (fun z hz => hposA z (Multiset.mem_coe.mp hz))]
        rw [← h1]
        have h2 : ((restA : Multiset ℕ).filter (fun z => 1 ≤ z)).card ≤
            ((restM : Multiset ℕ).filter (fun z => 1 ≤ z)).card := by
          dsimp only [restM]
          rw [incVal_coe, Multiset.filter_cons_of_pos _ (by omega : 1 ≤ x + 1)]
          have hx_m : x ∈ (restA : Multiset ℕ) := Multiset.mem_coe.mpr hx_restA
          conv_lhs => rw [← Multiset.cons_erase hx_m]
          by_cases hx0 : x = 0
          · rw [Multiset.filter_cons_of_neg _ (by omega : ¬ 1 ≤ x)]
            simp only [Multiset.card_cons]; omega
          · rw [Multiset.filter_cons_of_pos _ (by omega : 1 ≤ x)]
            simp only [Multiset.card_cons]; exact le_rfl
        exact le_trans (Multiset.card_le_card (Multiset.filter_le_filter _ hsub_A)) h2
      have hcard_a : a ≤ ((restM : Multiset ℕ).filter (fun z => 1 ≤ z)).card := by
        rw [Multiset.coe_card, List.length_take] at hM_ge; omega
      obtain ⟨ha1, hMa1⟩ := sortedDesc_getElem_ge_of_sub (incVal_sorted _ _) (Multiset.filter_le _ _)
        (k := a - 1) (by omega : (a - 1) + 1 ≤ ((restM : Multiset ℕ).filter (fun z => 1 ≤ z)).card)
        (fun z hz => (Multiset.mem_filter.mp hz).2)
      rw [List.mem_iff_getElem] at hw
      rcases hw with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi_len : i < restM.length := by rw [List.length_take] at hi; omega
      have hi' : i < a := by rw [List.length_take] at hi; omega
      have hanti := sortedDesc_getElem_antitone (incVal_sorted _ _) hi_len ha1 (by omega)
      exact le_trans hMa1 hanti
    have hinc1 := decTop_incVal hrestA_sorted ha_le hposA hx_restA
    have hinc2 := decTop_incVal (incVal_sorted restA x) (by omega : a ≤ restM.length) hposM hy_restM
    -- Extract x' and y' with M' = incVal A' x', B' = incVal M' y'
    have ha1_lt_A : a - 1 < restA.length := by omega
    have ha1_lt_M : a - 1 < restM.length := by omega
    have hx'_ex : ∃ x', x' ∈ A' ∧ M' = incVal A' x' ∧ x' ≤ x ∧
        (restA[a - 1]'ha1_lt_A ≤ x → x' = x - 1) := by
      split_ifs at hinc1 with hc
      · exact ⟨x - 1, hinc1.2, hinc1.1, by omega, fun _ => rfl⟩
      · exact ⟨x, hinc1.2, hinc1.1, le_rfl, fun h => absurd ⟨ha_pos, fun _ => h⟩ hc⟩
    obtain ⟨x', hx'_mem, hM'_eq, hx'_le, hx'_when⟩ := hx'_ex
    have hy'_ex : ∃ y', y' ∈ M' ∧ B' = incVal M' y' ∧ y' ≤ y ∧
        (restM[a - 1]'ha1_lt_M ≤ y → y' = y - 1) := by
      split_ifs at hinc2 with hc
      · exact ⟨y - 1, hinc2.2, hinc2.1, by omega, fun _ => rfl⟩
      · exact ⟨y, hinc2.2, hinc2.1, le_rfl, fun h => absurd ⟨ha_pos, fun _ => h⟩ hc⟩
    obtain ⟨y', hy'_mem, hB'_eq, hy'_le, hy'_when⟩ := hy'_ex
    rw [hM'_eq] at hy'_mem hB'_eq
    -- Basic lengths and bounds
    have hA'_len : A'.length = restA.length := decTop_length a restA
    have ha_lt_restA : a < restA.length := by simp only [List.getElem_cons_zero, List.length_cons] at hA1; omega
    have hA'_pos : 0 < A'.length := by omega
    have hB'_len : B'.length = A'.length := by rw [hB'_eq, incVal_length hy'_mem, incVal_length hx'_mem]
    have hmin_restA : min x y ≤ restA[a]'ha_lt_restA := by
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hmin_le
    -- Prove B'[0] ≤ A'[0] + 1
    have hB'0_le : B'[0]'(by omega) ≤ A'[0]'hA'_pos + 1 := by
      have h0_lt : 0 < restA.length := by omega
      have hr0_m1_le : restA[0]'h0_lt - 1 ≤ A'[0]'hA'_pos := by
        have hmem : restA[0]'h0_lt - 1 ∈ A' := by
          rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
          left
          refine Multiset.mem_coe.mpr (List.mem_map_of_mem ?_)
          rw [List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
        exact sortedDesc_head_ge_mem (decTop_sorted _ _) hmem
      have hra_le : restA[a]'ha_lt_restA ≤ A'[0]'hA'_pos := by
        have hmem : restA[a]'ha_lt_restA ∈ A' := by
          rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add]
          right
          refine Multiset.mem_coe.mpr ?_
          rw [List.drop_eq_getElem_cons ha_lt_restA]; exact List.mem_cons_self ..
        exact sortedDesc_head_ge_mem (decTop_sorted _ _) hmem
      have hB'0_mem : B'[0]'(by omega) ∈ B' := List.getElem_mem _
      rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add] at hB'0_mem
      rcases hB'0_mem with h1 | h2
      · -- B'[0] = w - 1 for some w ∈ restB.take a
        rw [Multiset.mem_coe, List.mem_map] at h1
        rcases h1 with ⟨w, hw, hw_eq⟩
        have hw_mem : w ∈ restB := List.mem_of_mem_take hw
        have hrestB_len : restB.length = restA.length := by rw [incVal_length hy_restM, hrestM_len]
        have hw_le_r0_2 : w ≤ restA[0]'h0_lt + 2 := by
          have h1' := incVal_head_le_succ hrestA_sorted hx_restA
          have h2' := incVal_head_le_succ (incVal_sorted restA x) hy_restM
          have h3' := sortedDesc_head_ge_mem (incVal_sorted restM y) hw_mem
          exact le_trans h3' (le_trans h2' (by omega))
        by_cases hA'0_eq : A'[0]'hA'_pos = restA[0]'h0_lt - 1
        · -- Need w ≤ restA[0] + 1
          by_contra hgt
          have hw_eq2 : w = restA[0]'h0_lt + 2 := by omega
          -- Since w = restA[0] + 2 ∈ incVal (incVal restA x) y, we must have y = restA[0] + 1 and x = restA[0]
          rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hw_mem
          rcases hw_mem with hwy | hwy2
          · have hy_eq : y = restA[0]'h0_lt + 1 := by omega
            have hy_mem' := hy_restM
            rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hy_mem'
            rcases hy_mem' with hyx | hyx2
            · have hx_eq : x = restA[0]'h0_lt := by omega
              -- Then min x y = restA[0] ≤ restA[a] ≤ A'[0], contradicting A'[0] = restA[0] - 1
              have hpos0 : 1 ≤ restA[0]'h0_lt := by
                apply hposA; rw [List.mem_iff_getElem]
                exact ⟨0, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
              omega
            · have := sortedDesc_head_ge_mem hrestA_sorted (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hyx2))
              omega
          · have h1' := incVal_head_le_succ hrestA_sorted hx_restA
            have := sortedDesc_head_ge_mem (incVal_sorted restA x) (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hwy2))
            omega
        · omega
      · -- B'[0] ∈ restB.drop a, so B'[0] ≤ restB[a] ≤ restA[0] ≤ A'[0] + 1?
        -- Wait: restB has at most 1 element > restA[0] (actually x < a, y < a, could restB[a] = restA[0] + 1?)
        -- Even simpler: every element of restB.drop a is ≤ restB[a - 1]; wait, count of elements > restA[0] in restB is at most 2,
        -- Wait: if B'[0] ∈ restB.drop a, then there are at least a + 1 elements in restB that are ≥ B'[0].
        -- Since restB is obtained from restA by 2 increments, at least a - 1 elements of restA... wait:
        -- What if a = 1? If a = 1, restA[0] ≤ a = 1, x < 1 ⇒ x = 0, y < 1 ⇒ y = 0, so restB has all elements ≤ 1 = a!
        -- In general, x < a and y < a, so EVERY element of restB is ≤ a!
        -- Wait: we only need B'[0] ≤ restA[0], because restA[0] ≤ A'[0] + 1!
        -- If B'[0] > restA[0], since restB = incVal (incVal restA x) y, how many elements of restB can be > restA[0]?
        -- At most 2 (namely x + 1 and y + 1). If B'[0] ∈ restB.drop a, then ALL a elements of restB.take a AND B'[0] are ≥ B'[0] > restA[0],
        -- so at least a + 1 elements of restB are > restA[0]!
        -- For a ≥ 2, a + 1 ≥ 3 > 2, IMPOSSIBLE!
        -- For a = 1: every element of restA is ≤ 1, x = 0, y = 0, so every element of restB is ≤ 1.
        -- Since restA[0] ≥ 1 (as IsGraphic (1 :: restA)), restA[0] = 1, so B'[0] ≤ 1 = restA[0] ≤ A'[0] + 1!
        have hpos0 : 1 ≤ restA[0]'h0_lt := by
          apply hposA; rw [List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
        by_contra hgt
        have hB'0_gt : restA[0]'h0_lt < B'[0]'(by omega) := by omega
        by_cases ha1 : a = 1
        · have hB'0_le1 : B'[0]'(by omega) ≤ 1 := by
            have hmem := Multiset.mem_coe.mp h2
            have hmemB : B'[0]'(by omega) ∈ restB := List.mem_of_mem_drop hmem
            rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hmemB
            rcases hmemB with h3 | h4
            · omega
            · have hmemM := Multiset.mem_of_mem_erase h4
              rw [incVal_coe, Multiset.mem_cons] at hmemM
              rcases hmemM with h5 | h6
              · omega
              · have := (List.pairwise_cons.mp hA_gr.1).1 _ (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h6))
                omega
          omega
        · -- a ≥ 2: count of elements > restA[0] in restB is at most 2, yet restB.take a ++ [B'[0]] has ≥ a + 1 ≥ 3 elements > restA[0]
          have hcard_gt : ((restB : Multiset ℕ).filter (fun z => restA[0]'h0_lt < z)).card ≤ 2 := by
            have hA_zero : ((restA : Multiset ℕ).filter (fun z => restA[0]'h0_lt < z)).card = 0 := by
              rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
              intro z hz
              have := sortedDesc_head_ge_mem hrestA_sorted (Multiset.mem_coe.mp hz)
              simp; omega
            have hM_le1 : ((restM : Multiset ℕ).filter (fun z => restA[0]'h0_lt < z)).card ≤ 1 := by
              dsimp only [restM]
              rw [incVal_coe, Multiset.filter_cons]
              have hle := Multiset.card_le_card (Multiset.filter_le_filter (fun z => restA[0]'h0_lt < z)
                (Multiset.erase_le x (restA : Multiset ℕ)))
              split_ifs
              · rw [Multiset.card_add, Multiset.card_singleton]; exact le_trans (Nat.add_le_add_left (le_trans hle (le_of_eq hA_zero)) 1) (by omega)
              · exact le_trans hle (by omega)
            dsimp only [restB]
            rw [incVal_coe, Multiset.filter_cons]
            have hle := Multiset.card_le_card (Multiset.filter_le_filter (fun z => restA[0]'h0_lt < z)
              (Multiset.erase_le y (restM : Multiset ℕ)))
            split_ifs
            · rw [Multiset.card_add, Multiset.card_singleton]; exact Nat.add_le_add_left (le_trans hle hM_le1) 1
            · exact le_trans hle (le_trans hM_le1 (by omega))
          -- Meanwhile restB.take (a + 1) has a + 1 elements ≥ B'[0] > restA[0]
          have ha_lt_B : a < restB.length := by rw [incVal_length hy_restM, hrestM_len]; exact ha_lt_restA
          have hB'0_le_Ba : B'[0]'(by omega) ≤ restB[a]'ha_lt_B := by
            have hmem := Multiset.mem_coe.mp h2
            rw [List.mem_iff_getElem] at hmem
            rcases hmem with ⟨j, hj, hj_eq⟩
            rw [List.getElem_drop] at hj_eq
            have haj : a + j < restB.length := by rw [List.length_drop] at hj; omega
            have hanti := sortedDesc_getElem_antitone (incVal_sorted restM y) ha_lt_B haj (by omega)
            rw [← hj_eq]; exact hanti
          have htake_sub : (restB.take (a + 1) : Multiset ℕ) ≤
              (restB : Multiset ℕ).filter (fun z => restA[0]'h0_lt < z) := by
            have hsub1 : (restB.take (a + 1) : Multiset ℕ) ≤ (restB : Multiset ℕ) := by
              conv_rhs => rw [← List.take_append_drop (a + 1) restB, ← Multiset.coe_add]
              exact Multiset.le_add_right _ _
            have hfilt1 : (restB.take (a + 1) : Multiset ℕ).filter (fun z => restA[0]'h0_lt < z) =
                (restB.take (a + 1) : Multiset ℕ) := by
              rw [Multiset.filter_eq_self]
              intro z hz
              have hz' := Multiset.mem_coe.mp hz
              rw [List.mem_iff_getElem] at hz'
              rcases hz' with ⟨i, hi, rfl⟩
              rw [List.getElem_take]
              have hi_len : i < restB.length := by rw [List.length_take] at hi; omega
              have hi' : i ≤ a := by rw [List.length_take] at hi; omega
              have hanti := sortedDesc_getElem_antitone (incVal_sorted restM y) hi_len ha_lt_B hi'
              have : restB[a]'ha_lt_B ≤ restB[i]'hi_len := hanti
              omega
            rw [← hfilt1]
            exact Multiset.filter_le_filter _ hsub1
          have hcard3 := Multiset.card_le_card htake_sub
          rw [Multiset.coe_card, List.length_take] at hcard3
          omega
    -- Prove A'[0] ≤ a
    have hA'0_le_a : A'[0]'hA'_pos ≤ a := by
      have hmem : A'[0]'hA'_pos ∈ A' := List.getElem_mem _
      rw [← Multiset.mem_coe, decTop_coe, Multiset.mem_add] at hmem
      rcases hmem with h1 | h2
      · rw [Multiset.mem_coe, List.mem_map] at h1
        rcases h1 with ⟨w, hw, hw_eq⟩
        have := (List.pairwise_cons.mp hA_gr.1).1 w (List.mem_of_mem_take hw)
        omega
      · exact (List.pairwise_cons.mp hA_gr.1).1 _ (List.mem_of_mem_drop (Multiset.mem_coe.mp h2))
    -- Now split on A'[0] = a vs A'[0] ≤ a - 1 for A'[0] + 1 < A'.length and min x' y' ≤ A'[A'[0] + 1]
    by_cases hA'0_top : A'[0]'hA'_pos = a
    · -- Case 2a: A'[0] = a. Then a ∈ restA.drop a, so restA[0..a] = a.
      -- Also x ∈ restA and x < a, so x ∈ restA.drop (a + 1), hence a + 1 < restA.length = A'.length!
      have ha_in_drop : a ∈ restA.drop a := by
        have hmem : A'[0]'hA'_pos ∈ A' := List.getElem_mem _
        rw [hA'0_top, ← Multiset.mem_coe, decTop_coe, Multiset.mem_add] at hmem
        rcases hmem with h1 | h2
        · rw [Multiset.mem_coe, List.mem_map] at h1
          rcases h1 with ⟨w, hw, hw_eq⟩
          have := (List.pairwise_cons.mp hA_gr.1).1 w (List.mem_of_mem_take hw)
          omega
        · exact Multiset.mem_coe.mp h2
      have hra_eq : restA[a]'ha_lt_restA = a := by
        have hle1 : restA[a]'ha_lt_restA ≤ a := (List.pairwise_cons.mp hA_gr.1).1 _ (List.getElem_mem ha_lt_restA)
        rw [List.mem_iff_getElem] at ha_in_drop
        rcases ha_in_drop with ⟨j, hj, hj_eq⟩
        rw [List.getElem_drop] at hj_eq
        have haj : a + j < restA.length := by rw [List.length_drop] at hj; omega
        have := sortedDesc_getElem_antitone hrestA_sorted ha_lt_restA haj (by omega)
        omega
      have hx_in_drop1 : x ∈ restA.drop (a + 1) := by
        have hsplit := List.take_append_drop (a + 1) restA
        rw [← hsplit, List.mem_append] at hx_restA
        rcases hx_restA with h1 | h2
        · rw [List.mem_iff_getElem] at h1
          rcases h1 with ⟨i, hi, hx_eq⟩
          rw [List.getElem_take] at hx_eq
          have hi_len : i < restA.length := by rw [List.length_take] at hi; omega
          have hi' : i ≤ a := by rw [List.length_take] at hi; omega
          have := sortedDesc_getElem_antitone hrestA_sorted hi_len ha_lt_restA hi'
          omega
        · exact h2
      -- Submultiset of A' of size a + 2 with all elements ≥ x:
      -- (restA.take a).map (·-1) [size a, all = a - 1 ≥ x] + {a} [from restA[a]] + {x} [from restA.drop (a+1)]
      set sub : Multiset ℕ :=
        (((restA.take a).map (· - 1) : List ℕ) : Multiset ℕ) + (a ::ₘ x ::ₘ 0)
      have hsub : sub ≤ (A' : Multiset ℕ) := by
        dsimp only [sub, A']
        rw [decTop_coe]
        apply add_le_add_right
        rw [List.drop_eq_getElem_cons ha_lt_restA, hra_eq]
        change a ::ₘ x ::ₘ 0 ≤ a ::ₘ (restA.drop (a + 1) : Multiset ℕ)
        exact Multiset.cons_le_cons a (Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hx_in_drop1))
      have hcard : a + 2 ≤ sub.card := by
        simp [sub, List.length_take]; omega
      have hge : ∀ w ∈ sub, x ≤ w := by
        intro w hw
        simp only [sub, Multiset.mem_add, Multiset.mem_coe, List.mem_map, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hw
        rcases hw with ⟨u, hu, rfl⟩ | rfl | rfl
        · rw [List.mem_iff_getElem] at hu
          rcases hu with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          have hi_len : i < restA.length := by rw [List.length_take] at hi; omega
          have hi' : i < a := by rw [List.length_take] at hi; omega
          have := sortedDesc_getElem_antitone hrestA_sorted hi_len ha_lt_restA (by omega)
          omega
        · omega
        · exact le_rfl
      obtain ⟨hA'1, hA'a1_ge⟩ := sortedDesc_getElem_ge_of_sub (decTop_sorted _ _) hsub (k := a + 1) hcard hge
      have hA'1' : A'[0]'hA'_pos + 1 < A'.length := by rw [hA'0_top]; exact hA'1
      refine ⟨hA'_gr, hB'_gr, x', y', hx'_mem, hy'_mem, hB'_eq, hA'_pos, hB'0_le, hA'1', ?_⟩
      have heq_idx : A'[A'[0]'hA'_pos + 1]'hA'1' = A'[a + 1]'hA'1 := by congr 1; omega
      rw [heq_idx]
      exact le_trans (min_le_left x' y') (le_trans hx'_le hA'a1_ge)
    · -- Case 2b: A'[0] ≤ a - 1, so A'[0] + 1 ≤ a < A'.length
      have ha1_lt : a - 1 < restA.length := by omega
      -- Submultiset of A' of size a + 1: (restA.take a).map (·-1) [all ≥ restA[a-1]-1] + {restA[a]}
      set sub : Multiset ℕ :=
        (((restA.take a).map (· - 1) : List ℕ) : Multiset ℕ) + (restA[a]'ha_lt_restA ::ₘ 0)
      have hsub : sub ≤ (A' : Multiset ℕ) := by
        dsimp only [sub, A']
        rw [decTop_coe]
        apply add_le_add_right
        rw [List.drop_eq_getElem_cons ha_lt_restA]
        change (restA[a]'ha_lt_restA ::ₘ 0) ≤ (restA[a]'ha_lt_restA ::ₘ (restA.drop (a + 1) : Multiset ℕ))
        exact Multiset.cons_le_cons _ (Multiset.zero_le _)
      have hcard : a + 1 ≤ sub.card := by
        simp [sub, List.length_take]; omega
      have hge_min : ∀ w ∈ sub, min x' y' ≤ w := by
        intro w hw
        simp only [sub, Multiset.mem_add, Multiset.mem_coe, List.mem_map, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hw
        rcases hw with ⟨u, hu, rfl⟩ | rfl
        · rw [List.mem_iff_getElem] at hu
          rcases hu with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          have hi_len : i < restA.length := by rw [List.length_take] at hi; omega
          have hi' : i < a := by rw [List.length_take] at hi; omega
          have hu_ge : restA[a - 1]'ha1_lt ≤ restA[i]'hi_len :=
            sortedDesc_getElem_antitone hrestA_sorted hi_len ha1_lt (by omega)
          by_cases hmin_eq : min x y = restA[a - 1]'ha1_lt
          · have hx'_eq : x' = x - 1 := hx'_when (by omega)
            by_cases hxeq : x = restA[a - 1]'ha1_lt
            · omega
            · have hy_eq : y = restA[a - 1]'ha1_lt := by omega
              have ha1_M : a - 1 < restM.length := by omega
              have hMa1_le : restM[a - 1]'ha1_M ≤ restA[a - 1]'ha1_lt := by
                by_contra hgt
                push Not at hgt
                have hcard_gt_M : a ≤ ((restM : Multiset ℕ).filter (fun z => restA[a - 1]'ha1_lt < z)).card := by
                  have hsub1 : (restM.take a : Multiset ℕ) ≤ (restM : Multiset ℕ) := by
                    conv_rhs => rw [← List.take_append_drop a restM, ← Multiset.coe_add]
                    exact Multiset.le_add_right _ _
                  have hfilt1 : (restM.take a : Multiset ℕ).filter (fun z => restA[a - 1]'ha1_lt < z) =
                      (restM.take a : Multiset ℕ) := by
                    rw [Multiset.filter_eq_self]
                    intro z hz
                    have hz' := Multiset.mem_coe.mp hz
                    rw [List.mem_iff_getElem] at hz'
                    rcases hz' with ⟨k, hk, rfl⟩
                    rw [List.getElem_take]
                    have hk_len : k < restM.length := by rw [List.length_take] at hk; omega
                    have hk' : k < a := by rw [List.length_take] at hk; omega
                    have hanti := sortedDesc_getElem_antitone (incVal_sorted restA x) hk_len ha1_M (by omega)
                    exact lt_of_lt_of_le hgt hanti
                  have hle := Multiset.card_le_card (Multiset.filter_le_filter (fun z => restA[a - 1]'ha1_lt < z) hsub1)
                  rw [hfilt1, Multiset.coe_card, List.length_take] at hle
                  omega
                have hfilt_eq : ((restM : Multiset ℕ).filter (fun z => restA[a - 1]'ha1_lt < z)).card =
                    ((restA : Multiset ℕ).filter (fun z => restA[a - 1]'ha1_lt < z)).card := by
                  dsimp only [restM]
                  rw [incVal_coe, Multiset.filter_cons_of_pos _ (by omega : restA[a - 1]'ha1_lt < x + 1)]
                  have hx_m : x ∈ (restA : Multiset ℕ) := Multiset.mem_coe.mpr hx_restA
                  conv_rhs => rw [← Multiset.cons_erase hx_m, Multiset.filter_cons_of_pos _ (by omega : restA[a - 1]'ha1_lt < x)]
                  simp only [Multiset.card_cons]
                have hcard_lt_A : ((restA : Multiset ℕ).filter (fun z => restA[a - 1]'ha1_lt < z)).card ≤ a - 1 := by
                  have hsplit : (restA : Multiset ℕ) = (restA.take (a - 1) : Multiset ℕ) + (restA.drop (a - 1) : Multiset ℕ) := by
                    rw [Multiset.coe_add, List.take_append_drop]
                  have hdrop0 : (restA.drop (a - 1) : Multiset ℕ).filter (fun z => restA[a - 1]'ha1_lt < z) = 0 := by
                    rw [Multiset.filter_eq_nil]
                    intro z hz
                    have hz' := Multiset.mem_coe.mp hz
                    rw [List.mem_iff_getElem] at hz'
                    rcases hz' with ⟨k, hk, rfl⟩
                    rw [List.getElem_drop]
                    have hak : a - 1 + k < restA.length := by rw [List.length_drop] at hk; omega
                    have hanti := sortedDesc_getElem_antitone hrestA_sorted ha1_lt hak (by omega)
                    omega
                  rw [hsplit, Multiset.filter_add, hdrop0, add_zero]
                  calc ((restA.take (a - 1) : Multiset ℕ).filter _).card
                      ≤ (restA.take (a - 1) : Multiset ℕ).card := Multiset.card_le_card (Multiset.filter_le _ _)
                    _ = (restA.take (a - 1)).length := Multiset.coe_card _
                    _ ≤ a - 1 := List.length_take_le _ _
                omega
              have hy'_eq : y' = y - 1 := hy'_when (by omega)
              omega
          · have hanti_a := sortedDesc_getElem_antitone hrestA_sorted ha1_lt ha_lt_restA (by omega)
            omega
        · omega
      obtain ⟨ha_A', hA'a_ge⟩ := sortedDesc_getElem_ge_of_sub (decTop_sorted _ _) hsub (k := a) hcard hge_min
      have hA'1' : A'[0]'hA'_pos + 1 < A'.length := by omega
      have hanti := sortedDesc_getElem_antitone (decTop_sorted _ _) hA'1' ha_A' (by omega)
      refine ⟨hA'_gr, hB'_gr, x', y', hx'_mem, hy'_mem, hB'_eq, hA'_pos, hB'0_le, hA'1', ?_⟩
      exact le_trans hA'a_ge hanti

private lemma dom_hh_step_of_goodPlusTwo_exit {A B : List ℕ} (hG : GoodPlusTwo A B)
    (hhead : ∀ (hA : 0 < A.length) (hB : 0 < B.length), B[0]'hB = A[0]'hA + 1)
    (hA0_pos : ∀ (hA : 0 < A.length), 0 < A[0]'hA) :
    Dom (havelHakimiStep A) (havelHakimiStep B) := by
  obtain ⟨hA_gr, hB_gr, x, y, hx_mem, hy_mem, hB_eq, hA_pos, _, hA1, hmin_le⟩ := hG
  have hB_len : B.length = A.length := by rw [hB_eq, incVal_length hy_mem, incVal_length hx_mem]
  have hB_pos : 0 < B.length := by omega
  have hB0_eq : B[0]'hB_pos = A[0]'hA_pos + 1 := hhead hA_pos hB_pos
  have ha_pos := hA0_pos hA_pos
  cases A with
  | nil => simp at hA_pos
  | cons a restA =>
    simp only [List.getElem_cons_zero] at hB0_eq ha_pos hA1 hmin_le
    have hrestA_sorted : SortedDesc restA := (List.pairwise_cons.mp hA_gr.1).2
    -- Show ∃ w ∈ restA, B = (a + 1) :: incVal restA w ∧ w = min x y
    have hw_ex : ∃ w, w ∈ restA ∧ B = (a + 1) :: incVal restA w ∧ w = min x y := by
      have hx_le_a : x ≤ a := sortedDesc_head_ge_mem hA_gr.1 hx_mem
      by_cases hxa : x = a
      · subst x
        have hM_eq : incVal (a :: restA) a = (a + 1) :: restA := incVal_cons_self hA_gr.1
        rw [hM_eq] at hy_mem hB_eq
        have hy_lt : y < a + 1 := by
          have hmem : y + 1 ∈ B := by
            rw [hB_eq, ← Multiset.mem_coe, incVal_coe]; exact Multiset.mem_cons_self _ _
          have := sortedDesc_head_ge_mem hB_gr.1 hmem
          omega
        have hy_restA : y ∈ restA := by
          rcases List.mem_cons.mp hy_mem with rfl | h
          · omega
          · exact h
        have hM_sorted : SortedDesc ((a + 1) :: restA) := by rw [← hM_eq]; exact incVal_sorted _ _
        refine ⟨y, hy_restA, ?_, by omega⟩
        rw [hB_eq]; exact incVal_cons_of_lt hM_sorted hy_lt
      · have hx_lt : x < a := by omega
        have hx_restA : x ∈ restA := by
          rcases List.mem_cons.mp hx_mem with rfl | h
          · omega
          · exact h
        have hM_eq : incVal (a :: restA) x = a :: incVal restA x :=
          incVal_cons_of_lt hA_gr.1 hx_lt
        rw [hM_eq] at hy_mem hB_eq
        have hM_sorted : SortedDesc (a :: incVal restA x) := by rw [← hM_eq]; exact incVal_sorted _ _
        have hy_le_a : y ≤ a := sortedDesc_head_ge_mem hM_sorted hy_mem
        have hya : y = a := by
          have hB0_mem : B[0]'hB_pos ∈ incVal (a :: incVal restA x) y := by rw [← hB_eq]; exact List.getElem_mem _
          rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hB0_mem
          rcases hB0_mem with h1 | h2
          · omega
          · have hle := sortedDesc_head_ge_mem hM_sorted (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h2))
            simp only [List.getElem_cons_zero] at hle
            omega
        subst hya
        refine ⟨x, hx_restA, ?_, by omega⟩
        rw [hB_eq]; exact incVal_cons_self hM_sorted
    obtain ⟨w, hw_restA, hB_cons, hw_eq⟩ := hw_ex
    rw [hB_cons, havelHakimiStep_eq_decTop, havelHakimiStep_eq_decTop]
    have ha_lt_restA : a < restA.length := by simp only [List.length_cons] at hA1; omega
    have hw_le : w ≤ restA[a]'ha_lt_restA := by
      simpa only [List.getElem_cons_succ, ← hw_eq] using hmin_le
    -- Apply decTop_succ to restA at a, and decTop_incVal to restA at a + 1
    have hsucc := decTop_succ ha_lt_restA
    -- Every element of restA.take (a + 1) is ≥ 1?
    -- Wait: what if restA[a] = 0? Then w ≤ 0 ⇒ w = 0, and IsGraphic ((a+1) :: incVal restA 0) has all (a+1) top elements of incVal restA 0 ≥ 1!
    -- Wait: if restA[a] = 0, then decTop (a + 1) (incVal restA 0):
    -- incVal restA 0 replaces one 0 in restA.drop a by 1, so incVal restA 0 has a + 1 positive elements,
    -- specifically restA.take a (all ≥ 1) and that 1 (at index a)!
    -- So decTop (a + 1) (incVal restA 0) decrements restA.take a by 1 and that 1 back to 0 → LITERALLY decTop a restA!
    by_cases hra0 : restA[a]'ha_lt_restA = 0
    · have hw0 : w = 0 := by omega
      subst hw0
      -- Show decTop (a + 1) (incVal restA 0) = decTop a restA!
      rcases isGraphic_head_le hA_gr with ⟨_, hposA⟩
      have hinc_split : incVal restA 0 = restA.take a ++ incVal (restA.drop a) 0 := by
        have h0_drop : 0 ∈ restA.drop a := by
          rw [List.drop_eq_getElem_cons ha_lt_restA, hra0]; exact List.mem_cons_self ..
        have hsorted_rhs : SortedDesc (restA.take a ++ incVal (restA.drop a) 0) := by
          unfold SortedDesc; rw [List.pairwise_append]
          refine ⟨hrestA_sorted.sublist (List.take_sublist a restA), incVal_sorted _ _, ?_⟩
          intro u hu v hv
          have hu1 : 1 ≤ u := hposA u hu
          have hv1 : v ≤ 1 := by
            rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hv
            rcases hv with rfl | hv2
            · exact le_rfl
            · have hv_d : v ∈ restA.drop a := Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hv2)
              rw [List.mem_iff_getElem] at hv_d
              rcases hv_d with ⟨j, hj, rfl⟩
              rw [List.getElem_drop]
              have haj : a + j < restA.length := by rw [List.length_drop] at hj; omega
              have := sortedDesc_getElem_antitone hrestA_sorted ha_lt_restA haj (by omega)
              omega
          omega
        apply sortedDesc_eq_of_perm (incVal_sorted _ _) hsorted_rhs
        rw [← Multiset.coe_eq_coe, incVal_coe, ← Multiset.coe_add, incVal_coe, Multiset.add_cons]
        congr 1
        have hsp : (restA : Multiset ℕ) = (restA.take a : Multiset ℕ) + (restA.drop a : Multiset ℕ) := by
          rw [Multiset.coe_add, List.take_append_drop]
        rw [hsp, Multiset.erase_add_right_pos _ (Multiset.mem_coe.mpr h0_drop)]
      have hdrop_zero : ∀ z ∈ restA.drop a, z = 0 := by
        intro z hz
        rw [List.mem_iff_getElem] at hz
        rcases hz with ⟨j, hj, rfl⟩
        rw [List.getElem_drop]
        have haj : a + j < restA.length := by rw [List.length_drop] at hj; omega
        have := sortedDesc_getElem_antitone hrestA_sorted ha_lt_restA haj (by omega)
        omega
      have hinc_drop : incVal (restA.drop a) 0 = 1 :: (restA.drop (a + 1)) := by
        have hdrop_eq : restA.drop a = 0 :: restA.drop (a + 1) := by
          rw [List.drop_eq_getElem_cons ha_lt_restA, hra0]
        rw [hdrop_eq]
        exact incVal_cons_self (by rw [← hdrop_eq]; exact hrestA_sorted.sublist (List.drop_sublist a restA))
      have heq_dec : decTop (a + 1) (incVal restA 0) = decTop a restA := by
        apply sortedDesc_eq_of_perm (decTop_sorted _ _) (decTop_sorted _ _)
        rw [← Multiset.coe_eq_coe, decTop_coe, decTop_coe, hinc_split, hinc_drop]
        have hlen_t : (restA.take a).length = a := by rw [List.length_take]; omega
        have htake1 : (restA.take a ++ 1 :: restA.drop (a + 1)).take (a + 1) = restA.take a ++ [1] := by
          rw [List.take_append, hlen_t]
          simp
        have hdrop1 : (restA.take a ++ 1 :: restA.drop (a + 1)).drop (a + 1) = restA.drop (a + 1) := by
          rw [List.drop_append, hlen_t]
          simp
        rw [htake1, hdrop1, List.map_append, List.map_singleton, ← Multiset.coe_add,
            List.drop_eq_getElem_cons ha_lt_restA, hra0]
        change (((restA.take a).map (· - 1) : Multiset ℕ) + (0 ::ₘ 0)) + (restA.drop (a + 1) : Multiset ℕ) =
          ((restA.take a).map (· - 1) : Multiset ℕ) + (0 ::ₘ (restA.drop (a + 1) : Multiset ℕ))
        simp only [Multiset.add_cons, Multiset.add_zero, Multiset.cons_add]
      rw [heq_dec]
      exact Dom.refl _
    · -- restA[a] ≥ 1, so every element of restA.take (a + 1) is ≥ 1!
      have hpos1 : ∀ z ∈ restA.take (a + 1), 1 ≤ z := by
        intro z hz
        rw [List.mem_iff_getElem] at hz
        rcases hz with ⟨i, hi, rfl⟩
        rw [List.getElem_take]
        have hi_len : i < restA.length := by rw [List.length_take] at hi; omega
        have hi' : i ≤ a := by rw [List.length_take] at hi; omega
        have := sortedDesc_getElem_antitone hrestA_sorted hi_len ha_lt_restA hi'
        omega
      have hinc := decTop_incVal hrestA_sorted (by omega : a + 1 ≤ restA.length) hpos1 hw_restA
      split_ifs at hinc with hcond
      · -- w ≥ restA[a], so w = restA[a], hence B' = incVal (decVal A' w) (w - 1) = A'
        have hweq : w = restA[a]'ha_lt_restA := by
          have := hcond.2 (by omega : a + 1 - 1 < restA.length)
          simp only [Nat.add_sub_cancel] at this
          omega
        rw [hinc.1, hsucc.1, ← hweq, incVal_decVal_eq (decTop_sorted _ _) (by rw [hweq]; exact hsucc.2) (by omega)]
        exact Dom.refl _
      · -- w < restA[a], so B' = incVal (decVal A' restA[a]) w, while A' = incVal (decVal A' restA[a]) (restA[a] - 1)
        rw [hinc.1, hsucc.1]
        have hA'_eq : decTop a restA = incVal (decVal (decTop a restA) (restA[a]'ha_lt_restA)) (restA[a]'ha_lt_restA - 1) :=
          (incVal_decVal_eq (decTop_sorted _ _) hsucc.2 (Nat.one_le_iff_ne_zero.mpr hra0)).symm
        have hw_lt : w < restA[a]'ha_lt_restA := by
          by_contra hge; push Not at hge
          exact hcond ⟨by omega, fun _ => hge⟩
        have hr_mem : restA[a]'ha_lt_restA - 1 ∈ decVal (decTop a restA) (restA[a]'ha_lt_restA) := by
          rw [← Multiset.mem_coe, decVal_coe]; exact Multiset.mem_cons_self _ _
        have hw_mem_d : w ∈ decVal (decTop a restA) (restA[a]'ha_lt_restA) := by
          rw [← hsucc.1]; exact hinc.2
        conv_lhs => rw [hA'_eq]
        exact dom_incVal_of_le hr_mem hw_mem_d (by omega)

private lemma elimSeq_le_of_goodPlusTwo {N : ℕ}
    (hIH : ∀ π' σ', π'.length < N → IsGraphic π' → IsGraphic σ' → Dom π' σ' → Dom (elimSeq π') (elimSeq σ')) :
    ∀ (m : ℕ) (A B : List ℕ), A.length ≤ m → A.length ≤ N → GoodPlusTwo A B →
      ∀ k, ((elimSeq B).take k).sum ≤ 1 + ((elimSeq A).take k).sum
  | 0, A, _, hlen, _, hG, _ => by
    obtain ⟨_, _, _, _, _, _, _, hA_pos, _, _, _⟩ := hG
    omega
  | m + 1, A, B, hlen, hlenN, hG, k => by
    have hA_gr := hG.1
    have hB_gr := hG.2.1
    rcases hG with ⟨_, _, x, y, hx_mem, hy_mem, hB_eq, hA_pos, hB0_le, hA1_g, hmin_g⟩
    have hG : GoodPlusTwo A B := ⟨hA_gr, hB_gr, x, y, hx_mem, hy_mem, hB_eq, hA_pos, hB0_le, hA1_g, hmin_g⟩
    have hB_len : B.length = A.length := by rw [hB_eq, incVal_length hy_mem, incVal_length hx_mem]
    have hB_pos : 0 < B.length := by omega
    have hB0_ge : A[0]'hA_pos ≤ B[0]'hB_pos := by
      have h1 := incVal_head_ge hx_mem
      have h2 := incVal_head_ge hy_mem
      simpa [hB_eq] using le_trans h1 h2
    by_cases hA0_zero : A[0]'hA_pos = 0
    · -- Base case: A is all zeros, B.sum = 2, so (elimSeq B).sum = 1
      have hA_sum0 : A.sum = 0 := List.sum_eq_zero_iff.mpr fun w hw => by
        have := sortedDesc_head_ge_mem hA_gr.1 hw; omega
      have hB_sum2 : B.sum = 2 := by rw [hB_eq, incVal_sum hy_mem, incVal_sum hx_mem]; omega
      have helimB_sum : 2 * (elimSeq B).sum = B.sum := elimSeq_sum B.length B le_rfl hB_gr
      have htake_le : ((elimSeq B).take k).sum ≤ (elimSeq B).sum := by
        have := congrArg List.sum (List.take_append_drop k (elimSeq B))
        rw [List.sum_append] at this; omega
      omega
    · -- A[0] > 0, so B[0] = A[0] or B[0] = A[0] + 1
      cases A with
      | nil => simp at hA_pos
      | cons a restA =>
        cases B with
        | nil => simp at hB_pos
        | cons b restB =>
          simp only [List.getElem_cons_zero] at hB0_le hB0_ge hA0_zero
          have ha_pos : 0 < a := by omega
          have hb_pos : 0 < b := by omega
          have helimA : elimSeq (a :: restA) = a :: elimSeq (havelHakimiStep (a :: restA)) := by
            have : a = (a - 1) + 1 := by omega
            rw [this, elimSeq_succ]
          have helimB : elimSeq (b :: restB) = b :: elimSeq (havelHakimiStep (b :: restB)) := by
            have : b = (b - 1) + 1 := by omega
            rw [this, elimSeq_succ]
          rw [helimA, helimB]
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.take_succ_cons, List.sum_cons]
            by_cases hba : b = a
            · -- Propagation (Lemma 2)
              have hG' := goodPlusTwo_hh_step hG (fun _ _ => by simpa using hba)
              have hlen' : (havelHakimiStep (a :: restA)).length ≤ m := by
                rw [havelHakimiStep_length_cons]; simp at hlen; omega
              have hlenN' : (havelHakimiStep (a :: restA)).length ≤ N := by
                rw [havelHakimiStep_length_cons]; simp at hlenN; omega
              have hrec := elimSeq_le_of_goodPlusTwo hIH m _ _ hlen' hlenN' hG' k'
              omega
            · -- Exit (Lemma 3): b = a + 1
              have hba1 : b = a + 1 := by omega
              have hdom' := dom_hh_step_of_goodPlusTwo_exit hG
                (fun _ _ => by simpa using hba1) (fun _ => by simpa using ha_pos)
              have hlen_lt : (havelHakimiStep (a :: restA)).length < N := by
                rw [havelHakimiStep_length_cons]; simp at hlenN; omega
              have hdom_elim := hIH _ _ hlen_lt (isGraphic_hh_step hA_gr) (isGraphic_hh_step hB_gr) hdom'
              have hk' := hdom_elim.2.2 k'
              omega

private lemma triesch_dom_aux : ∀ (n : ℕ) (m : ℕ) (π σ : List ℕ),
    π.length ≤ n → sumSq π ≤ m → IsGraphic π → IsGraphic σ → Dom π σ →
    Dom (elimSeq π) (elimSeq σ)
  | 0, _, π, σ, hlen, _, _, _, hdom => by
    cases π with
    | nil =>
      have hσ : σ = [] := List.eq_nil_of_length_eq_zero (by simpa using hdom.1.symm)
      subst hσ; exact Dom.refl _
    | cons _ _ => simp at hlen
  | n + 1, 0, π, σ, _, hsq, hπ, hσ, hdom => by
    -- sumSq π = 0 ⇒ every element of π is 0 ⇒ π.sum = 0 ⇒ σ.sum = 0 ⇒ π = σ
    have hπ0 : ∀ x ∈ π, x = 0 := by
      intro x hx
      have hx2 : x * x ≤ sumSq π := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun z => z * z) hx)
        exact this
      nlinarith
    have hσ0 : ∀ x ∈ σ, x = 0 := by
      have hπs : π.sum = 0 := List.sum_eq_zero_iff.mpr hπ0
      have hσs : σ.sum = 0 := by rw [← hdom.2.1, hπs]
      exact List.sum_eq_zero_iff.mp hσs
    have heq : π = σ := List.ext_getElem hdom.1 fun k hk1 hk2 => by
      rw [hπ0 _ (List.getElem_mem hk1), hσ0 _ (List.getElem_mem hk2)]
    subst heq; exact Dom.refl _
  | n + 1, m + 1, π, σ, hlen, hsq, hπ, hσ, hdom => by
    by_cases heq : π = σ
    · subst heq; exact Dom.refl _
    · obtain ⟨i, j, hi, hj, hij, hgap, hi_last, hτ_eq_L, hdom_πτ, hdom_τσ, hsq_lt⟩ :=
        dom_decomp hπ.1 hσ.1 hdom heq
      set τ := incVal (decVal π (π[i]'hi)) (π[j]'hj)
      have hu_mem : π[i]'hi ∈ π := List.getElem_mem hi
      have hv_erase : π[j]'hj ∈ π.erase (π[i]'hi) := by
        rw [List.mem_erase_of_ne (by omega)]; exact List.getElem_mem hj
      have hv_mem : π[j]'hj ∈ π := List.getElem_mem hj
      have hτ_gr : IsGraphic τ := by
        have h := isGraphic_robin_hood hπ hgap hu_mem hv_mem
        have hsort_eq : sortDesc ((π.erase (π[i]'hi)).erase (π[j]'hj) ++ [π[i]'hi - 1, π[j]'hj + 1]) = τ := by
          apply sortedDesc_eq_of_perm (sortDesc_sorted _) (incVal_sorted _ _)
          rw [← Multiset.coe_eq_coe, Multiset.coe_eq_coe.mpr (sortDesc_perm _), incVal_coe, decVal_coe]
          rw [← Multiset.coe_add, ← Multiset.coe_erase, ← Multiset.coe_erase]
          change ((π : Multiset ℕ).erase (π[i]'hi)).erase (π[j]'hj) + ((π[i]'hi - 1) ::ₘ (π[j]'hj + 1) ::ₘ 0) =
            (π[j]'hj + 1) ::ₘ ((π[i]'hi - 1) ::ₘ (π : Multiset ℕ).erase (π[i]'hi)).erase (π[j]'hj)
          rw [Multiset.erase_cons_tail _ (by omega : π[i]'hi - 1 ≠ π[j]'hj)]
          simp only [Multiset.add_cons, Multiset.add_zero]
          rw [Multiset.cons_swap]
        rwa [hsort_eq] at h
      have hτ_len : τ.length ≤ n + 1 := by rw [← hdom_πτ.1]; exact hlen
      have hdom_elim_τσ : Dom (elimSeq τ) (elimSeq σ) :=
        triesch_dom_aux (n + 1) m τ σ hτ_len (by omega) hτ_gr hσ hdom_τσ
      -- Now prove Dom (elimSeq π) (elimSeq τ)
      have hdom_elim_πτ : Dom (elimSeq π) (elimSeq τ) := by
        have helim_len : (elimSeq π).length = (elimSeq τ).length := by
          rw [elimSeq_length, elimSeq_length, hdom_πτ.1]
        have helim_sum : (elimSeq π).sum = (elimSeq τ).sum := by
          have h1 := elimSeq_sum π.length π le_rfl hπ
          have h2 := elimSeq_sum τ.length τ le_rfl hτ_gr
          have h3 := hdom_πτ.2.1
          omega
        refine ⟨helim_len, helim_sum, fun k => ?_⟩
        cases π with
        | nil => simp at hi
        | cons d rest =>
          have hd_pos : 0 < d := by
            have := sortedDesc_head_ge_mem hπ.1 (List.getElem_mem hi)
            simp only [List.getElem_cons_zero] at this; omega
          have helim_π : elimSeq (d :: rest) = d :: elimSeq (havelHakimiStep (d :: rest)) := by
            have : d = (d - 1) + 1 := by omega
            rw [this, elimSeq_succ]
          -- Outer IH for strictly shorter lists (length ≤ n)
          have hIH_short : ∀ π' σ', π'.length < n + 1 → IsGraphic π' → IsGraphic σ' → Dom π' σ' →
              Dom (elimSeq π') (elimSeq σ') :=
            fun π' σ' hlt h1 h2 hd' => triesch_dom_aux n (sumSq π') π' σ' (by omega) le_rfl h1 h2 hd'
          cases i with
          | zero =>
            -- Case 2: i = 0, so τ = (d - 1) :: incVal rest (rest[j - 1])
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hgap hi_last hτ_eq_L τ
              have hj'_lt : j' < rest.length := by simp at hj; omega
              have hz_mem : rest[j']'hj'_lt ∈ rest := List.getElem_mem hj'_lt
              have hstrict : ∀ w ∈ rest, w < d := by
                intro w hw
                rw [List.mem_iff_getElem] at hw
                rcases hw with ⟨p, hp, rfl⟩
                exact hi_last (p + 1) (by simp; omega) (by omega)
              have hτ_cons : τ = (d - 1) :: incVal rest (rest[j']'hj'_lt) := by
                have hsorted_rhs : SortedDesc ((d - 1) :: incVal rest (rest[j']'hj'_lt)) := by
                  unfold SortedDesc; rw [List.pairwise_cons]
                  refine ⟨?_, incVal_sorted _ _⟩
                  intro w hw
                  rw [← Multiset.mem_coe, incVal_coe, Multiset.mem_cons] at hw
                  rcases hw with rfl | hw2
                  · omega
                  · have := hstrict w (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hw2)); omega
                apply sortedDesc_eq_of_perm (incVal_sorted _ _) hsorted_rhs
                rw [← Multiset.coe_eq_coe]
                rw [incVal_coe, decVal_coe]
                change (rest[j']'hj'_lt + 1) ::ₘ ((d - 1) ::ₘ (d ::ₘ (rest : Multiset ℕ)).erase d).erase (rest[j']'hj'_lt) =
                  (d - 1) ::ₘ ((incVal rest (rest[j']'hj'_lt) : List ℕ) : Multiset ℕ)
                rw [Multiset.erase_cons_head, Multiset.erase_cons_tail _ (by omega),
                    incVal_coe, Multiset.cons_swap]
              have hτ_gr' : IsGraphic ((d - 1) :: incVal rest (rest[j']'hj'_lt)) := by
                rwa [← hτ_cons]
              have hG := goodPlusTwo_of_case2 hπ hτ_gr' hz_mem hgap hstrict
              have hhh_len : (havelHakimiStep (d :: rest)).length ≤ n := by
                rw [havelHakimiStep_length_cons]; simp at hlen; omega
              have helim_τ : elimSeq τ = (d - 1) :: elimSeq (havelHakimiStep ((d - 1) :: incVal rest (rest[j']'hj'_lt))) := by
                rw [hτ_cons]
                have hd1_pos : 0 < d - 1 := by omega
                have : d - 1 = (d - 2) + 1 := by omega
                rw [this, elimSeq_succ]
              rw [helim_π, helim_τ]
              cases k with
              | zero => simp
              | succ k' =>
                simp only [List.take_succ_cons, List.sum_cons]
                have hrec := elimSeq_le_of_goodPlusTwo (N := n + 1) hIH_short n _ _ hhh_len (by omega) hG k'
                omega
          | succ i' =>
            -- Case 1: i = i' + 1 > 0, so τ = d :: incVal (decVal rest rest[i']) rest[j']
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hgap hτ_eq_L τ
              have hi'_lt : i' < rest.length := by simp at hi; omega
              have hj'_lt : j' < rest.length := by simp at hj; omega
              have hu_rest : rest[i']'hi'_lt ∈ rest := List.getElem_mem hi'_lt
              have hv_erase : rest[j']'hj'_lt ∈ rest.erase (rest[i']'hi'_lt) := by
                rw [List.mem_erase_of_ne (by omega)]
                exact List.getElem_mem hj'_lt
              have hτ_cons : τ = d :: incVal (decVal rest (rest[i']'hi'_lt)) (rest[j']'hj'_lt) := by
                apply sortedDesc_eq_of_perm (incVal_sorted _ _)
                · unfold SortedDesc; rw [List.pairwise_cons]
                  refine ⟨?_, incVal_sorted _ _⟩
                  intro w hw
                  rw [← Multiset.mem_coe, incVal_coe, decVal_coe, Multiset.mem_cons] at hw
                  rcases hw with rfl | hw2
                  · have := (List.pairwise_cons.mp hπ.1).1 (rest[i']'hi'_lt) hu_rest; omega
                  · have hw3 := Multiset.mem_of_mem_erase hw2
                    rw [Multiset.mem_cons] at hw3
                    rcases hw3 with rfl | hw4
                    · have := (List.pairwise_cons.mp hπ.1).1 (rest[i']'hi'_lt) hu_rest; omega
                    · exact (List.pairwise_cons.mp hπ.1).1 w (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hw4))
                · rw [← Multiset.coe_eq_coe]
                  rw [incVal_coe, decVal_coe]
                  change (rest[j']'hj'_lt + 1) ::ₘ ((rest[i']'hi'_lt - 1) ::ₘ (d ::ₘ (rest : Multiset ℕ)).erase (rest[i']'hi'_lt)).erase (rest[j']'hj'_lt) =
                    d ::ₘ ((incVal (decVal rest (rest[i']'hi'_lt)) (rest[j']'hj'_lt) : List ℕ) : Multiset ℕ)
                  have hd_ge_u : rest[i']'hi'_lt ≤ d := (List.pairwise_cons.mp hπ.1).1 _ hu_rest
                  have hne_dv : rest[j']'hj'_lt ≠ d := by omega
                  rw [incVal_coe, decVal_coe]
                  by_cases hdu : rest[i']'hi'_lt = d
                  · rw [hdu, Multiset.erase_cons_head]
                    have hu_m : d ∈ (rest : Multiset ℕ) := by rw [← hdu]; exact Multiset.mem_coe.mpr hu_rest
                    have h1 : (d ::ₘ (rest : Multiset ℕ).erase d) = (rest : Multiset ℕ) := Multiset.cons_erase hu_m
                    rw [Multiset.erase_cons_tail _ (by omega : d - 1 ≠ rest[j']'hj'_lt)]
                    rw [Multiset.erase_cons_tail _ (by omega : d - 1 ≠ rest[j']'hj'_lt)]
                    conv_lhs => rw [← h1]
                    rw [Multiset.erase_cons_tail _ (Ne.symm hne_dv)]
                    rw [Multiset.cons_swap (d - 1) d, Multiset.cons_swap]
                  · rw [Multiset.erase_cons_tail _ (Ne.symm hdu), Multiset.cons_swap,
                        Multiset.erase_cons_tail _ (Ne.symm hne_dv), Multiset.cons_swap]
              have hdom_hh := dom_hh_step_of_case1 hπ hu_rest hv_erase hgap
              have hτ_gr' : IsGraphic (d :: incVal (decVal rest (rest[i']'hi'_lt)) (rest[j']'hj'_lt)) := by
                rwa [← hτ_cons]
              have hdom_elim_hh := hIH_short _ _ (by rw [havelHakimiStep_length_cons]; simp at hlen; omega)
                (isGraphic_hh_step hπ) (isGraphic_hh_step hτ_gr') hdom_hh
              have helim_τ : elimSeq τ = d :: elimSeq (havelHakimiStep (d :: incVal (decVal rest (rest[i']'hi'_lt)) (rest[j']'hj'_lt))) := by
                rw [hτ_cons]
                have : d = (d - 1) + 1 := by omega
                rw [this, elimSeq_succ]
              rw [helim_π, helim_τ]
              exact (Dom.cons hdom_elim_hh).2.2 k
      exact hdom_elim_πτ.trans hdom_elim_τσ

private lemma triesch_dom {π σ : List ℕ} (hπ : IsGraphic π) (hσ : IsGraphic σ) (hdom : Dom π σ) :
    Dom (elimSeq π) (elimSeq σ) :=
  triesch_dom_aux π.length (sumSq π) π σ le_rfl le_rfl hπ hσ hdom

/-! #### Residue ≤ Independence Number via vertex deletion and Triesch's theorem -/

private lemma excess_decTop_le_of_sub {S : List ℕ} (hS : SortedDesc S) {d : ℕ} (hd : d ≤ S.length)
    {N : Multiset ℕ} (hN_le : N ≤ (S : Multiset ℕ)) (hN_card : N.card = d)
    {R : List ℕ} (hR_coe : (R : Multiset ℕ) = N.map (· - 1) + ((S : Multiset ℕ) - N))
    (t : ℕ) :
    excess (decTop d S) t ≤ excess R t := by
  -- Helper: for any list/multiset M with all elements ≥ 1,
  -- (M.map (fun x => (x - 1) - t)).sum + (M.filter (· > t)).card = (M.map (fun x => x - t)).sum
  have hsub_drop : ∀ (M : Multiset ℕ),
      (M.map (fun x => (x - 1) - t)).sum + (M.filter (fun x => t < x)).card =
      (M.map (fun x => x - t)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      split_ifs with hlt
      · rw [Multiset.card_add, Multiset.card_singleton]; omega
      · have h1 : a - 1 - t = 0 := by omega
        have h2 : a - t = 0 := by omega
        rw [h1, h2, zero_add, zero_add, zero_add]; exact ih
  -- Rewrite excess in terms of Multiset.sum
  have hex_m : ∀ (L : List ℕ), excess L t = ((L : Multiset ℕ).map (fun x => x - t)).sum := by
    intro L; unfold excess; rw [← Multiset.sum_coe, Multiset.map_coe]
  rw [hex_m, hex_m, decTop_coe, hR_coe, Multiset.map_add, Multiset.sum_add, Multiset.map_add, Multiset.sum_add]
  -- For decTop d S:
  have hS_split1 : (S : Multiset ℕ) = (S.take d : Multiset ℕ) + (S.drop d : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have hS_split2 : (S : Multiset ℕ) = N + ((S : Multiset ℕ) - N) := (add_tsub_cancel_of_le hN_le).symm
  have h1 := hsub_drop (S.take d : Multiset ℕ)
  have h2 := hsub_drop N
  have hmap1 : (((S.take d).map (· - 1) : List ℕ) : Multiset ℕ).map (fun x => x - t) =
      (S.take d : Multiset ℕ).map (fun x => (x - 1) - t) := by
    rw [← Multiset.map_coe, Multiset.map_map]; rfl
  have hmap2 : (N.map (· - 1)).map (fun x => x - t) = N.map (fun x => (x - 1) - t) := by
    rw [Multiset.map_map]; rfl
  rw [hmap1, hmap2]
  have hS_sum1 : ((S : Multiset ℕ).map (fun x => x - t)).sum =
      ((S.take d : Multiset ℕ).map (fun x => x - t)).sum + ((S.drop d : Multiset ℕ).map (fun x => x - t)).sum := by
    conv_lhs => rw [hS_split1, Multiset.map_add, Multiset.sum_add]
  have hS_sum2 : ((S : Multiset ℕ).map (fun x => x - t)).sum =
      (N.map (fun x => x - t)).sum + (((S : Multiset ℕ) - N).map (fun x => x - t)).sum := by
    conv_lhs => rw [hS_split2, Multiset.map_add, Multiset.sum_add]
  -- So it suffices to show (N.filter (t < ·)).card ≤ ((S.take d : Multiset ℕ).filter (t < ·)).card!
  suffices hcard : (N.filter (fun x => t < x)).card ≤ ((S.take d : Multiset ℕ).filter (fun x => t < x)).card by
    omega
  by_cases hdrop_pos : ∃ x ∈ S.drop d, t < x
  · -- Then every element of S.take d is > t, so ((S.take d).filter (t < ·)).card = d ≥ (N.filter _).card
    obtain ⟨x, hx, hxt⟩ := hdrop_pos
    have htake_all : ((S.take d : Multiset ℕ).filter (fun z => t < z)) = (S.take d : Multiset ℕ) := by
      rw [Multiset.filter_eq_self]
      intro z hz
      have hz' := Multiset.mem_coe.mp hz
      rw [List.mem_iff_getElem] at hz' hx
      rcases hz' with ⟨i, hi, rfl⟩
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.getElem_take]; rw [List.getElem_drop] at hxt
      have hi' : i < S.length := by rw [List.length_take] at hi; omega
      have hi_d : i < d := by rw [List.length_take] at hi; omega
      have hdj : d + j < S.length := by rw [List.length_drop] at hj; omega
      have := sortedDesc_getElem_antitone hS hi' hdj (by omega)
      omega
    rw [htake_all, Multiset.coe_card, List.length_take, min_eq_left hd]
    calc (N.filter (fun z => t < z)).card ≤ N.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ = d := hN_card
  · push Not at hdrop_pos
    have hdrop_filt : (S.drop d : Multiset ℕ).filter (fun z => t < z) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz
      have := hdrop_pos z (Multiset.mem_coe.mp hz)
      simp; omega
    have hfilt_eq : ((S.take d : Multiset ℕ).filter (fun z => t < z)).card =
        ((S : Multiset ℕ).filter (fun z => t < z)).card := by
      rw [hS_split1, Multiset.filter_add, hdrop_filt, add_zero]
    rw [hfilt_eq]
    exact Multiset.card_le_card (Multiset.filter_le_filter _ hN_le)

private lemma residue_le_indepNum_aux : ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n →
    residue G ≤ G.indepNum
  | 0, V, _, _, G, _, hcard => by
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hseq : degSeq G = [] := by
      rw [List.eq_nil_iff_length_eq_zero, degSeq_length, hcard]
    have hres : residue G = 0 := by
      unfold residue
      have : (Finset.univ.val.map (fun v => G.degree v)).sort (· ≥ ·) = degSeq G := rfl
      rw [this, hseq, residueAux_nil]
    omega
  | n + 1, V, _, _, G, _, hcard => by
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hdeg_nonempty : 0 < (degSeq G).length := by rw [degSeq_length]; omega
    -- Pick a vertex v₀ of maximum degree
    obtain ⟨v₀, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
    set d := G.degree v₀
    have hd_head : (degSeq G)[0]'hdeg_nonempty = d := by
      have hmem_d : d ∈ degSeq G := by
        rw [← Multiset.mem_coe, degSeq_coe]
        exact Multiset.mem_map_of_mem (fun v => G.degree v) (Finset.mem_univ v₀)
      have hle1 : d ≤ (degSeq G)[0]'hdeg_nonempty := sortedDesc_head_ge_mem (degSeq_sorted G) hmem_d
      have hmem0 : (degSeq G)[0]'hdeg_nonempty ∈ degSeq G := List.getElem_mem _
      rw [← Multiset.mem_coe, degSeq_coe, Multiset.mem_map] at hmem0
      rcases hmem0 with ⟨v, _, hv_eq⟩
      have hle2 := hv₀.2 v (Finset.mem_univ v)
      omega
    by_cases hd0 : d = 0
    · -- All vertices have degree 0 → empty graph → indepNum = n + 1, residue = n + 1
      have hres_le : residue G ≤ n + 1 := by
        unfold residue
        have hlen : ((Finset.univ.val.map (fun v => G.degree v)).sort (· ≥ ·)).length = n + 1 := by
          change (degSeq G).length = n + 1; rw [degSeq_length, hcard]
        calc residueAux ((Finset.univ.val.map (fun v => G.degree v)).sort (· ≥ ·))
            ≤ ((Finset.univ.val.map (fun v => G.degree v)).sort (· ≥ ·)).length := residueAux_le_length _
          _ = n + 1 := hlen
      have hindep : G.IsNIndepSet (n + 1) (Finset.univ : Finset V) := by
        refine ⟨?_, by simp [hcard]⟩
        intro u _ v _ huv hadj
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
        have hle := hv₀.2 u (Finset.mem_univ u)
        omega
      have hle_indep : n + 1 ≤ G.indepNum := by
        have := hindep.1.card_le_indepNum
        simpa [hcard] using this
      omega
    · -- d > 0: delete v₀ and consider G' = G.induce {v : V | v ≠ v₀}
      set V' := {v : V // v ≠ v₀}
      set G' : SimpleGraph V' := G.induce {v : V | v ≠ v₀}
      have hcard' : Fintype.card V' = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      -- IH: residue G' ≤ G'.indepNum
      have hIH : residue G' ≤ G'.indepNum := residue_le_indepNum_aux n G' hcard'
      -- G'.indepNum ≤ G.indepNum
      have hindep_le : G'.indepNum ≤ G.indepNum := by
        obtain ⟨s, hs⟩ := G'.exists_isNIndepSet_indepNum
        have hs_G : G.IsNIndepSet G'.indepNum (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
          intro x hx y hy hxy hadj
          rw [Finset.mem_coe, Finset.mem_map] at hx hy
          rcases hx with ⟨x', hx', rfl⟩
          rcases hy with ⟨y', hy', rfl⟩
          have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
          exact hs.1 hx' hy' hxy' hadj
        have := hs_G.1.card_le_indepNum
        rwa [hs_G.2] at this
      -- Now relate degSeq G = d :: S and degSeq G' to show Dom (degSeq G') (decTop d S)
      set S_fin : Finset V := Finset.univ.erase v₀
      set S : List ℕ := sortDesc (S_fin.val.map (fun v => G.degree v)).toList
      have hS_coe : (S : Multiset ℕ) = S_fin.val.map (fun v => G.degree v) := by
        unfold S
        rw [Multiset.coe_eq_coe.mpr (sortDesc_perm _), Multiset.coe_toList]
      have hdegG_cons : degSeq G = d :: S := by
        have hsorted_rhs : SortedDesc (d :: S) := by
          unfold SortedDesc; rw [List.pairwise_cons]
          refine ⟨?_, sortDesc_sorted _⟩
          intro x hx
          rw [← Multiset.mem_coe, hS_coe, Multiset.mem_map] at hx
          rcases hx with ⟨v, _, rfl⟩
          exact hv₀.2 v (Finset.mem_univ v)
        apply sortedDesc_eq_of_perm (degSeq_sorted G) hsorted_rhs
        rw [← Multiset.coe_eq_coe, degSeq_coe]
        change Finset.univ.val.map (fun v => G.degree v) = d ::ₘ (S : Multiset ℕ)
        rw [hS_coe]
        have huniv : Finset.univ.val = v₀ ::ₘ S_fin.val := by
          change Finset.univ.val = v₀ ::ₘ (Finset.univ.erase v₀).val
          rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ v₀)]
        rw [huniv, Multiset.map_cons]
      -- Compute (degSeq G' : Multiset ℕ) = N.map (· - 1) + ((S : Multiset ℕ) - N)
      set N_fin : Finset V := G.neighborFinset v₀
      have hN_sub : N_fin ⊆ S_fin := by
        intro v hv
        rw [Finset.mem_erase]
        exact ⟨G.ne_of_adj ((G.mem_neighborFinset v₀ v).mp hv).symm, Finset.mem_univ v⟩
      set N : Multiset ℕ := N_fin.val.map (fun v => G.degree v)
      have hN_le : N ≤ (S : Multiset ℕ) := by
        rw [hS_coe]
        exact Multiset.map_le_map (Finset.val_le_iff.mpr hN_sub)
      have hN_card : N.card = d := by
        simp [N, N_fin, G.card_neighborFinset_eq_degree, d]
      have hN_pos : ∀ x ∈ N, 1 ≤ x := by
        intro x hx
        rw [Multiset.mem_map] at hx
        rcases hx with ⟨v, hv, rfl⟩
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset v v₀).mpr ((G.mem_neighborFinset v₀ v).mp hv).symm⟩
      -- Degree of u ∈ V' in G' is G.degree u.1 - (if G.Adj v₀ u.1 then 1 else 0)
      have hdeg_G' : ∀ u : V', G'.degree u = G.degree u.1 - (if u.1 ∈ N_fin then 1 else 0) := by
        intro u
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        have hbij : (G'.neighborFinset u).card = ((G.neighborFinset u.1).erase v₀).card := by
          apply Finset.card_bij (fun w _ => w.1)
          · intro w hw
            rw [Finset.mem_erase, G.mem_neighborFinset]
            exact ⟨w.2, (G'.mem_neighborFinset u w).mp hw⟩
          · intro w1 _ w2 _ heq; exact Subtype.ext heq
          · intro v hv
            rw [Finset.mem_erase, G.mem_neighborFinset] at hv
            exact ⟨⟨v, hv.1⟩, (G'.mem_neighborFinset u ⟨v, hv.1⟩).mpr hv.2, rfl⟩
        rw [hbij]
        by_cases hadj : u.1 ∈ N_fin
        · have hv0_mem : v₀ ∈ G.neighborFinset u.1 :=
            (G.mem_neighborFinset u.1 v₀).mpr ((G.mem_neighborFinset v₀ u.1).mp hadj).symm
          rw [if_pos hadj, Finset.card_erase_of_mem hv0_mem]
        · have hv0_nmem : v₀ ∉ G.neighborFinset u.1 := fun h =>
            hadj ((G.mem_neighborFinset v₀ u.1).mpr ((G.mem_neighborFinset u.1 v₀).mp h).symm)
          rw [if_neg hadj, Finset.erase_eq_of_notMem hv0_nmem, Nat.sub_zero]
      have hG'_coe : ((degSeq G' : List ℕ) : Multiset ℕ) = N.map (· - 1) + ((S : Multiset ℕ) - N) := by
        rw [degSeq_coe]
        -- Map Finset.univ on V' to S_fin on V
        have hmap_S : (Finset.univ : Finset V').val.map (fun v => G'.degree v) =
            S_fin.val.map (fun v => G.degree v - (if v ∈ N_fin then 1 else 0)) := by
          have heq_f : (Finset.univ : Finset V').val.map Subtype.val = S_fin.val := by
            apply Multiset.ext.mpr
            intro v
            by_cases hv : v = v₀
            · subst v
              have h1 : v₀ ∉ (Finset.univ : Finset V').val.map Subtype.val := by
                simp [V']
              have h2 : v₀ ∉ S_fin.val := Finset.notMem_erase v₀ Finset.univ
              rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
            · have hnodup1 : ((Finset.univ : Finset V').val.map Subtype.val).Nodup :=
                (Finset.univ : Finset V').nodup.map Subtype.val_injective
              have hnodup2 : S_fin.val.Nodup := S_fin.nodup
              have hmem1 : v ∈ (Finset.univ : Finset V').val.map Subtype.val := by
                rw [Multiset.mem_map]; exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
              have hmem2 : v ∈ S_fin.val := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
              rw [Multiset.nodup_iff_count_le_one] at hnodup1 hnodup2
              have hc1 := hnodup1 v
              have hc2 := hnodup2 v
              have hp1 := Multiset.count_pos.mpr hmem1
              have hp2 := Multiset.count_pos.mpr hmem2
              omega
          rw [← heq_f, Multiset.map_map]
          exact Multiset.map_congr rfl fun u _ => hdeg_G' u
        rw [hmap_S]
        have hS_part : S_fin.val = N_fin.val + (S_fin \ N_fin).val := by
          have hdisj : Disjoint N_fin (S_fin \ N_fin) := disjoint_sdiff_self_right
          have h1 : N_fin.disjUnion (S_fin \ N_fin) hdisj = S_fin := by
            rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset hN_sub]
          conv_lhs => rw [← h1]
          rw [Finset.disjUnion_val]
        have hS_sub_N : (S : Multiset ℕ) - N = (S_fin \ N_fin).val.map (fun v => G.degree v) := by
          rw [hS_coe, hS_part, Multiset.map_add, add_tsub_cancel_left]
        rw [hS_sub_N, hS_part, Multiset.map_add]
        congr 1
        · rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun v hv => by simp [Finset.mem_val.mp hv]
        · exact Multiset.map_congr rfl fun v hv => by
            have hnot : v ∉ N_fin := (Finset.mem_sdiff.mp (Finset.mem_val.mp hv)).2
            simp [hnot]
      -- Now prove Dom (degSeq G') (decTop d S) via dom_of_excess
      have hd_le_S : d ≤ S.length := by
        have h := (isGraphic_head_le (by rw [← hdegG_cons]; exact degSeq_isGraphic G)).1
        exact h
      have hdom_G' : Dom (degSeq G') (decTop d S) := by
        apply dom_of_excess (degSeq_sorted G')
        · rw [degSeq_length, hcard', decTop_length]
          have hS_len : S.length = n := by
            have := degSeq_length G
            rw [hdegG_cons, List.length_cons, hcard] at this
            omega
          exact hS_len.symm
        · -- Both have sum = S.sum - d
          have hsum_G' : (degSeq G').sum + d = S.sum := by
            have h1 := congrArg Multiset.sum hG'_coe
            rw [Multiset.sum_coe, Multiset.sum_add] at h1
            have h2 := congrArg Multiset.sum (add_tsub_cancel_of_le hN_le)
            rw [Multiset.sum_add, Multiset.sum_coe] at h2
            have hM_sum : ∀ (M : Multiset ℕ), (∀ x ∈ M, 1 ≤ x) → (M.map (· - 1)).sum + M.card = M.sum := by
              intro M
              induction M using Multiset.induction_on with
              | empty => intro _; simp
              | cons a s ih =>
                intro hposM
                have ha1 : 1 ≤ a := hposM a (Multiset.mem_cons_self _ _)
                have hs1 := ih fun x hx => hposM x (Multiset.mem_cons_of_mem hx)
                simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
                omega
            have hN_sum : (N.map (· - 1)).sum + d = N.sum := by
              rw [← hN_card]; exact hM_sum N hN_pos
            omega
          have hsum_dec : (decTop d S).sum + d = S.sum := by
            have hpos_S := (isGraphic_head_le (by rw [← hdegG_cons]; exact degSeq_isGraphic G)).2
            have h1 := congrArg Multiset.sum (decTop_coe d S)
            rw [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe] at h1
            have h2 := map_sub_one_sum (S.take d) hpos_S
            have hlen_t : (S.take d).length = d := by rw [List.length_take]; omega
            have h3 : (S.take d).sum + (S.drop d).sum = S.sum := by
              rw [← List.sum_append, List.take_append_drop]
            omega
          omega
        · intro t
          exact excess_decTop_le_of_sub (sortDesc_sorted _) hd_le_S hN_le hN_card hG'_coe t
      -- Apply Triesch's theorem!
      have hhh_gr : IsGraphic (decTop d S) := by
        have := isGraphic_hh_step (by rw [← hdegG_cons]; exact degSeq_isGraphic G)
        rwa [havelHakimiStep_eq_decTop] at this
      have hdom_elim := triesch_dom (degSeq_isGraphic G') hhh_gr hdom_G'
      have hres_le : residueAux (decTop d S) ≤ residueAux (degSeq G') :=
        dom_elimSeq_implies_residue_le (degSeq_sorted G') (decTop_sorted d S) hdom_elim
      have hres_G : residue G = residueAux (decTop d S) := by
        unfold residue
        change residueAux (degSeq G) = residueAux (decTop d S)
        rw [hdegG_cons]
        have : d = (d - 1) + 1 := by omega
        rw [this, residueAux_succ, havelHakimiStep_eq_decTop]
      have hres_G' : residue G' = residueAux (degSeq G') := rfl
      omega

private lemma residue_le_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    residue G ≤ G.indepNum :=
  residue_le_indepNum_aux (Fintype.card V) G rfl

end Helpers

/--
TxGraffiti [Conjecture 1](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$ with $\Delta(G) \ge 2$,
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)}.$$

**Proof.** Multiplying out, it suffices to show $a + R \le \Delta \alpha$.
We prove $R \le \alpha$ and $a \le (\Delta - 1)\alpha$ separately.

* $R \le \alpha$ (`residue_le_indepNum`, Favaron–Mahéo–Saclé): by induction on
  the number of vertices: delete a vertex $v$ of maximum degree, compare the
  degree sequence of $G - v$ with the Havel–Hakimi successor of the degree
  sequence of $G$ in the dominance order, and apply Triesch's theorem (residue is
  monotone under dominance of elimination sequences, proved here from scratch via
  the `GoodPlusTwo` invariant) to get $R(G) \le R(G - v) \le \alpha(G - v) \le \alpha(G)$.
* $\Delta = 2$ (`annihilationNumber_le_indepNum_of_maxDegree_two`): a connected
  graph with $\Delta = 2$ is a path or a cycle, and a direct counting argument
  gives $a \le \alpha = (\Delta - 1)\alpha$.
* $\Delta \ge 3$: Gupta's annihilation-number Caro–Wei bound
  $a \le \frac{\Delta + 1}{2} \sum_v \frac{1}{d(v) + 1}$
  (`annihilation_le_caro_wei`, [arXiv:2606.29553](https://arxiv.org/abs/2606.29553)
  Theorem 2.1) combined with the Caro–Wei bound $\sum_v \frac{1}{d(v) + 1} \le \alpha$
  (`caro_wei`) and $\frac{\Delta + 1}{2} \le \Delta - 1$.

The mathematical argument follows Gupta,
[arXiv:2606.29553](https://arxiv.org/abs/2606.29553), Theorem 3.1.
-/
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
  have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast (by omega : 0 < G.maxDegree)
  rw [div_le_iff₀ hΔpos]
  have hR : (residue G : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast residue_le_indepNum G
  have ha : (G.annihilationNumber : ℝ) ≤ ((G.maxDegree : ℝ) - 1) * (G.indepNum : ℝ) := by
    by_cases h2 : G.maxDegree = 2
    · have ha2 : (G.annihilationNumber : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast annihilationNumber_le_indepNum_of_maxDegree_two G hConn h2
      rw [h2]; push_cast; linarith
    · have h3 : 3 ≤ G.maxDegree := by omega
      have hcw : ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) ≤ (G.indepNum : ℝ) := caro_wei G
      have hag : (G.annihilationNumber : ℝ) ≤
          ((G.maxDegree : ℝ) + 1) / 2 * ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) :=
        annihilation_le_caro_wei G (by omega)
      have hcoef : ((G.maxDegree : ℝ) + 1) / 2 ≤ (G.maxDegree : ℝ) - 1 := by
        have h3' : (3 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast h3
        linarith
      have hαnn : (0 : ℝ) ≤ (G.indepNum : ℝ) := by positivity
      calc (G.annihilationNumber : ℝ)
          ≤ ((G.maxDegree : ℝ) + 1) / 2 * ∑ v : V, (1 : ℝ) / (G.degree v + 1 : ℝ) := hag
        _ ≤ ((G.maxDegree : ℝ) + 1) / 2 * (G.indepNum : ℝ) :=
            mul_le_mul_of_nonneg_left hcw (by positivity)
        _ ≤ ((G.maxDegree : ℝ) - 1) * (G.indepNum : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hαnn
  linarith

end TxGraffitiConjecture1
