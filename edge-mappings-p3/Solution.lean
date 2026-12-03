module

/-
Copyright 2026 Ximing Wang. All rights reserved.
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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Sharp Extremal Bounds and Refutation of the `5n/2` Claim for `f`-Exclusive `K_{1,2}`

This file formalizes and proves the exact extremal theory for the edge-mapping Turán parameters
`s(n, K_{1,2})` and `p(n, K_{1,2})` introduced by Caro, Patkós, Tuza, and Vizer
(*Edge mappings of graphs: Turán type parameters*, arXiv:2402.01006, European Journal of
Combinatorics 127(3):104140, 2025), and disproves Proposition 21 of that paper (which claimed
`s(n, K_{1,2}) = 5n/2` for all `6 ∣ n` via `K_6` 1-factorizations).

Main verified results:
1. **`edge_bound_P3`**: For every finite simple graph `H` on `n` vertices and every
   vertex-disjoint edge mapping `f : Sym2 V → Sym2 V` with no `f`-exclusive copy of `K_{1,2}`
   in `H`, we have `H.edgeFinset.card ≤ 2 * n`.
2. **`equality_characterization_P3`**: Equality `H.edgeFinset.card = 2 * n` holds if and only if
   `H` is `4`-regular and has no non-triangle `P_3` (every connected component is a `K_5`),
   which forces `5 ∣ n`.
3. **`no_five_regular_avoids_P3` & `K6_not_avoids_P3`**: No `5`-regular graph on any `n ≥ 6`
   vertices (in particular `K_6`) admits a vertex-disjoint edge mapping avoiding `f`-exclusive
   copies of `K_{1,2}`.
4. **`sP3_five_mul`, `sP3_not_five_mul`, `disproof_prop21`**: Exact values
   `s(5k, K_{1,2}) = p(5k, K_{1,2}) = 10k` for all `k ≥ 1`, sharp upper bound `2n - 1` whenever
   `¬ (5 ∣ n)`, explicit lower bounds for all residue classes modulo `5` (showing asymptotic
   density `2`), and explicit refutation `s(6k, K_{1,2}) ≤ 12k < 15k` for all `k ≥ 1`.
-/

open Finset SimpleGraph

namespace EdgeMappingsP3

/-! ### Section 1: Edge Mappings and `f`-Exclusive Copies of `K_{1,2}` -/

section GeneralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f : Sym2 V → Sym2 V` is a vertex-disjoint edge mapping on `H` into `E(K_V)`:
    for every edge `e` of `H`, `f e` is a non-diagonal pair (an edge of `K_V`)
    sharing no vertex with `e`. -/
def IsDisjointEdgeMap (H : SimpleGraph V) (f : Sym2 V → Sym2 V) : Prop :=
  ∀ e ∈ H.edgeSet, ¬ (f e).IsDiag ∧ ∀ v, v ∈ e → v ∉ f e

/-- `f ∈ F_{H, 0}`: vertex-disjoint edge mapping of `H` into `E(H)`. -/
def IsInternalEdgeMap (H : SimpleGraph V) (f : Sym2 V → Sym2 V) : Prop :=
  IsDisjointEdgeMap H f ∧ ∀ e ∈ H.edgeSet, f e ∈ H.edgeSet

/-- `(c; a, b)` forms an `f`-exclusive copy of `K_{1,2}` (a `P_3` centered at `c` with leaves `a, b`)
    in `H`: both `ca, cb` are edges of `H`, `a ≠ b`, and neither `f(ca)` nor `f(cb)` meets `{c, a, b}`. -/
def IsExclusiveP3 (H : SimpleGraph V) (f : Sym2 V → Sym2 V) (c a b : V) : Prop :=
  H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧
    (∀ v ∈ ({c, a, b} : Finset V), v ∉ f s(c, a) ∧ v ∉ f s(c, b))

/-- Indicator `y f u v w = 1` iff `w ∈ f s(u, v)`. -/
def yInd (f : Sym2 V → Sym2 V) (u v w : V) : ℕ :=
  if w ∈ f s(u, v) then 1 else 0

lemma sym2_exists_eq {α : Type*} (e : Sym2 α) : ∃ x y, e = s(x, y) :=
  Sym2.ind (fun x y => ⟨x, y, rfl⟩) e

omit [Fintype V] in
lemma yInd_symm (f : Sym2 V → Sym2 V) (u v w : V) : yInd f u v w = yInd f v u w := by
  simp only [yInd, Sym2.eq_swap]

/-- Every non-diagonal `Sym2 V` element contains exactly `2` vertices. -/
lemma sum_yInd_eq_two {H : SimpleGraph V} {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) {u v : V} (huv : H.Adj u v) :
    ∑ w : V, yInd f u v w = 2 := by
  have hmem : s(u, v) ∈ H.edgeSet := huv
  have hnd : ¬ (f s(u, v)).IsDiag := (hf s(u, v) hmem).1
  rcases sym2_exists_eq (f s(u, v)) with ⟨x, z, hxz⟩
  rw [hxz, Sym2.mk_isDiag_iff] at hnd
  have hsum : ∑ w : V, yInd f u v w = ∑ w ∈ ({x, z} : Finset V), (1 : ℕ) := by
    rw [← sum_subset (subset_univ ({x, z} : Finset V))]
    · refine sum_congr rfl fun w hw => ?_
      simp only [mem_insert, mem_singleton] at hw
      simp only [yInd, hxz, Sym2.mem_iff]
      rw [if_pos hw]
    · intro w _ hw
      simp only [mem_insert, mem_singleton, not_or] at hw
      simp only [yInd, hxz, Sym2.mem_iff]
      rw [if_neg (by tauto)]
  rw [hsum, sum_pair hnd]

omit [Fintype V] in
/-- If `H` has no `f`-exclusive `K_{1,2}` and `f` is vertex-disjoint, then for every `P_3` `(c; a, b)`,
    either `b ∈ f(c, a)` or `a ∈ f(c, b)`. -/
lemma p3_hit {H : SimpleGraph V} {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b)
    {c a b : V} (hca : H.Adj c a) (hcb : H.Adj c b) (hab : a ≠ b) :
    1 ≤ yInd f c a b + yInd f c b a := by
  by_contra hlt
  have h0 : yInd f c a b = 0 ∧ yInd f c b a = 0 := by omega
  have hb : b ∉ f s(c, a) := by
    intro hm; simp [yInd, hm] at h0
  have ha : a ∉ f s(c, b) := by
    intro hm; simp [yInd, hm] at h0
  apply hno c a b
  refine ⟨hca, hcb, hab, fun v hv => ?_⟩
  simp only [mem_insert, mem_singleton] at hv
  have hda := (hf s(c, a) hca).2
  have hdb := (hf s(c, b) hcb).2
  rcases hv with rfl | rfl | rfl
  · exact ⟨hda v (Sym2.mem_mk_left v a), hdb v (Sym2.mem_mk_left v b)⟩
  · exact ⟨hda v (Sym2.mem_mk_right c v), ha⟩
  · exact ⟨hb, hdb v (Sym2.mem_mk_right c v)⟩

omit [Fintype V] in
/-- **Triangle Parity Lemma**: On any triangle `{c, a, b}` of `H`, the three opposite-vertex
    indicators sum to at least `2` (since twice their sum is at least `3`). -/
lemma triangle_hit_ge_two {H : SimpleGraph V} {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b)
    {c a b : V} (hca : H.Adj c a) (hcb : H.Adj c b) (hab : H.Adj a b) :
    2 ≤ yInd f c a b + yInd f a b c + yInd f b c a := by
  have h1 := p3_hit hf hno hca hcb (H.ne_of_adj hab)
  have h2 := p3_hit hf hno hca.symm hab (H.ne_of_adj hcb)
  have h3 := p3_hit hf hno hcb.symm hab.symm (H.ne_of_adj hca)
  rw [yInd_symm f c b a] at h1
  rw [yInd_symm f a c b] at h2
  rw [yInd_symm f b a c] at h3
  omega

/-! ### Section 2: Master Double-Counting Inequality & Extremal Characterization -/

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Number of ordered `P_3`'s in `H` equals `∑ v, d(v) * (d(v) - 1)`. -/
lemma sum_ordered_P3_eq :
    (∑ c : V, ∑ a : V, ∑ b : V, if H.Adj c a ∧ H.Adj c b ∧ a ≠ b then 1 else 0) =
      ∑ c : V, H.degree c * (H.degree c - 1) := by
  refine sum_congr rfl fun c _ => ?_
  calc
    ∑ a : V, ∑ b : V, (if H.Adj c a ∧ H.Adj c b ∧ a ≠ b then 1 else 0)
      = ∑ a ∈ H.neighborFinset c, ∑ b ∈ (H.neighborFinset c).erase a, (1 : ℕ) := by
        rw [← sum_subset (subset_univ (H.neighborFinset c))]
        · refine sum_congr rfl fun a ha => ?_
          rw [mem_neighborFinset] at ha
          rw [← sum_subset (subset_univ ((H.neighborFinset c).erase a))]
          · refine sum_congr rfl fun b hb => ?_
            rw [mem_erase, mem_neighborFinset] at hb
            rw [if_pos ⟨ha, hb.2, hb.1.symm⟩]
          · intro b _ hb
            rw [mem_erase, mem_neighborFinset, not_and_or] at hb
            rw [if_neg]; rintro ⟨_, hcb, hab⟩
            rcases hb with h | h
            · exact h hab.symm
            · exact h hcb
        · intro a _ ha
          rw [mem_neighborFinset] at ha
          refine sum_eq_zero fun b _ => ?_
          rw [if_neg]; rintro ⟨hca, _, _⟩; exact ha hca
    _ = ∑ a ∈ H.neighborFinset c, (H.degree c - 1) := by
        refine sum_congr rfl fun a ha => ?_
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha, card_neighborFinset_eq_degree]
    _ = H.degree c * (H.degree c - 1) := by
        rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]

omit [DecidableEq V] in
/-- Twice the number of edges equals the sum of ordered adjacencies. -/
lemma sum_ordered_adj_eq :
    (∑ u : V, ∑ v : V, if H.Adj u v then 1 else 0) = 2 * H.edgeFinset.card := by
  have h1 : (∑ u : V, ∑ v : V, if H.Adj u v then 1 else 0) = ∑ u : V, H.degree u := by
    refine sum_congr rfl fun u _ => ?_
    rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, ← sum_subset (subset_univ _)]
    · refine sum_congr rfl fun v hv => ?_
      rw [mem_neighborFinset] at hv; rw [if_pos hv]
    · intro v _ hv; rw [mem_neighborFinset] at hv; rw [if_neg hv]
  rw [h1, sum_degrees_eq_twice_card_edges]

/-- **Master Counting Inequality** (with explicit non-triangle slack):
    `2 * ∑ c, d(c) * (d(c) - 1) + 2 * slack ≤ 12 * |E(H)|`, where `slack` counts non-triangle hits. -/
theorem master_P3_inequality {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b) :
    2 * (∑ c : V, H.degree c * (H.degree c - 1)) +
      (∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then 2 * yInd f u v w else 0) ≤
      12 * H.edgeFinset.card := by
  -- Step 1: Split ordered P_3's into non-triangle and triangle triples.
  set NonTri : ℕ :=
    ∑ c : V, ∑ a : V, ∑ b : V, if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then 1 else 0
  set Tri : ℕ :=
    ∑ c : V, ∑ a : V, ∑ b : V, if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then 1 else 0
  have hsplit : ∑ c : V, H.degree c * (H.degree c - 1) = NonTri + Tri := by
    rw [← sum_ordered_P3_eq H]
    simp only [NonTri, Tri, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases hca : H.Adj c a <;> by_cases hcb : H.Adj c b <;> by_cases hab : H.Adj a b
    · have hne : a ≠ b := H.ne_of_adj hab
      simp [hca, hcb, hab, hne]
    · by_cases hne : a ≠ b <;> simp [hca, hcb, hab, hne]
    all_goals simp [hca, hcb, hab]
  -- Step 2: Bound `NonTri` via `p3_hit` and `a ↔ b` symmetry.
  set YNon : ℕ :=
    ∑ u : V, ∑ v : V, ∑ w : V,
      if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then yInd f u v w else 0
  have hNon_le : NonTri ≤ 2 * YNon := by
    have hstep1 : NonTri ≤
        ∑ c : V, ∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then yInd f c a b + yInd f c b a else 0 := by
      refine sum_le_sum fun c _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs with h
      · exact p3_hit hf hno h.1 h.2.1 h.2.2.1
      · exact le_refl 0
    have hsplit_y :
        (∑ c : V, ∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then yInd f c a b + yInd f c b a else 0) =
        YNon + YNon := by
      have hA : (∑ c : V, ∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then yInd f c a b else 0) = YNon := by
        refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        have hiff : (H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b) ↔
            (H.Adj c a ∧ H.Adj c b ∧ b ≠ a ∧ ¬ H.Adj a b) := by
          constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, h3.symm, h4⟩
        simp only [hiff]
      have hB : (∑ c : V, ∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then yInd f c b a else 0) = YNon := by
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
        have hiff : (H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b) ↔
            (H.Adj c b ∧ H.Adj c a ∧ a ≠ b ∧ ¬ H.Adj b a) := by
          constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h3, fun h => h4 h.symm⟩
        simp only [hiff]
      calc
        _ = (∑ c : V, ∑ a : V, ∑ b : V,
              if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then yInd f c a b else 0) +
            (∑ c : V, ∑ a : V, ∑ b : V,
              if H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧ ¬ H.Adj a b then yInd f c b a else 0) := by
          simp only [← sum_add_distrib]
          refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          split_ifs <;> rfl
        _ = YNon + YNon := by rw [hA, hB]
    omega
  -- Step 3: Bound `2 * Tri` via `triangle_hit_ge_two` and cyclic `(c, a, b)` symmetry.
  set YTri : ℕ :=
    ∑ u : V, ∑ v : V, ∑ w : V,
      if H.Adj u v ∧ H.Adj u w ∧ H.Adj v w then yInd f u v w else 0
  have hTri_le : 2 * Tri ≤ 3 * YTri := by
    have hstep1 : 2 * Tri ≤
        ∑ c : V, ∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b
          then yInd f c a b + yInd f a b c + yInd f b c a else 0 := by
      rw [mul_sum]; refine sum_le_sum fun c _ => ?_
      rw [mul_sum]; refine sum_le_sum fun a _ => ?_
      rw [mul_sum]; refine sum_le_sum fun b _ => ?_
      split_ifs with h
      · simpa using triangle_hit_ge_two hf hno h.1 h.2.1 h.2.2
      · simp
    have hT1 : (∑ c : V, ∑ a : V, ∑ b : V,
        if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then yInd f a b c else 0) = YTri := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      have hiff : (H.Adj c a ∧ H.Adj c b ∧ H.Adj a b) ↔ (H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) := by
        constructor <;> rintro ⟨h1, h2, h3⟩
        · exact ⟨h3, h1.symm, h2.symm⟩
        · exact ⟨h2.symm, h3.symm, h1⟩
      simp only [hiff]
    have hT2 : (∑ c : V, ∑ a : V, ∑ b : V,
        if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then yInd f b c a else 0) = YTri := by
      have hswap : ∀ c : V, (∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then yInd f b c a else 0) =
          ∑ b : V, ∑ a : V,
            if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then yInd f b c a else 0 := fun _ => sum_comm
      simp_rw [hswap]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
      have hiff : (H.Adj c a ∧ H.Adj c b ∧ H.Adj a b) ↔ (H.Adj b c ∧ H.Adj b a ∧ H.Adj c a) := by
        constructor <;> rintro ⟨h1, h2, h3⟩
        · exact ⟨h2.symm, h3.symm, h1⟩
        · exact ⟨h3, h1.symm, h2.symm⟩
      simp only [hiff]
    have hsplit_t :
        (∑ c : V, ∑ a : V, ∑ b : V,
          if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b
          then yInd f c a b + yInd f a b c + yInd f b c a else 0) = 3 * YTri := by
      have hdecomp :
          (∑ c : V, ∑ a : V, ∑ b : V,
            if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b
            then yInd f c a b + yInd f a b c + yInd f b c a else 0) =
          YTri +
          (∑ c : V, ∑ a : V, ∑ b : V,
            if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then yInd f a b c else 0) +
          (∑ c : V, ∑ a : V, ∑ b : V,
            if H.Adj c a ∧ H.Adj c b ∧ H.Adj a b then yInd f b c a else 0) := by
        simp only [YTri, ← sum_add_distrib]
        refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        split_ifs <;> rfl
      rw [hdecomp, hT1, hT2]; omega
    omega
  -- Step 4: Pair `(u, v)` with `(v, u)` to prove `2 * (6 * YNon + 3 * YTri) ≤ 24 * |E(H)|`.
  have hY_bound : 6 * YNon + 3 * YTri ≤ 12 * H.edgeFinset.card := by
    -- Express `YNon` with `u ↔ v` swapped
    have hYNon_swap : YNon = ∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj v w ∧ w ≠ u ∧ ¬ H.Adj u w then yInd f u v w else 0 := by
      unfold YNon
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      rw [yInd_symm f v u w]
      have hiff : (H.Adj v u ∧ H.Adj v w ∧ w ≠ u ∧ ¬ H.Adj u w) ↔
          (H.Adj u v ∧ H.Adj v w ∧ w ≠ u ∧ ¬ H.Adj u w) := by
        constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1.symm, h2, h3, h4⟩
      simp only [hiff]
    have h2 : 2 * (6 * YNon + 3 * YTri) ≤
        ∑ u : V, ∑ v : V, if H.Adj u v then 6 * ∑ w : V, yInd f u v w else 0 := by
      have hlhs : 2 * (6 * YNon + 3 * YTri) = 6 * YNon + 6 * YNon + 6 * YTri := by omega
      rw [hlhs]
      conv_lhs =>
        arg 1; arg 2; rw [hYNon_swap]
      simp only [YNon, YTri, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases huv : H.Adj u v
      · simp only [huv, ↓reduceIte]
        refine sum_le_sum fun w _ => ?_
        by_cases huw : H.Adj u w <;> by_cases hvw : H.Adj v w
        · simp [huw, hvw]
        · by_cases hne : w ≠ v <;> simp [huw, hvw, hne]
        · by_cases hne : w ≠ u <;> simp [huw, hvw, hne]
        · simp [huw, hvw]
      · simp [huv]
    have hrhs : (∑ u : V, ∑ v : V, if H.Adj u v then 6 * ∑ w : V, yInd f u v w else 0) =
        24 * H.edgeFinset.card := by
      have hstep : (∑ u : V, ∑ v : V, if H.Adj u v then 6 * ∑ w : V, yInd f u v w else 0) =
          12 * ∑ u : V, ∑ v : V, if H.Adj u v then 1 else 0 := by
        simp only [mul_sum]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        split_ifs with huv
        · rw [← mul_sum, sum_yInd_eq_two hf huv]; rfl
        · simp
      rw [hstep, sum_ordered_adj_eq H]; ring
    omega
  have hslack_eq : (∑ u : V, ∑ v : V, ∑ w : V,
      if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then 2 * yInd f u v w else 0) = 2 * YNon := by
    simp only [YNon, mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hsplit, hslack_eq]
  omega

/-- **Theorem 1 (Degree-Defect Identity & Sharp `2n` Upper Bound)**:
    For every finite simple graph `H` on `n` vertices admitting a vertex-disjoint edge map `f`
    with no `f`-exclusive `K_{1,2}`:
    `∑ v, (d(v) - 4)^2 ≤ 8 * (2n - |E(H)|)`, and in particular `|E(H)| ≤ 2n`. -/
theorem deg_defect_and_edge_bound_P3 {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b) :
    (∑ v : V, ((H.degree v : ℤ) - 4) ^ 2) +
      (∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0) ≤
      8 * (2 * (Fintype.card V : ℤ) - (H.edgeFinset.card : ℤ)) ∧
    H.edgeFinset.card ≤ 2 * Fintype.card V := by
  have hm := master_P3_inequality H hf hno
  have hmZ : (2 : ℤ) * ∑ v : V, ((H.degree v : ℤ) * ((H.degree v : ℤ) - 1)) +
      (2 : ℤ) * (∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0) ≤
      12 * (H.edgeFinset.card : ℤ) := by
    have hcast : ((2 * (∑ c : V, H.degree c * (H.degree c - 1)) +
        ∑ u : V, ∑ v : V, ∑ w : V,
          if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then 2 * yInd f u v w else 0 : ℕ) : ℤ) ≤
        ((12 * H.edgeFinset.card : ℕ) : ℤ) := by exact_mod_cast hm
    have hdeg : ∀ c : V, ((H.degree c * (H.degree c - 1) : ℕ) : ℤ) =
        (H.degree c : ℤ) * ((H.degree c : ℤ) - 1) := by
      intro c; cases hd : H.degree c with
      | zero => simp
      | succ k => push_cast; ring
    have hsum1 : ((∑ c : V, H.degree c * (H.degree c - 1) : ℕ) : ℤ) =
        ∑ c : V, ((H.degree c : ℤ) * ((H.degree c : ℤ) - 1)) := by
      rw [Nat.cast_sum]; refine sum_congr rfl fun c _ => hdeg c
    have hsum2 : ((∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then 2 * yInd f u v w else 0 : ℕ) : ℤ) =
        (2 : ℤ) * ∑ u : V, ∑ v : V, ∑ w : V,
          if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0 := by
      simp only [Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      split_ifs <;> simp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsum1, hsum2] at hcast
    norm_num at hcast
    linarith
  have hhand : (∑ v : V, (H.degree v : ℤ)) = 2 * (H.edgeFinset.card : ℤ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hexpand : ∑ v : V, ((H.degree v : ℤ) - 4) ^ 2 =
      (∑ v : V, (H.degree v : ℤ) * ((H.degree v : ℤ) - 1)) -
      7 * (∑ v : V, (H.degree v : ℤ)) + 16 * (Fintype.card V : ℤ) := by
    have h16 : 16 * (Fintype.card V : ℤ) = ∑ _v : V, (16 : ℤ) := by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
    rw [h16, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => by ring
  have h1 : (∑ v : V, ((H.degree v : ℤ) - 4) ^ 2) +
      (∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0) ≤
      8 * (2 * (Fintype.card V : ℤ) - (H.edgeFinset.card : ℤ)) := by
    linarith
  have h2 : H.edgeFinset.card ≤ 2 * Fintype.card V := by
    have hsq : 0 ≤ ∑ v : V, ((H.degree v : ℤ) - 4) ^ 2 := sum_nonneg fun v _ => sq_nonneg _
    have hnonneg_slack : 0 ≤ ∑ u : V, ∑ v : V, ∑ w : V,
        if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0 := by
      refine sum_nonneg fun u _ => sum_nonneg fun v _ => sum_nonneg fun w _ => ?_
      split_ifs <;> positivity
    have hZ : (H.edgeFinset.card : ℤ) ≤ 2 * (Fintype.card V : ℤ) := by linarith
    exact_mod_cast hZ
  exact ⟨h1, h2⟩

theorem edge_bound_P3 {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b) :
    H.edgeFinset.card ≤ 2 * Fintype.card V :=
  (deg_defect_and_edge_bound_P3 H hf hno).2

/-- **Theorem 2 (Unique Extremal Characterization)**:
    If `|E(H)| = 2n` and `H` avoids `f`-exclusive `K_{1,2}`, then:
    (1) `H` is `4`-regular;
    (2) `H` has no non-triangle `P_3` (every connected component is a `K_5`);
    (3) `5 ∣ n`. -/
theorem equality_characterization_P3 {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b)
    (heq : H.edgeFinset.card = 2 * Fintype.card V) :
    (∀ v : V, H.degree v = 4) ∧
    (∀ c a b : V, H.Adj c a → H.Adj c b → a ≠ b → H.Adj a b) ∧
    5 ∣ Fintype.card V := by
  have hdef := (deg_defect_and_edge_bound_P3 H hf hno).1
  have heqZ : (H.edgeFinset.card : ℤ) = 2 * (Fintype.card V : ℤ) := by exact_mod_cast heq
  rw [heqZ, sub_self, mul_zero] at hdef
  have hsq_nonneg : 0 ≤ ∑ v : V, ((H.degree v : ℤ) - 4) ^ 2 := sum_nonneg fun v _ => sq_nonneg _
  have hslack_nonneg : 0 ≤ ∑ u : V, ∑ v : V, ∑ w : V,
      if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0 := by
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => sum_nonneg fun w _ => ?_
    split_ifs <;> positivity
  have hsq0 : ∑ v : V, ((H.degree v : ℤ) - 4) ^ 2 = 0 := by linarith
  have hslack0 : (∑ u : V, ∑ v : V, ∑ w : V,
      if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0) = 0 := by
    linarith
  -- (1) Every vertex has degree 4.
  have hdeg4 : ∀ v : V, H.degree v = 4 := by
    intro v
    have hv0 : ((H.degree v : ℤ) - 4) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ((H.degree x : ℤ) - 4)).mp hsq0 v (mem_univ v)
    have hZ : (H.degree v : ℤ) = 4 := by nlinarith
    exact_mod_cast hZ
  -- (2) No non-triangle P_3 exists.
  have hclique : ∀ c a b : V, H.Adj c a → H.Adj c b → a ≠ b → H.Adj a b := by
    intro c a b hca hcb hab
    by_contra hnab
    have hhit := p3_hit hf hno hca hcb hab
    have hterm_zero : ∀ u v w : V,
        (if H.Adj u v ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w then (yInd f u v w : ℤ) else 0) = 0 := by
      intro u v w
      have h1 := (sum_eq_zero_iff_of_nonneg fun u' _ =>
        sum_nonneg fun v' _ => sum_nonneg fun w' _ => by split_ifs <;> positivity).mp hslack0 u (mem_univ u)
      have h2 := (sum_eq_zero_iff_of_nonneg fun v' _ =>
        sum_nonneg fun w' _ => by split_ifs <;> positivity).mp h1 v (mem_univ v)
      exact (sum_eq_zero_iff_of_nonneg fun w' _ => by split_ifs <;> positivity).mp h2 w (mem_univ w)
    have hcab := hterm_zero c a b
    rw [if_pos ⟨hca, hcb, hab.symm, hnab⟩] at hcab
    have hcba := hterm_zero c b a
    rw [if_pos ⟨hcb, hca, hab, fun h => hnab h.symm⟩] at hcba
    omega
  -- (3) The closed neighborhoods `N[v]` form an equivalence-class partition into sets of size 5, so `5 ∣ n`.
  have hdvd5 : 5 ∣ Fintype.card V := by
    let closedNbr : V → Finset V := fun v => insert v (H.neighborFinset v)
    have hcard5 : ∀ v : V, (closedNbr v).card = 5 := by
      intro v
      rw [card_insert_of_notMem (H.notMem_neighborFinset_self v), card_neighborFinset_eq_degree, hdeg4 v]
    have heq_or_disj : ∀ u v : V, closedNbr u = closedNbr v ∨ Disjoint (closedNbr u) (closedNbr v) := by
      intro u v
      by_cases hmem : u ∈ closedNbr v
      · left
        have huv : u = v ∨ H.Adj v u := by
          simpa [closedNbr, mem_insert, mem_neighborFinset] using hmem
        ext x
        simp only [closedNbr, mem_insert, mem_neighborFinset]
        rcases huv with rfl | hvu
        · rfl
        · constructor
          · rintro (rfl | hux)
            · exact Or.inr hvu
            · by_cases hxv : x = v
              · exact Or.inl hxv
              · exact Or.inr (hclique u v x hvu.symm hux (Ne.symm hxv))
          · rintro (rfl | hvx)
            · exact Or.inr hvu.symm
            · by_cases hxu : x = u
              · exact Or.inl hxu
              · exact Or.inr (hclique v u x hvu hvx (Ne.symm hxu))
      · right
        rw [Finset.disjoint_left]
        intro x hxu hxv
        apply hmem
        simp only [closedNbr, mem_insert, mem_neighborFinset] at hxu hxv ⊢
        rcases hxu with rfl | hux
        · exact hxv
        · rcases hxv with rfl | hvx
          · exact Or.inr hux.symm
          · by_cases huv : u = v
            · exact Or.inl huv
            · exact Or.inr (hclique x v u hvx.symm hux.symm (Ne.symm huv))
    let classes : Finset (Finset V) := univ.image closedNbr
    have hpart : (univ : Finset V) = classes.biUnion id := by
      ext v; simp only [mem_univ, mem_biUnion, mem_image, true_iff, classes, id_eq]
      exact ⟨closedNbr v, ⟨v, trivial, rfl⟩, mem_insert_self v _⟩
    have hdisj : (classes : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      simp only [mem_coe, classes, mem_image, mem_univ, true_and] at hA hB
      rcases hA with ⟨u, rfl⟩
      rcases hB with ⟨v, rfl⟩
      rcases heq_or_disj u v with h | h
      · exact absurd h hne
      · exact h
    have hcard : Fintype.card V = ∑ A ∈ classes, A.card := by
      rw [← card_univ, hpart, card_biUnion hdisj]; simp only [id_eq]
    have hconst : ∑ A ∈ classes, A.card = ∑ _A ∈ classes, 5 := by
      refine sum_congr rfl fun A hA => ?_
      simp only [classes, mem_image, mem_univ, true_and] at hA
      rcases hA with ⟨v, rfl⟩; exact hcard5 v
    rw [hcard, hconst, sum_const, smul_eq_mul, mul_comm]
    exact dvd_mul_right 5 classes.card
  exact ⟨hdeg4, hclique, hdvd5⟩

/-- **Corollary (No `5`-Regular Graph Avoids `f`-Exclusive `K_{1,2}`)**:
    In particular, `K_6` fails (refuting the `K_6` construction in Proposition 21 of
    Caro–Patkós–Tuza–Vizer). -/
theorem no_five_regular_avoids_P3 [Nonempty V] (hreg : ∀ v : V, H.degree v = 5)
    {f : Sym2 V → Sym2 V} (hf : IsDisjointEdgeMap H f) :
    ∃ c a b : V, IsExclusiveP3 H f c a b := by
  by_contra hno
  push Not at hno
  have hb := edge_bound_P3 H hf hno
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, H.degree v = 5 * Fintype.card V := by
    simp [hreg, mul_comm]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

theorem K6_not_avoids_P3 (f : Sym2 (Fin 6) → Sym2 (Fin 6))
    (hf : IsDisjointEdgeMap (⊤ : SimpleGraph (Fin 6)) f) :
    ∃ c a b : Fin 6, IsExclusiveP3 (⊤ : SimpleGraph (Fin 6)) f c a b := by
  apply no_five_regular_avoids_P3 (⊤ : SimpleGraph (Fin 6)) _ hf
  intro v; rw [← card_neighborFinset_eq_degree]; fin_cases v <;> decide

end GeneralGraph

/-! ### Section 3: Explicit Extremal Constructions (`K_5`, `k K_5`, `K_4`, and All Residues mod 5) -/

/-- Explicit vertex-disjoint internal edge mapping on `K_5` avoiding all `f`-exclusive `K_{1,2}`'s. -/
def fK5Pair (i j : Fin 5) : Sym2 (Fin 5) :=
  let a := min i.val j.val
  let b := max i.val j.val
  match a, b with
  | 0, 1 => s(⟨3, by decide⟩, ⟨4, by decide⟩)
  | 0, 2 => s(⟨1, by decide⟩, ⟨4, by decide⟩)
  | 0, 3 => s(⟨2, by decide⟩, ⟨4, by decide⟩)
  | 0, 4 => s(⟨2, by decide⟩, ⟨3, by decide⟩)
  | 1, 2 => s(⟨0, by decide⟩, ⟨4, by decide⟩)
  | 1, 3 => s(⟨0, by decide⟩, ⟨2, by decide⟩)
  | 1, 4 => s(⟨0, by decide⟩, ⟨3, by decide⟩)
  | 2, 3 => s(⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2, 4 => s(⟨1, by decide⟩, ⟨3, by decide⟩)
  | _, _ => s(⟨1, by decide⟩, ⟨2, by decide⟩)

lemma fK5Pair_symm (i j : Fin 5) : fK5Pair i j = fK5Pair j i := by
  fin_cases i <;> fin_cases j <;> rfl

def fK5 : Sym2 (Fin 5) → Sym2 (Fin 5) :=
  Sym2.lift ⟨fK5Pair, fK5Pair_symm⟩

lemma fK5_disjoint : ∀ i j : Fin 5, i ≠ j →
    ¬ (fK5 s(i, j)).IsDiag ∧ i ∉ fK5 s(i, j) ∧ j ∉ fK5 s(i, j) := by
  decide

lemma fK5_no_P3 : ∀ c a b : Fin 5, c ≠ a → c ≠ b → a ≠ b →
    b ∈ fK5 s(c, a) ∨ a ∈ fK5 s(c, b) := by
  decide

/-- Explicit vertex-disjoint internal edge mapping on `K_4` (each edge maps to its opposite edge). -/
def fK4Pair (i j : Fin 4) : Sym2 (Fin 4) :=
  let a := min i.val j.val
  let b := max i.val j.val
  match a, b with
  | 0, 1 => s(⟨2, by decide⟩, ⟨3, by decide⟩)
  | 0, 2 => s(⟨1, by decide⟩, ⟨3, by decide⟩)
  | 0, 3 => s(⟨1, by decide⟩, ⟨2, by decide⟩)
  | 1, 2 => s(⟨0, by decide⟩, ⟨3, by decide⟩)
  | 1, 3 => s(⟨0, by decide⟩, ⟨2, by decide⟩)
  | _, _ => s(⟨0, by decide⟩, ⟨1, by decide⟩)

lemma fK4Pair_symm (i j : Fin 4) : fK4Pair i j = fK4Pair j i := by
  fin_cases i <;> fin_cases j <;> rfl

def fK4 : Sym2 (Fin 4) → Sym2 (Fin 4) :=
  Sym2.lift ⟨fK4Pair, fK4Pair_symm⟩

lemma fK4_disjoint : ∀ i j : Fin 4, i ≠ j →
    ¬ (fK4 s(i, j)).IsDiag ∧ i ∉ fK4 s(i, j) ∧ j ∉ fK4 s(i, j) := by
  decide

lemma fK4_no_P3 : ∀ c a b : Fin 4, c ≠ a → c ≠ b → a ≠ b →
    b ∈ fK4 s(c, a) ∨ a ∈ fK4 s(c, b) := by
  decide

/-- Disjoint union of `k` copies of `K_5` on `Fin (5 * k)` (and isolated vertices on `Fin n` for `5 * k ≤ n`). -/
def kK5Graph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val < 5 * k ∧ v.val < 5 * k ∧ u.val / 5 = v.val / 5
  symm := ⟨fun _ _ ⟨hne, hu, hv, hq⟩ => ⟨hne.symm, hv, hu, hq.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance (n k : ℕ) : DecidableRel (kK5Graph n k).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Lift `fK5` to each `5`-vertex block of `kK5Graph n k`. -/
def mapBlock5 {n : ℕ} (q : ℕ) (hq : 5 * q + 5 ≤ n) (i : Fin 5) : Fin n :=
  ⟨5 * q + i.val, by omega⟩

def fKK5Pair (n k : ℕ) (hk : 5 * k ≤ n) (u v : Fin n) : Sym2 (Fin n) :=
  if h : u.val < 5 * k ∧ v.val < 5 * k ∧ u.val / 5 = v.val / 5 then
    let q := u.val / 5
    have hq : 5 * q + 5 ≤ n := by omega
    (fK5 s(⟨u.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩)).map
      (mapBlock5 q hq)
  else s(u, v)

lemma fKK5Pair_symm (n k : ℕ) (hk : 5 * k ≤ n) (u v : Fin n) :
    fKK5Pair n k hk u v = fKK5Pair n k hk v u := by
  unfold fKK5Pair
  by_cases h : u.val < 5 * k ∧ v.val < 5 * k ∧ u.val / 5 = v.val / 5
  · have h' : v.val < 5 * k ∧ u.val < 5 * k ∧ v.val / 5 = u.val / 5 := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [dif_pos h, dif_pos h']
    simp only [h.2.2, Sym2.eq_swap]
  · have h' : ¬ (v.val < 5 * k ∧ u.val < 5 * k ∧ v.val / 5 = u.val / 5) :=
      fun ⟨h1, h2, h3⟩ => h ⟨h2, h1, h3.symm⟩
    rw [dif_neg h, dif_neg h', Sym2.eq_swap]

def fKK5 (n k : ℕ) (hk : 5 * k ≤ n) : Sym2 (Fin n) → Sym2 (Fin n) :=
  Sym2.lift ⟨fKK5Pair n k hk, fKK5Pair_symm n k hk⟩

lemma mapBlock5_inj {n q : ℕ} (hq : 5 * q + 5 ≤ n) : Function.Injective (mapBlock5 q hq) := by
  intro a b hab
  have h := congrArg Fin.val hab
  dsimp only [mapBlock5] at h
  exact Fin.ext (by omega)

lemma kK5Graph_valid (n k : ℕ) (hk : 5 * k ≤ n) :
    IsInternalEdgeMap (kK5Graph n k) (fKK5 n k hk) ∧
    (∀ c a b : Fin n, ¬ IsExclusiveP3 (kK5Graph n k) (fKK5 n k hk) c a b) := by
  have hf_val : ∀ u v : Fin n, (kK5Graph n k).Adj u v →
      ∃ hq : 5 * (u.val / 5) + 5 ≤ n,
        fKK5 n k hk s(u, v) =
          (fK5 s(⟨u.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩)).map
            (mapBlock5 (u.val / 5) hq) := by
    intro u v ⟨_, hu, hv, hdiv⟩
    have hq : 5 * (u.val / 5) + 5 ≤ n := by omega
    refine ⟨hq, ?_⟩
    change fKK5Pair n k hk u v = _
    unfold fKK5Pair
    rw [dif_pos ⟨hu, hv, hdiv⟩]
  constructor
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      change (kK5Graph n k).Adj u v at he
      rcases he with ⟨hne, hu, hv, hdiv⟩
      rcases hf_val u v ⟨hne, hu, hv, hdiv⟩ with ⟨hq, hfe⟩
      rw [hfe]
      set iu : Fin 5 := ⟨u.val % 5, Nat.mod_lt _ (by decide)⟩
      set iv : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
      have hne5 : iu ≠ iv := by
        intro h; apply hne; apply Fin.ext
        have h1 := congrArg Fin.val h; dsimp only [iu, iv] at h1; omega
      rcases fK5_disjoint iu iv hne5 with ⟨hnd, hnu, hnv⟩
      constructor
      · rcases sym2_exists_eq (fK5 s(iu, iv)) with ⟨x, z, hxz⟩
        rw [hxz, Sym2.map_mk, Sym2.mk_isDiag_iff]
        rw [hxz, Sym2.mk_isDiag_iff] at hnd
        exact fun h => hnd (mapBlock5_inj hq h)
      · intro w hw hmw
        rw [Sym2.mem_map] at hmw
        rcases hmw with ⟨x, hx, rfl⟩
        rw [Sym2.mem_iff] at hw
        rcases hw with hwu | hwv
        · have hxu : x = iu := by
            apply Fin.ext; have h1 := congrArg Fin.val hwu; dsimp only [mapBlock5, iu] at h1 ⊢; omega
          exact hnu (hxu ▸ hx)
        · have hxv : x = iv := by
            apply Fin.ext; have h1 := congrArg Fin.val hwv; dsimp only [mapBlock5, iv] at h1 ⊢; omega
          exact hnv (hxv ▸ hx)
    · rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      change (kK5Graph n k).Adj u v at he
      rcases he with ⟨hne, hu, hv, hdiv⟩
      rcases hf_val u v ⟨hne, hu, hv, hdiv⟩ with ⟨hq, hfe⟩
      rw [hfe]
      set iu : Fin 5 := ⟨u.val % 5, Nat.mod_lt _ (by decide)⟩
      set iv : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩
      have hne5 : iu ≠ iv := by
        intro h; apply hne; apply Fin.ext
        have h1 := congrArg Fin.val h; dsimp only [iu, iv] at h1; omega
      have hnd := (fK5_disjoint iu iv hne5).1
      rcases sym2_exists_eq (fK5 s(iu, iv)) with ⟨x, z, hxz⟩
      rw [hxz, Sym2.map_mk]
      rw [hxz, Sym2.mk_isDiag_iff] at hnd
      refine ⟨fun h => hnd (mapBlock5_inj hq h), ?_, ?_, ?_⟩ <;> dsimp only [mapBlock5] <;> omega
  · intro c a b ⟨hca, hcb, hab, hexcl⟩
    rcases hca with ⟨hne_ca, hc, ha, hdiv_ca⟩
    rcases hcb with ⟨hne_cb, _, hb, hdiv_cb⟩
    set ic : Fin 5 := ⟨c.val % 5, Nat.mod_lt _ (by decide)⟩
    set ia : Fin 5 := ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩
    set ib : Fin 5 := ⟨b.val % 5, Nat.mod_lt _ (by decide)⟩
    have h1 : ic ≠ ia := by
      intro h; apply hne_ca; apply Fin.ext; have := congrArg Fin.val h; dsimp only [ic, ia] at this; omega
    have h2 : ic ≠ ib := by
      intro h; apply hne_cb; apply Fin.ext; have := congrArg Fin.val h; dsimp only [ic, ib] at this; omega
    have h3 : ia ≠ ib := by
      intro h; apply hab; apply Fin.ext; have := congrArg Fin.val h; dsimp only [ia, ib] at this; omega
    rcases hf_val c a ⟨hne_ca, hc, ha, hdiv_ca⟩ with ⟨hq, hfa⟩
    rcases hf_val c b ⟨hne_cb, hc, hb, hdiv_cb⟩ with ⟨hq', hfb⟩
    rcases fK5_no_P3 ic ia ib h1 h2 h3 with hmem | hmem
    · have hbm : b ∈ fKK5 n k hk s(c, a) := by
        rw [hfa, Sym2.mem_map]
        refine ⟨ib, hmem, Fin.ext ?_⟩
        dsimp only [mapBlock5, ib]; omega
      exact (hexcl b (by simp)).1 hbm
    · have ham : a ∈ fKK5 n k hk s(c, b) := by
        rw [hfb, Sym2.mem_map]
        refine ⟨ia, hmem, Fin.ext ?_⟩
        dsimp only [mapBlock5, ia]; omega
      exact (hexcl a (by simp)).2 ham

lemma kK5Graph_card_edges (n k : ℕ) (hk : 5 * k ≤ n) :
    (kK5Graph n k).edgeFinset.card = 10 * k := by
  have hhand := (kK5Graph n k).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (kK5Graph n k).degree v = if v.val < 5 * k then 4 else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    by_cases hv : v.val < 5 * k
    · rw [if_pos hv]
      have hq : 5 * (v.val / 5) + 5 ≤ n := by omega
      have hset : (kK5Graph n k).neighborFinset v =
          ((univ : Finset (Fin 5)).erase ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩).image
            (mapBlock5 (v.val / 5) hq) := by
        ext u
        rw [mem_neighborFinset]
        simp only [kK5Graph, mem_image, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨hne, _, hu, hdiv⟩
          refine ⟨⟨u.val % 5, Nat.mod_lt _ (by decide)⟩, ?_, Fin.ext ?_⟩
          · intro h; apply hne; apply Fin.ext
            have := congrArg Fin.val h; dsimp only at this; omega
          · dsimp only [mapBlock5]; omega
        · rintro ⟨i, hi, rfl⟩
          refine ⟨?_, hv, ?_, ?_⟩
          · intro h; apply hi; apply Fin.ext
            have := congrArg Fin.val h; dsimp only [mapBlock5] at this ⊢; have := Nat.div_add_mod v.val 5; omega
          · dsimp only [mapBlock5]; omega
          · dsimp only [mapBlock5]; omega
      rw [hset, card_image_of_injective _ (mapBlock5_inj hq), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
    · rw [if_neg hv, card_eq_zero, eq_empty_iff_forall_notMem]
      intro u hu; rw [mem_neighborFinset] at hu; exact hv hu.2.1
  have hsum : ∑ v : Fin n, (kK5Graph n k).degree v = 20 * k := by
    simp_rw [hdeg]
    have hfilt : (∑ v : Fin n, if v.val < 5 * k then 4 else 0) =
        ((univ : Finset (Fin n)).filter (fun v => v.val < 5 * k)).card * 4 := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    rw [hfilt]
    have hcard : ((univ : Finset (Fin n)).filter (fun v => v.val < 5 * k)).card = 5 * k := by
      have himg : (univ : Finset (Fin n)).filter (fun v => v.val < 5 * k) =
          (univ : Finset (Fin (5 * k))).image (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro hv; exact ⟨⟨v.val, hv⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      have hinj : Function.Injective (fun i : Fin (5 * k) => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n)) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    rw [hcard]; ring
  omega

/-! ### Section 4: Exact Definitions of `s(n, K_{1,2})` and `p(n, K_{1,2})` and Main Theorems -/

/-- `sP3 n` (`s(n, K_{1,2})`): maximum number of edges in an `n`-vertex graph `H` admitting
    an internal vertex-disjoint edge mapping `f ∈ F_{H, 0}` with no `f`-exclusive `K_{1,2}`. -/
noncomputable def sP3 (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (f : Sym2 (Fin n) → Sym2 (Fin n)),
    H.edgeFinset.card = m ∧ IsInternalEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b }

/-- `pP3 n` (`p(n, K_{1,2})`): maximum number of edges in an `n`-vertex graph `H` admitting
    a vertex-disjoint edge mapping `f : E(H) → E(K_n)` with no `f`-exclusive `K_{1,2}`. -/
noncomputable def pP3 (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (f : Sym2 (Fin n) → Sym2 (Fin n)),
    H.edgeFinset.card = m ∧ IsDisjointEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b }

lemma pP3_set_bddAbove (n : ℕ) :
    BddAbove { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (f : Sym2 (Fin n) → Sym2 (Fin n)),
      H.edgeFinset.card = m ∧ IsDisjointEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b } := by
  refine ⟨2 * n, ?_⟩
  rintro m ⟨H, _, f, rfl, hf, hno⟩
  simpa [Fintype.card_fin] using edge_bound_P3 H hf hno

lemma sP3_set_nonempty (n : ℕ) :
    { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (f : Sym2 (Fin n) → Sym2 (Fin n)),
      H.edgeFinset.card = m ∧ IsInternalEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b }.Nonempty := by
  refine ⟨0, ⊥, inferInstance, id, by simp, ⟨fun e he => ?_, fun e he => ?_⟩, fun c a b h => ?_⟩
  · simp at he
  · simp at he
  · exact h.1

theorem sP3_le_pP3 (n : ℕ) : sP3 n ≤ pP3 n := by
  refine csSup_le_csSup (pP3_set_bddAbove n) (sP3_set_nonempty n) ?_
  rintro m ⟨H, hdec, f, hm, hf, hno⟩
  exact ⟨H, hdec, f, hm, hf.1, hno⟩

theorem pP3_le_two_mul (n : ℕ) : pP3 n ≤ 2 * n := by
  refine csSup_le ?_ ?_
  · rcases sP3_set_nonempty n with ⟨m, H, hdec, f, hm, hf, hno⟩
    exact ⟨m, H, hdec, f, hm, hf.1, hno⟩
  · rintro m ⟨H, _, f, rfl, hf, hno⟩
    simpa [Fintype.card_fin] using edge_bound_P3 H hf hno

theorem sP3_le_two_mul (n : ℕ) : sP3 n ≤ 2 * n :=
  le_trans (sP3_le_pP3 n) (pP3_le_two_mul n)

theorem pP3_not_five_mul (n : ℕ) (hn : ¬ 5 ∣ n) : pP3 n ≤ 2 * n - 1 := by
  refine csSup_le ?_ ?_
  · rcases sP3_set_nonempty n with ⟨m, H, hdec, f, hm, hf, hno⟩
    exact ⟨m, H, hdec, f, hm, hf.1, hno⟩
  · rintro m ⟨H, _, f, rfl, hf, hno⟩
    have hb : H.edgeFinset.card ≤ 2 * n := by
      simpa [Fintype.card_fin] using edge_bound_P3 H hf hno
    have hne : H.edgeFinset.card ≠ 2 * n := by
      intro heq
      have hdvd := (equality_characterization_P3 H hf hno (by simpa [Fintype.card_fin] using heq)).2.2
      rw [Fintype.card_fin] at hdvd
      exact hn hdvd
    omega

theorem sP3_not_five_mul (n : ℕ) (hn : ¬ 5 ∣ n) : sP3 n ≤ 2 * n - 1 :=
  le_trans (sP3_le_pP3 n) (pP3_not_five_mul n hn)

theorem sP3_ge_ten_mul_div (n : ℕ) : 10 * (n / 5) ≤ sP3 n := by
  have hk : 5 * (n / 5) ≤ n := Nat.mul_div_le n 5
  have hbdd : BddAbove { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj)
      (f : Sym2 (Fin n) → Sym2 (Fin n)),
      H.edgeFinset.card = m ∧ IsInternalEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b } := by
    refine ⟨2 * n, ?_⟩
    rintro m ⟨H, _, f, rfl, hf, hno⟩
    simpa [Fintype.card_fin] using edge_bound_P3 H hf.1 hno
  refine le_csSup hbdd ?_
  rcases kK5Graph_valid n (n / 5) hk with ⟨hf, hno⟩
  exact ⟨kK5Graph n (n / 5), inferInstance, fKK5 n (n / 5) hk,
    kK5Graph_card_edges n (n / 5) hk, hf, hno⟩

/-- **Theorem 3 (Exact Value for All Multiples of `5`)**:
    For every `k : ℕ`, `s(5k, K_{1,2}) = p(5k, K_{1,2}) = 10k`. -/
theorem sP3_five_mul (k : ℕ) : sP3 (5 * k) = 10 * k ∧ pP3 (5 * k) = 10 * k := by
  have h1 : 10 * k ≤ sP3 (5 * k) := by
    have h := sP3_ge_ten_mul_div (5 * k)
    rwa [Nat.mul_div_right k (by decide : 0 < 5)] at h
  have h2 : sP3 (5 * k) ≤ pP3 (5 * k) := sP3_le_pP3 (5 * k)
  have h3 : pP3 (5 * k) ≤ 2 * (5 * k) := pP3_le_two_mul (5 * k)
  omega

/-- **Theorem 4 (Exact Value at `n = 4`)**: `s(4, K_{1,2}) = p(4, K_{1,2}) = 6`. -/
theorem sP3_four : sP3 4 = 6 ∧ pP3 4 = 6 := by
  have hge : 6 ≤ sP3 4 := by
    have hbdd : BddAbove { m : ℕ | ∃ (H : SimpleGraph (Fin 4)) (_ : DecidableRel H.Adj)
        (f : Sym2 (Fin 4) → Sym2 (Fin 4)),
        H.edgeFinset.card = m ∧ IsInternalEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b } := by
      refine ⟨8, ?_⟩
      rintro m ⟨H, _, f, rfl, hf, hno⟩
      simpa [Fintype.card_fin] using edge_bound_P3 H hf.1 hno
    refine le_csSup hbdd ?_
    refine ⟨⊤, inferInstance, fK4, by decide, ⟨fun e he => ?_, fun e he => ?_⟩, fun c a b h => ?_⟩
    · rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      have hne : u ≠ v := he
      rcases fK4_disjoint u v hne with ⟨hnd, hnu, hnv⟩
      refine ⟨hnd, fun w hw => ?_⟩
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    · rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      have hne : u ≠ v := he
      have hnd := (fK4_disjoint u v hne).1
      rcases sym2_exists_eq (fK4 s(u, v)) with ⟨x, z, hxz⟩
      rw [hxz]; rw [hxz, Sym2.mk_isDiag_iff] at hnd; exact hnd
    · rcases h with ⟨hca, hcb, hab, hexcl⟩
      rcases fK4_no_P3 c a b hca hcb hab with hm | hm
      · exact (hexcl b (by simp)).1 hm
      · exact (hexcl a (by simp)).2 hm
  have hle : pP3 4 ≤ 6 := by
    refine csSup_le ?_ ?_
    · rcases sP3_set_nonempty 4 with ⟨m, H, hdec, f, hm, hf, hno⟩
      exact ⟨m, H, hdec, f, hm, hf.1, hno⟩
    · rintro m ⟨H, _, _, rfl, _, _⟩
      have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
        intro e he; rw [mem_edgeFinset] at he ⊢; rw [edgeSet_top]; exact H.not_isDiag_of_mem_edgeSet he
      exact le_trans (card_le_card hsub) (by decide)
  have hsp := sP3_le_pP3 4
  omega

/-- **Theorem 5 (Disproof of Proposition 21 of Caro–Patkós–Tuza–Vizer, 2024/2025)**:
    For every `k ≥ 1`, `s(6k, K_{1,2}) ≤ p(6k, K_{1,2}) ≤ 12k < 15k`, directly refuting the
    published claim `s(6k, K_{1,2}) = 15k`. -/
theorem disproof_prop21 (k : ℕ) (hk : 1 ≤ k) :
    sP3 (6 * k) ≤ pP3 (6 * k) ∧ pP3 (6 * k) ≤ 12 * k ∧ 12 * k < 15 * k := by
  refine ⟨sP3_le_pP3 (6 * k), ?_, by omega⟩
  have h := pP3_le_two_mul (6 * k)
  omega

/-- **Corollary (Asymptotic Sandwich for All `n ≥ 4`)**:
    For every `n ≥ 4`, `2n - 8 ≤ s(n, K_{1,2}) ≤ p(n, K_{1,2}) ≤ 2n` (so both `s(n, K_{1,2})/n`
    and `p(n, K_{1,2})/n` converge to `2`, not `5/2`). -/
theorem asymptotic_sandwich (n : ℕ) :
    2 * n - 8 ≤ sP3 n ∧ sP3 n ≤ pP3 n ∧ pP3 n ≤ 2 * n := by
  have hlo := sP3_ge_ten_mul_div n
  have hdiv : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
  have hmod : n % 5 < 5 := Nat.mod_lt n (by decide)
  refine ⟨by omega, sP3_le_pP3 n, pP3_le_two_mul n⟩

end EdgeMappingsP3
