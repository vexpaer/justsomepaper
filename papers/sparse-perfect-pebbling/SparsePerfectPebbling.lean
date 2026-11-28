import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Unconditional Linear-Edge Perfectly Pebblable Graphs

This file formalizes an unconditional resolution of the sparse perfect-pebblability
problem introduced by Tamás Csernák and Lajos Soukup
(*The Almost Stacked Hypothesis: A Conjectural Analogue of Sjöstrand's Cover Pebbling Theorem*,
arXiv:2610.09650, October 2026).

In that paper, Csernák and Soukup constructed linear-edge graphs `W_k` (`|V| = 5(k+1)`,
`|E| = 60k + 10`) and proved that they are perfectly pebblable (`clear(G) = stack(G) = |V(G)| + 1`)
*conditionally* on the Almost Stacked Hypothesis (ASH).

We prove an unconditional general hub-path-cover criterion (`universal_hub_perfectly_pebblable`)
that eliminates ASH completely, and apply it to:
1. A new ultra-sparse family `coneCycleSq k` (`K_1 ∨ C_k^2`, `k ≥ 5`), with `|V| = k + 1` and
   `|E| = 3k = 3(|V| - 1)` (four times sparser than `W_k`).
2. Csernák and Soukup's block-wheel family `blockWheel k` (`W_k`, `k ≥ 3`), establishing their
   Theorem 6.13 unconditionally without ASH.

All proofs are 100% self-contained, with 0 `sorry`, 0 `native_decide`, and depend only on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace SparsePerfectPebbling

open Finset

/-! ### Graph pebbling definitions -/

/-- A pebble configuration on a vertex set `V`. -/
abbrev Config (V : Type*) := V → ℕ

/-- The total number of pebbles in a configuration `c`. -/
def mass {V : Type*} [Fintype V] (c : Config V) : ℕ :=
  ∑ v : V, c v

/-- A single pebbling step `u ⇒ v`: removes 2 pebbles from `u` and adds 1 to an adjacent `v`. -/
inductive PebStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Config V → Config V → Prop
  | move (c : Config V) (u v : V) (huv : G.Adj u v) (h2 : 2 ≤ c u) :
      PebStep G c (Function.update (Function.update c u (c u - 2)) v (c v + 1))

/-- Reachability by a finite (possibly empty) sequence of pebbling steps. -/
def Reachable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Config V → Config V → Prop :=
  Relation.ReflTransGen (PebStep G)

/-- A configuration is cleared if exactly one pebble remains. -/
def IsCleared {V : Type*} [Fintype V] (c : Config V) : Prop :=
  mass c = 1

/-- A configuration is stacked if all remaining pebbles lie on a single vertex. -/
def IsStacked {V : Type*} (c : Config V) : Prop :=
  ∃ v : V, ∀ u : V, u ≠ v → c u = 0

/-- A configuration is clearable if some cleared configuration is reachable from it. -/
def Clearable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : Config V) : Prop :=
  ∃ c', Reachable G c c' ∧ IsCleared c'

/-- A configuration is stackable if some stacked configuration is reachable from it. -/
def Stackable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (c : Config V) : Prop :=
  ∃ c', Reachable G c c' ∧ IsStacked c'

/-- A finite graph `G` is *perfectly pebblable* if `clear(G) = stack(G) = |V(G)| + 1`,
meaning every configuration of mass at least `|V(G)| + 1` is clearable (hence stackable),
while there exists a configuration of mass `|V(G)|` that is neither clearable nor stackable. -/
def IsPerfectlyPebblable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  (∀ c : Config V, Fintype.card V + 1 ≤ mass c → Clearable G c) ∧
  (∃ c : Config V, mass c = Fintype.card V ∧ ¬Stackable G c ∧ ¬Clearable G c)

/-! ### Basic lemmas on pebbling steps and reachability -/

lemma reachable_refl {V : Type*} [DecidableEq V] {G : SimpleGraph V} (c : Config V) :
    Reachable G c c :=
  Relation.ReflTransGen.refl

lemma reachable_trans {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c₁ c₂ c₃ : Config V}
    (h1 : Reachable G c₁ c₂) (h2 : Reachable G c₂ c₃) : Reachable G c₁ c₃ :=
  Relation.ReflTransGen.trans h1 h2

lemma reachable_step {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c₁ c₂ : Config V}
    (h : PebStep G c₁ c₂) : Reachable G c₁ c₂ :=
  Relation.ReflTransGen.single h

lemma clearable_of_reachable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c₁ c₂ : Config V} (hr : Reachable G c₁ c₂) (hc : Clearable G c₂) : Clearable G c₁ := by
  rcases hc with ⟨c₃, hr2, hcl⟩
  exact ⟨c₃, reachable_trans hr hr2, hcl⟩

lemma isCleared_imp_isStacked {V : Type*} [Fintype V] [DecidableEq V] {c : Config V} (h : IsCleared c) :
    IsStacked c := by
  unfold IsCleared mass at h
  have hex : ∃ v : V, c v ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ v : V, c v = 0 := Finset.sum_eq_zero (fun v _ => hall v)
    omega
  rcases hex with ⟨v, hv⟩
  refine ⟨v, fun u huv => ?_⟩
  by_contra hu
  have hle : c u + c v ≤ ∑ w : V, c w := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := c) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair huv] at hsum
    exact hsum
  omega

theorem clearable_imp_stackable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Config V} (h : Clearable G c) : Stackable G c := by
  rcases h with ⟨c', hr, hcl⟩
  exact ⟨c', hr, isCleared_imp_isStacked hcl⟩

/-- Lower bound: the all-ones configuration on `|V| ≥ 2` vertices has mass `|V|` and is
neither stackable nor clearable. -/
theorem allOnes_not_stackable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    mass (fun _ : V => 1) = Fintype.card V ∧
    ¬Stackable G (fun _ : V => 1) ∧ ¬Clearable G (fun _ : V => 1) := by
  have hmass : mass (fun _ : V => 1) = Fintype.card V := by
    simp [mass]
  have hnostep : ∀ c', PebStep G (fun _ : V => 1) c' → False := by
    intro c' hstep
    cases hstep with
    | move u _ _ h2 => omega
  have hnotstack : ¬Stackable G (fun _ : V => 1) := by
    rintro ⟨c', hr, ⟨v, hv⟩⟩
    have hceq : c' = (fun _ : V => 1) := by
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ _ => exact absurd hstep (hnostep _)
    rw [hceq] at hv
    have hex : ∃ u : V, u ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {v} := fun u _ => Finset.mem_singleton.mpr (hall u)
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ, Finset.card_singleton] at hle
      omega
    rcases hex with ⟨u, hu⟩
    have := hv u hu; dsimp at this; omega
  exact ⟨hmass, hnotstack, fun hcl => hnotstack (clearable_imp_stackable hcl)⟩

/-- Helper to perform `t` consecutive pebbling steps from `u` to `v`. -/
lemma reachable_multi_move {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u v : V) (huv : G.Adj u v) :
    ∀ (t : ℕ) (c : Config V), 2 * t ≤ c u →
      Reachable G c (Function.update (Function.update c u (c u - 2 * t)) v (c v + t))
  | 0, c, _ => by
    have hne : u ≠ v := G.ne_of_adj huv
    have heq : Function.update (Function.update c u (c u - 0)) v (c v + 0) = c := by
      ext w
      by_cases hwv : w = v
      · subst hwv; simp
      · by_cases hwu : w = u
        · subst hwu; simp
        · simp [hwv]
    simpa [heq] using reachable_refl c
  | t + 1, c, ht => by
    have hne : u ≠ v := G.ne_of_adj huv
    have h2 : 2 ≤ c u := by omega
    set c1 := Function.update (Function.update c u (c u - 2)) v (c v + 1)
    have hstep : PebStep G c c1 := PebStep.move c u v huv h2
    have hc1u : c1 u = c u - 2 := by simp [c1, hne]
    have hc1v : c1 v = c v + 1 := by simp [c1]
    have hih := reachable_multi_move u v huv t c1 (by omega)
    have heq : Function.update (Function.update c1 u (c1 u - 2 * t)) v (c1 v + t) =
        Function.update (Function.update c u (c u - 2 * (t + 1))) v (c v + (t + 1)) := by
      ext w
      by_cases hwv : w = v
      · subst hwv; simp [c1]; omega
      · by_cases hwu : w = u
        · subst hwu; simp [c1, hwv]; omega
        · simp [c1, hwv, hwu]
    rw [heq] at hih
    exact reachable_trans (reachable_step hstep) hih

/-! ### Triangle stack clearing lemma -/

/-- A single-vertex stack of size `s ≥ 1`, `s ≠ 3`, at a vertex `v₀` lying in a triangle
`{v₀, a, b}` is clearable. -/
theorem triangle_stack_clearable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (v₀ a b : V) (hva : G.Adj v₀ a) (hvb : G.Adj v₀ b) (hab : G.Adj a b) :
    ∀ s : ℕ, 1 ≤ s → s ≠ 3 →
      ∀ c : Config V, c v₀ = s → (∀ w, w ≠ v₀ → c w = 0) → Clearable G c := by
  have hne_va : v₀ ≠ a := G.ne_of_adj hva
  have hne_vb : v₀ ≠ b := G.ne_of_adj hvb
  have hne_ab : a ≠ b := G.ne_of_adj hab
  -- Helper: compute mass of a single-vertex stack
  have hmass_single : ∀ (x : V) (k : ℕ) (f : Config V),
      f x = k → (∀ w, w ≠ x → f w = 0) → mass f = k := by
    intro x k f hx h0
    unfold mass
    rw [Finset.sum_eq_single x]
    · exact hx
    · intro w _ hwx; exact h0 w hwx
    · intro h; exact absurd (Finset.mem_univ x) h
  -- Strong induction on s
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 hs3 c hcv h0
    -- Handle s = 1, 2, 4, 5, 6, 8 directly; for s ≥ 7, s ≠ 8 use the 5-move triangle gadget (s ↦ s - 5)
    by_cases hs_1 : s = 1
    · refine ⟨c, reachable_refl c, ?_⟩
      unfold IsCleared
      rw [hmass_single v₀ 1 c (by omega) h0]
    · by_cases hs_2 : s = 2
      · set c1 := Function.update (Function.update c v₀ (c v₀ - 2)) a (c a + 1)
        have hstep : PebStep G c c1 := PebStep.move c v₀ a hva (by omega)
        refine ⟨c1, reachable_step hstep, ?_⟩
        unfold IsCleared
        apply hmass_single a 1 c1
        · simp [c1, h0 a hne_va.symm]
        · intro w hwa
          by_cases hwv : w = v₀
          · subst hwv; simp [c1, hne_va, hcv, hs_2]
          · simp [c1, hwa, hwv, h0 w hwv]
      · by_cases hs_4 : s = 4
        · -- 4 at v₀ → 2 at a → 1 at v₀
          have hr1 := reachable_multi_move v₀ a hva 2 c (by omega)
          set c1 := Function.update (Function.update c v₀ (c v₀ - 2 * 2)) a (c a + 2)
          have hc1a : c1 a = 2 := by simp [c1, h0 a hne_va.symm]
          have hc1_other : ∀ w, w ≠ a → c1 w = 0 := by
            intro w hwa
            by_cases hwv : w = v₀
            · subst hwv; simp [c1, hne_va, hcv, hs_4]
            · simp [c1, hwa, hwv, h0 w hwv]
          set c2 := Function.update (Function.update c1 a (c1 a - 2)) v₀ (c1 v₀ + 1)
          have hstep2 : PebStep G c1 c2 := PebStep.move c1 a v₀ hva.symm (by omega)
          refine ⟨c2, reachable_trans hr1 (reachable_step hstep2), ?_⟩
          unfold IsCleared
          apply hmass_single v₀ 1 c2
          · simp [c2, hc1_other v₀ hne_va]
          · intro w hwv
            by_cases hwa : w = a
            · subst hwa; simp [c2, hne_va.symm, hc1a]
            · simp [c2, hwv, hwa, hc1_other w hwa]
        · by_cases hs_5 : s = 5
          · -- 5 at v₀ → (1 at v₀, 2 at a) → (2 at v₀, 0 at a) → (0 at v₀, 1 at a)
            have hr1 := reachable_multi_move v₀ a hva 2 c (by omega)
            set c1 := Function.update (Function.update c v₀ (c v₀ - 2 * 2)) a (c a + 2)
            have hc1v : c1 v₀ = 1 := by simp [c1, hne_va, hcv, hs_5]
            have hc1a : c1 a = 2 := by simp [c1, h0 a hne_va.symm]
            set c2 := Function.update (Function.update c1 a (c1 a - 2)) v₀ (c1 v₀ + 1)
            have hstep2 : PebStep G c1 c2 := PebStep.move c1 a v₀ hva.symm (by omega)
            have hc2v : c2 v₀ = 2 := by simp [c2, hc1v]
            have hc2_other : ∀ w, w ≠ v₀ → c2 w = 0 := by
              intro w hwv
              by_cases hwa : w = a
              · subst hwa; simp [c2, hne_va.symm, hc1a]
              · simp [c2, hwv, hwa, c1, h0 w hwv]
            have hcl2 := ih 2 (by omega) (by omega) (by omega) c2 hc2v hc2_other
            exact clearable_of_reachable (reachable_trans hr1 (reachable_step hstep2)) hcl2
          · by_cases hs_6 : s = 6
            · -- 6 at v₀ → (4,1,0) → (2,1,1) → (0,2,1) → (0,0,2) → (1,0,0)
              set c1 := Function.update (Function.update c v₀ (c v₀ - 2)) a (c a + 1)
              have hs1' : PebStep G c c1 := PebStep.move c v₀ a hva (by omega)
              set c2 := Function.update (Function.update c1 v₀ (c1 v₀ - 2)) b (c1 b + 1)
              have hs2' : PebStep G c1 c2 := PebStep.move c1 v₀ b hvb (by simp [c1, hne_va, hcv, hs_6])
              set c3 := Function.update (Function.update c2 v₀ (c2 v₀ - 2)) a (c2 a + 1)
              have hs3' : PebStep G c2 c3 := PebStep.move c2 v₀ a hva (by simp [c2, c1, hne_va, hne_vb, hcv, hs_6])
              set c4 := Function.update (Function.update c3 a (c3 a - 2)) b (c3 b + 1)
              have hs4' : PebStep G c3 c4 := PebStep.move c3 a b hab (by
                simp [c3, c2, c1, hne_ab, hne_va.symm, h0 a hne_va.symm])
              set c5 := Function.update (Function.update c4 b (c4 b - 2)) v₀ (c4 v₀ + 1)
              have hs5' : PebStep G c4 c5 := PebStep.move c4 b v₀ hvb.symm (by
                simp [c4, c3, c2, c1, hne_ab.symm, hne_vb.symm, h0 b hne_vb.symm])
              have hreach : Reachable G c c5 :=
                reachable_trans (reachable_step hs1') <|
                reachable_trans (reachable_step hs2') <|
                reachable_trans (reachable_step hs3') <|
                reachable_trans (reachable_step hs4') (reachable_step hs5')
              refine ⟨c5, hreach, ?_⟩
              unfold IsCleared
              apply hmass_single v₀ 1 c5
              · simp [c5, c4, c3, c2, c1, hne_va, hne_vb, hcv, hs_6]
              · intro w hwv
                by_cases hwa : w = a
                · subst hwa; simp [c5, c4, c3, c2, c1, hne_ab, hne_va.symm, h0 w hwv]
                · by_cases hwb : w = b
                  · subst hwb; simp [c5, c4, c3, c2, c1, hne_ab.symm, hne_vb.symm, h0 w hwv]
                  · simp [c5, c4, c3, c2, c1, hwv, hwa, hwb, h0 w hwv]
            · by_cases hs_8 : s = 8
              · -- 8 at v₀ → 4 at a → (4 at a → 2 at v₀ → 1 at a)
                have hr1 := reachable_multi_move v₀ a hva 4 c (by omega)
                set c1 := Function.update (Function.update c v₀ (c v₀ - 2 * 4)) a (c a + 4)
                have hc1a : c1 a = 4 := by simp [c1, h0 a hne_va.symm]
                have hc1_other : ∀ w, w ≠ a → c1 w = 0 := by
                  intro w hwa
                  by_cases hwv : w = v₀
                  · subst hwv; simp [c1, hne_va, hcv, hs_8]
                  · simp [c1, hwa, hwv, h0 w hwv]
                have hr2 := reachable_multi_move a v₀ hva.symm 2 c1 (by omega)
                set c2 := Function.update (Function.update c1 a (c1 a - 2 * 2)) v₀ (c1 v₀ + 2)
                have hc2v : c2 v₀ = 2 := by simp [c2, hc1_other v₀ hne_va]
                have hc2_other : ∀ w, w ≠ v₀ → c2 w = 0 := by
                  intro w hwv
                  by_cases hwa : w = a
                  · subst hwa; simp [c2, hne_va.symm, hc1a]
                  · simp [c2, hwv, hwa, hc1_other w hwa]
                have hcl2 := ih 2 (by omega) (by omega) (by omega) c2 hc2v hc2_other
                exact clearable_of_reachable (reachable_trans hr1 hr2) hcl2
              · -- General case: s ≥ 7 and s ≠ 8, so s - 5 ≥ 2 and s - 5 ≠ 3!
                have hs7 : 7 ≤ s := by omega
                set c1 := Function.update (Function.update c v₀ (c v₀ - 2)) a (c a + 1)
                have hs1' : PebStep G c c1 := PebStep.move c v₀ a hva (by omega)
                set c2 := Function.update (Function.update c1 v₀ (c1 v₀ - 2)) b (c1 b + 1)
                have hs2' : PebStep G c1 c2 := PebStep.move c1 v₀ b hvb (by simp [c1, hne_va, hcv]; omega)
                set c3 := Function.update (Function.update c2 v₀ (c2 v₀ - 2)) a (c2 a + 1)
                have hs3' : PebStep G c2 c3 := PebStep.move c2 v₀ a hva (by simp [c2, c1, hne_va, hne_vb, hcv]; omega)
                set c4 := Function.update (Function.update c3 a (c3 a - 2)) b (c3 b + 1)
                have hs4' : PebStep G c3 c4 := PebStep.move c3 a b hab (by
                  simp [c3, c2, c1, hne_ab, hne_va.symm, h0 a hne_va.symm])
                set c5 := Function.update (Function.update c4 b (c4 b - 2)) v₀ (c4 v₀ + 1)
                have hs5' : PebStep G c4 c5 := PebStep.move c4 b v₀ hvb.symm (by
                  simp [c4, c3, c2, c1, hne_ab.symm, hne_vb.symm, h0 b hne_vb.symm])
                have hreach : Reachable G c c5 :=
                  reachable_trans (reachable_step hs1') <|
                  reachable_trans (reachable_step hs2') <|
                  reachable_trans (reachable_step hs3') <|
                  reachable_trans (reachable_step hs4') (reachable_step hs5')
                have hc5v : c5 v₀ = s - 5 := by
                  simp [c5, c4, c3, c2, c1, hne_va, hne_vb, hcv]; omega
                have hc5_other : ∀ w, w ≠ v₀ → c5 w = 0 := by
                  intro w hwv
                  by_cases hwa : w = a
                  · subst hwa; simp [c5, c4, c3, c2, c1, hne_ab, hne_va.symm, h0 w hwv]
                  · by_cases hwb : w = b
                    · subst hwb; simp [c5, c4, c3, c2, c1, hne_ab.symm, hne_vb.symm, h0 w hwv]
                    · simp [c5, c4, c3, c2, c1, hwv, hwa, hwb, h0 w hwv]
                have hcl5 := ih (s - 5) (by omega) (by omega) (by omega) c5 hc5v hc5_other
                exact clearable_of_reachable hreach hcl5

/-! ### Path sweeping lemmas -/

/-- A list `P` of vertices is a valid path in `G` if consecutive vertices are adjacent. -/
def IsPath {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.Adj u v ∧ IsPath G (v :: rest)

/-- Sweeping a 2-pebble wave along a nodup path `u :: rest` where `c u = 2` and every vertex
in `rest` has `1` pebble ends with `2` pebbles at the last vertex and `0` on all earlier vertices. -/
lemma path_wave_sweep {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ (rest : List V) (u : V) (c : Config V),
      (u :: rest).Nodup → IsPath G (u :: rest) →
      c u = 2 → (∀ x ∈ rest, c x = 1) →
      ∃ c' : Config V, Reachable G c c' ∧
        c' ((u :: rest).getLast (List.cons_ne_nil u rest)) = 2 ∧
        (∀ x ∈ u :: rest, x ≠ (u :: rest).getLast (List.cons_ne_nil u rest) → c' x = 0) ∧
        (∀ w, w ∉ u :: rest → c' w = c w)
  | [], u, c, _, _, hcu, _ =>
    ⟨c, reachable_refl c, by simpa using hcu,
      fun x hx hxu => absurd (List.mem_singleton.mp hx) (by simpa using hxu), fun _ _ => rfl⟩
  | v :: tail, u, c, hnd, hpath, hcu, hrest => by
    have huv : G.Adj u v := hpath.1
    have hpath' : IsPath G (v :: tail) := hpath.2
    have hnd_u : u ∉ v :: tail := (List.nodup_cons.mp hnd).1
    have hnd' : (v :: tail).Nodup := (List.nodup_cons.mp hnd).2
    have hne_uv : u ≠ v := G.ne_of_adj huv
    set c1 := Function.update (Function.update c u (c u - 2)) v (c v + 1)
    have hstep : PebStep G c c1 := PebStep.move c u v huv (by omega)
    have hc1v : c1 v = 2 := by
      have hcv : c v = 1 := hrest v List.mem_cons_self
      simp [c1, hcv]
    have hc1_tail : ∀ x ∈ tail, c1 x = 1 := by
      intro x hx
      have hxv : x ≠ v := fun heq => (List.nodup_cons.mp hnd').1 (heq ▸ hx)
      have hxu : x ≠ u := fun heq => hnd_u (List.mem_cons_of_mem v (heq ▸ hx))
      simp [c1, hxv, hxu, hrest x (List.mem_cons_of_mem v hx)]
    obtain ⟨c', hr', hc'last, hc'zeros, hc'out⟩ :=
      path_wave_sweep tail v c1 hnd' hpath' hc1v hc1_tail
    have hlast_eq : (u :: v :: tail).getLast (List.cons_ne_nil u (v :: tail)) =
        (v :: tail).getLast (List.cons_ne_nil v tail) := List.getLast_cons (List.cons_ne_nil v tail)
    rw [hlast_eq]
    refine ⟨c', reachable_trans (reachable_step hstep) hr', hc'last, ?_, ?_⟩
    · intro x hx hxlast
      rcases List.mem_cons.mp hx with hx_eq | hx'
      · rw [hx_eq, hc'out u hnd_u]
        simp [c1, hne_uv, hcu]
      · exact hc'zeros x hx' hxlast
    · intro w hw
      have hwu : w ≠ u := fun heq => hw (heq ▸ List.mem_cons_self)
      have hw' : w ∉ v :: tail := fun hm => hw (List.mem_cons_of_mem u hm)
      rw [hc'out w hw']
      have hwv : w ≠ v := fun heq => hw' (heq ▸ List.mem_cons_self)
      simp [c1, hwv, hwu]

/-- Clearing a non-empty path `P` from a universal hub `v₀` with `c v₀ ≥ 2` and `∀ x ∈ P, c x = 1`:
returns 1 pebble to `v₀` (net cost 1 at `v₀`) and leaves all vertices outside `v₀ :: P` unchanged. -/
lemma hub_clear_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v₀ : V) (huniv : ∀ u, u ≠ v₀ → G.Adj v₀ u)
    (P : List V) (hPne : P ≠ []) (hPnd : P.Nodup) (hPpath : IsPath G P) (hv₀_not : v₀ ∉ P)
    (c : Config V) (hv₀_ge2 : 2 ≤ c v₀) (hP1 : ∀ x ∈ P, c x = 1) :
    ∃ c' : Config V, Reachable G c c' ∧
      c' v₀ = c v₀ - 1 ∧
      (∀ x ∈ P, c' x = 0) ∧
      (∀ w, w ≠ v₀ → w ∉ P → c' w = c w) := by
  cases P with
  | nil => exact absurd rfl hPne
  | cons u rest =>
    have hne_vu : v₀ ≠ u := fun heq => hv₀_not (heq ▸ List.mem_cons_self)
    have hvu : G.Adj v₀ u := huniv u hne_vu.symm
    set c1 := Function.update (Function.update c v₀ (c v₀ - 2)) u (c u + 1)
    have hstep1 : PebStep G c c1 := PebStep.move c v₀ u hvu hv₀_ge2
    have hc1u : c1 u = 2 := by simp [c1, hP1 u List.mem_cons_self]
    have hc1rest : ∀ x ∈ rest, c1 x = 1 := by
      intro x hx
      have hxu : x ≠ u := fun heq => (List.nodup_cons.mp hPnd).1 (heq ▸ hx)
      have hxv : x ≠ v₀ := fun heq => hv₀_not (List.mem_cons_of_mem u (heq ▸ hx))
      simp [c1, hxu, hxv, hP1 x (List.mem_cons_of_mem u hx)]
    set last := (u :: rest).getLast (List.cons_ne_nil u rest)
    have hlast_mem : last ∈ u :: rest := List.getLast_mem (List.cons_ne_nil u rest)
    obtain ⟨c2, hr2, hc2last, hc2zeros, hc2out⟩ :=
      path_wave_sweep rest u c1 hPnd hPpath hc1u hc1rest
    change c2 last = 2 at hc2last
    have hne_lv : last ≠ v₀ := fun heq => hv₀_not (heq ▸ hlast_mem)
    have hlv : G.Adj last v₀ := (huniv last hne_lv).symm
    set c3 := Function.update (Function.update c2 last (c2 last - 2)) v₀ (c2 v₀ + 1)
    have hstep3 : PebStep G c2 c3 := PebStep.move c2 last v₀ hlv (by omega)
    refine ⟨c3, reachable_trans (reachable_step hstep1) (reachable_trans hr2 (reachable_step hstep3)),
      ?_, ?_, ?_⟩
    · have hc2v : c2 v₀ = c v₀ - 2 := by
        rw [hc2out v₀ hv₀_not]; simp [c1, hne_vu]
      simp [c3, hc2v]; omega
    · intro x hx
      have hxv : x ≠ v₀ := fun heq => hv₀_not (heq ▸ hx)
      by_cases hxl : x = last
      · subst hxl; simp [c3, hxv, hc2last]
      · simp [c3, hxv, hxl, hc2zeros x hx hxl]
    · intro w hwv hwP
      have hwl : w ≠ last := fun heq => hwP (heq ▸ hlast_mem)
      simp [c3, hwv, hwl]
      rw [hc2out w hwP]
      have hwu : w ≠ u := fun heq => hwP (heq ▸ List.mem_cons_self)
      simp [c1, hwu, hwv]

/-- Clearing the final path `P` when `c v₀ = 4` and all vertices outside `v₀ :: P` are empty,
avoiding the stuck `(3, 0, ..., 0)` stack by meeting at a common neighbor `w` of `v₀` and `last`. -/
lemma hub_clear_last_path_four {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (v₀ : V) (huniv : ∀ u, u ≠ v₀ → G.Adj v₀ u)
    (hdeg : ∀ u, u ≠ v₀ → ∃ w, w ≠ v₀ ∧ G.Adj u w)
    (P : List V) (hPne : P ≠ []) (hPnd : P.Nodup) (hPpath : IsPath G P) (hv₀_not : v₀ ∉ P)
    (c : Config V) (hv₀_4 : c v₀ = 4) (hP1 : ∀ x ∈ P, c x = 1)
    (hout0 : ∀ w, w ≠ v₀ → w ∉ P → c w = 0) :
    Clearable G c := by
  cases P with
  | nil => exact absurd rfl hPne
  | cons u rest =>
    have hne_vu : v₀ ≠ u := fun heq => hv₀_not (heq ▸ List.mem_cons_self)
    have hvu : G.Adj v₀ u := huniv u hne_vu.symm
    set c1 := Function.update (Function.update c v₀ (c v₀ - 2)) u (c u + 1)
    have hstep1 : PebStep G c c1 := PebStep.move c v₀ u hvu (by omega)
    have hc1u : c1 u = 2 := by simp [c1, hP1 u List.mem_cons_self]
    have hc1rest : ∀ x ∈ rest, c1 x = 1 := by
      intro x hx
      have hxu : x ≠ u := fun heq => (List.nodup_cons.mp hPnd).1 (heq ▸ hx)
      have hxv : x ≠ v₀ := fun heq => hv₀_not (List.mem_cons_of_mem u (heq ▸ hx))
      simp [c1, hxu, hxv, hP1 x (List.mem_cons_of_mem u hx)]
    set last := (u :: rest).getLast (List.cons_ne_nil u rest)
    have hlast_mem : last ∈ u :: rest := List.getLast_mem (List.cons_ne_nil u rest)
    obtain ⟨c2, hr2, hc2last, hc2zeros, hc2out⟩ :=
      path_wave_sweep rest u c1 hPnd hPpath hc1u hc1rest
    change c2 last = 2 at hc2last
    have hne_lv : last ≠ v₀ := fun heq => hv₀_not (heq ▸ hlast_mem)
    -- Now c2 v₀ = 2, c2 last = 2, and all other vertices are 0!
    have hc2v : c2 v₀ = 2 := by
      rw [hc2out v₀ hv₀_not]; simp [c1, hne_vu, hv₀_4]
    have hc2_other : ∀ x, x ≠ v₀ → x ≠ last → c2 x = 0 := by
      intro x hxv hxl
      by_cases hxP : x ∈ u :: rest
      · exact hc2zeros x hxP hxl
      · rw [hc2out x hxP]
        have hxu : x ≠ u := fun heq => hxP (heq ▸ List.mem_cons_self)
        simp [c1, hxu, hxv, hout0 x hxv hxP]
    -- Pick a neighbor w ≠ v₀ of last; then v₀, last, w form a triangle!
    obtain ⟨w, hwv, hlw⟩ := hdeg last hne_lv
    have hvw : G.Adj v₀ w := huniv w hwv
    have hne_wl : w ≠ last := (G.ne_of_adj hlw).symm
    -- Moves: v₀ ⇒ w (c3: v₀=0, last=2, w=1), last ⇒ w (c4: w=2), w ⇒ v₀ (c5: v₀=1)
    set c3 := Function.update (Function.update c2 v₀ (c2 v₀ - 2)) w (c2 w + 1)
    have hstep3 : PebStep G c2 c3 := PebStep.move c2 v₀ w hvw (by omega)
    set c4 := Function.update (Function.update c3 last (c3 last - 2)) w (c3 w + 1)
    have hstep4 : PebStep G c3 c4 := PebStep.move c3 last w hlw (by simp [c3, hne_wl.symm, hne_lv, hc2last])
    set c5 := Function.update (Function.update c4 w (c4 w - 2)) v₀ (c4 v₀ + 1)
    have hstep5 : PebStep G c4 c5 := PebStep.move c4 w v₀ hvw.symm (by
      simp [c4, c3, hc2_other w hwv hne_wl])
    have hreach : Reachable G c c5 :=
      reachable_trans (reachable_step hstep1) <|
      reachable_trans hr2 <|
      reachable_trans (reachable_step hstep3) <|
      reachable_trans (reachable_step hstep4) (reachable_step hstep5)
    refine ⟨c5, hreach, ?_⟩
    unfold IsCleared mass
    rw [Finset.sum_eq_single v₀]
    · simp [c5, c4, c3, hne_lv.symm, hwv.symm, hc2v]
    · intro x _ hxv
      by_cases hxw : x = w
      · subst hxw; simp [c5, c4, c3, hxv, hc2_other x hxv hne_wl]
      · by_cases hxl : x = last
        · subst hxl; simp [c5, c4, c3, hne_lv, hne_wl.symm, hc2last]
        · simp [c5, c4, c3, hxv, hxw, hxl, hc2_other x hxv hxl]
    · intro h; exact absurd (Finset.mem_univ v₀) h

/-- Clearing a list of pairwise-disjoint paths covering all non-empty rim vertices when
`c v₀ ≥ paths.length + 1`. -/
lemma hub_clear_path_cover {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (v₀ : V) (huniv : ∀ u, u ≠ v₀ → G.Adj v₀ u)
    (hdeg : ∀ u, u ≠ v₀ → ∃ w, w ≠ v₀ ∧ G.Adj u w)
    (hne_rim : ∃ a : V, a ≠ v₀) :
    ∀ (paths : List (List V)) (c : Config V),
      (∀ P ∈ paths, P ≠ [] ∧ P.Nodup ∧ IsPath G P ∧ v₀ ∉ P) →
      paths.Pairwise (fun P Q => ∀ x ∈ P, x ∉ Q) →
      (∀ P ∈ paths, ∀ x ∈ P, c x = 1) →
      (∀ w, w ≠ v₀ → (∀ P ∈ paths, w ∉ P) → c w = 0) →
      paths.length + 1 ≤ c v₀ →
      (paths = [] → c v₀ ≠ 3) →
      Clearable G c
  | [], c, _, _, _, hout0, hv1, hne3 => by
    obtain ⟨a, hav⟩ := hne_rim
    obtain ⟨b, hbv, hab⟩ := hdeg a hav
    have h0 : ∀ w, w ≠ v₀ → c w = 0 := fun w hw => hout0 w hw (fun _ h => absurd h (List.not_mem_nil))
    exact triangle_stack_clearable v₀ a b (huniv a hav) (huniv b hbv) hab (c v₀)
      (by simpa using hv1) (hne3 rfl) c rfl h0
  | [P], c, hvalid, _, hones, hout0, hv2, _ => by
    have ⟨hPne, hPnd, hPpath, hv₀_not⟩ := hvalid P List.mem_cons_self
    have hP1 : ∀ x ∈ P, c x = 1 := hones P List.mem_cons_self
    have houtP : ∀ w, w ≠ v₀ → w ∉ P → c w = 0 := fun w hwv hwP =>
      hout0 w hwv (fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hwP)
    by_cases hv4 : c v₀ = 4
    · exact hub_clear_last_path_four v₀ huniv hdeg P hPne hPnd hPpath hv₀_not c hv4 hP1 houtP
    · obtain ⟨c', hr, hc'v, hc'P, hc'out⟩ :=
        hub_clear_path v₀ huniv P hPne hPnd hPpath hv₀_not c (by simpa using hv2) hP1
      obtain ⟨a, hav⟩ := hne_rim
      obtain ⟨b, hbv, hab⟩ := hdeg a hav
      have hc'0 : ∀ w, w ≠ v₀ → c' w = 0 := by
        intro w hwv
        by_cases hwP : w ∈ P
        · exact hc'P w hwP
        · rw [hc'out w hwv hwP]; exact houtP w hwv hwP
      have hcl' := triangle_stack_clearable v₀ a b (huniv a hav) (huniv b hbv) hab (c' v₀)
        (by simp [hc'v]; simp at hv2; omega) (by simp [hc'v]; omega) c' rfl hc'0
      exact clearable_of_reachable hr hcl'
  | P :: Q :: rest, c, hvalid, hpair, hones, hout0, hvc, _ => by
    have ⟨hPne, hPnd, hPpath, hv₀_not⟩ := hvalid P List.mem_cons_self
    have hP1 : ∀ x ∈ P, c x = 1 := hones P List.mem_cons_self
    have hdisj : ∀ R ∈ Q :: rest, ∀ x ∈ P, x ∉ R := (List.pairwise_cons.mp hpair).1
    obtain ⟨c', hr, hc'v, hc'P, hc'out⟩ :=
      hub_clear_path v₀ huniv P hPne hPnd hPpath hv₀_not c (by simp at hvc; omega) hP1
    have hvalid' : ∀ R ∈ Q :: rest, R ≠ [] ∧ R.Nodup ∧ IsPath G R ∧ v₀ ∉ R :=
      fun R hR => hvalid R (List.mem_cons_of_mem P hR)
    have hpair' : (Q :: rest).Pairwise (fun A B => ∀ x ∈ A, x ∉ B) := (List.pairwise_cons.mp hpair).2
    have hones' : ∀ R ∈ Q :: rest, ∀ x ∈ R, c' x = 1 := by
      intro R hR x hx
      have hxv : x ≠ v₀ := fun heq => (hvalid' R hR).2.2.2 (heq ▸ hx)
      have hxP : x ∉ P := fun hm => hdisj R hR x hm hx
      rw [hc'out x hxv hxP]
      exact hones R (List.mem_cons_of_mem P hR) x hx
    have hout0' : ∀ w, w ≠ v₀ → (∀ R ∈ Q :: rest, w ∉ R) → c' w = 0 := by
      intro w hwv hwQR
      by_cases hwP : w ∈ P
      · exact hc'P w hwP
      · rw [hc'out w hwv hwP]
        apply hout0 w hwv
        intro R hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hwP
        · exact hwQR R hR'
    have hvc' : (Q :: rest).length + 1 ≤ c' v₀ := by
      rw [hc'v]; simp at hvc ⊢; omega
    have hcl' := hub_clear_path_cover v₀ huniv hdeg hne_rim (Q :: rest) c'
      hvalid' hpair' hones' hout0' hvc' (fun h => by cases h)
    exact clearable_of_reachable hr hcl'

/-! ### Special case: Hamiltonian cycle with one 3 and all other rim vertices 1 -/

/-- Rotate a nodup cycle so that a given element `u₀` comes first. -/
lemma cycle_rotate_to_head {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : List V) (hnd : C.Nodup) (hpath : IsPath G C)
    (hclose : ∀ hne : C ≠ [], G.Adj (C.getLast hne) (C.head hne))
    (u₀ : V) (hu₀ : u₀ ∈ C) :
    ∃ rest : List V, (u₀ :: rest).Nodup ∧ IsPath G (u₀ :: rest) ∧
      (∀ x, x ∈ u₀ :: rest ↔ x ∈ C) ∧
      (∀ hne : rest ≠ [], G.Adj (rest.getLast hne) u₀) := by
  -- Induction on the index of u₀ in C by rotating one step at a time
  have hrot : ∀ (n : ℕ) (L : List V), L.Nodup → IsPath G L →
      (∀ hne : L ≠ [], G.Adj (L.getLast hne) (L.head hne)) →
      u₀ ∈ L → L.idxOf u₀ = n →
      ∃ rest : List V, (u₀ :: rest).Nodup ∧ IsPath G (u₀ :: rest) ∧
        (∀ x, x ∈ u₀ :: rest ↔ x ∈ L) ∧
        (∀ hne : rest ≠ [], G.Adj (rest.getLast hne) u₀) := by
    intro n
    induction n with
    | zero =>
      intro L hLnd hLpath hLcl hmem hidx
      cases L with
      | nil => cases hmem
      | cons a tail =>
        have ha : a = u₀ := by
          by_contra hne
          rw [List.idxOf_cons_ne _ hne] at hidx
          omega
        subst ha
        refine ⟨tail, hLnd, hLpath, fun _ => Iff.rfl, ?_⟩
        intro hne
        have hcons_ne : a :: tail ≠ [] := List.cons_ne_nil _ _
        have hlast : (a :: tail).getLast hcons_ne = tail.getLast hne := List.getLast_cons hne
        simpa [hlast] using hLcl hcons_ne
    | succ k ih =>
      intro L hLnd hLpath hLcl hmem hidx
      cases L with
      | nil => cases hmem
      | cons a tail =>
        have hne_au : a ≠ u₀ := by
          intro heq; subst heq; simp at hidx
        have hu_tail : u₀ ∈ tail := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hne_au
          · exact h
        have htail_ne : tail ≠ [] := List.ne_nil_of_mem hu_tail
        -- Rotate L = a :: tail to L' = tail ++ [a]
        set L' := tail ++ [a]
        have hL'nd : L'.Nodup := by
          rw [List.nodup_append]
          refine ⟨(List.nodup_cons.mp hLnd).2, List.nodup_singleton a, ?_⟩
          intro x hx y hy heq
          rw [List.mem_singleton.mp hy] at heq
          subst heq
          exact (List.nodup_cons.mp hLnd).1 hx
        have hL'path : IsPath G L' := by
          -- Helper: appending an adjacent vertex to a path preserves IsPath
          have happ : ∀ (M : List V) (hMne : M ≠ []), IsPath G M →
              G.Adj (M.getLast hMne) a → IsPath G (M ++ [a]) := by
            intro M
            induction M with
            | nil => intro h; exact absurd rfl h
            | cons x xs ihM =>
              intro _ hMp hadj
              cases xs with
              | nil =>
                simp only [List.cons_append, List.nil_append, IsPath]
                exact ⟨by simpa using hadj, trivial⟩
              | cons y ys =>
                simp only [List.cons_append, IsPath]
                refine ⟨hMp.1, ihM (List.cons_ne_nil y ys) hMp.2 ?_⟩
                simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hadj
          have htail_path : IsPath G tail := by
            cases tail with
            | nil => exact absurd rfl htail_ne
            | cons b bs => exact hLpath.2
          have hlast_adj : G.Adj (tail.getLast htail_ne) a := by
            have := hLcl (List.cons_ne_nil a tail)
            rwa [List.getLast_cons htail_ne, List.head_cons] at this
          exact happ tail htail_ne htail_path hlast_adj
        have hL'cl : ∀ hne : L' ≠ [], G.Adj (L'.getLast hne) (L'.head hne) := by
          intro hne
          have hlast : L'.getLast hne = a := List.getLast_append_singleton tail
          have hhead : L'.head hne = tail.head htail_ne := by
            cases tail with
            | nil => exact absurd rfl htail_ne
            | cons b bs => rfl
          rw [hlast, hhead]
          cases tail with
          | nil => exact absurd rfl htail_ne
          | cons b bs => exact hLpath.1
        have hidx' : L'.idxOf u₀ = k := by
          rw [List.idxOf_cons_ne _ hne_au] at hidx
          have hidx_tail : tail.idxOf u₀ = k := by omega
          rw [List.idxOf_append_of_mem hu_tail, hidx_tail]
        obtain ⟨rest, h1, h2, h3, h4⟩ := ih L' hL'nd hL'path hL'cl
          (List.mem_append_left [a] hu_tail) hidx'
        refine ⟨rest, h1, h2, ?_, h4⟩
        intro x
        rw [h3 x]
        simp [L', or_comm]
  exact hrot (C.idxOf u₀) C hnd hpath hclose hu₀ rfl

lemma ham_cycle_three_ones_clearable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (v₀ : V) (huniv : ∀ u, u ≠ v₀ → G.Adj v₀ u)
    (C : List V) (hnd : C.Nodup) (hpath : IsPath G C)
    (hclose : ∀ hne : C ≠ [], G.Adj (C.getLast hne) (C.head hne))
    (hcover : ∀ w, w ≠ v₀ → w ∈ C) (hv₀_not : v₀ ∉ C)
    (hClen : 2 ≤ C.length)
    (u₀ : V) (hu₀_ne : u₀ ≠ v₀)
    (c : Config V) (hcv₀ : c v₀ = 0) (hcu₀ : c u₀ = 3)
    (hones : ∀ w, w ≠ v₀ → w ≠ u₀ → c w = 1) :
    Clearable G c := by
  obtain ⟨rest, hnd', hpath', hmem', hcl'⟩ :=
    cycle_rotate_to_head C hnd hpath hclose u₀ (hcover u₀ hu₀_ne)
  have hrest_ne : rest ≠ [] := by
    intro hemp
    have hlen_eq : (u₀ :: rest).length = C.length := by
      have h1 : (u₀ :: rest).toFinset = C.toFinset := by
        ext x; simp only [List.mem_toFinset]; exact hmem' x
      have h2 := congrArg Finset.card h1
      rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd] at h2
      exact h2
    rw [hemp] at hlen_eq
    simp at hlen_eq
    omega
  cases rest with
  | nil => exact absurd rfl hrest_ne
  | cons u₁ tail =>
    have hu₀u₁ : G.Adj u₀ u₁ := hpath'.1
    have hnd_u₀ : u₀ ∉ u₁ :: tail := (List.nodup_cons.mp hnd').1
    have hnd_rest : (u₁ :: tail).Nodup := (List.nodup_cons.mp hnd').2
    have hne_u₀u₁ : u₀ ≠ u₁ := G.ne_of_adj hu₀u₁
    have hu₁v : u₁ ≠ v₀ := fun heq => hv₀_not ((hmem' u₁).mp (List.mem_cons_of_mem u₀ List.mem_cons_self) |> fun h => heq ▸ h)
    -- Step 1: u₀ ⇒ u₁ (now c1 u₀ = 1, c1 u₁ = 2, tail all 1, v₀ = 0)
    set c1 := Function.update (Function.update c u₀ (c u₀ - 2)) u₁ (c u₁ + 1)
    have hstep1 : PebStep G c c1 := PebStep.move c u₀ u₁ hu₀u₁ (by omega)
    have hc1u₁ : c1 u₁ = 2 := by simp [c1, hones u₁ hu₁v hne_u₀u₁.symm]
    have hc1tail : ∀ x ∈ tail, c1 x = 1 := by
      intro x hx
      have hxu₁ : x ≠ u₁ := fun heq => (List.nodup_cons.mp hnd_rest).1 (heq ▸ hx)
      have hxu₀ : x ≠ u₀ := fun heq => hnd_u₀ (List.mem_cons_of_mem u₁ (heq ▸ hx))
      have hxv : x ≠ v₀ := fun heq => hv₀_not ((hmem' x).mp (List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ hx)) |> fun h => heq ▸ h)
      simp [c1, hxu₁, hxu₀, hones x hxv hxu₀]
    -- Step 2: Sweep wave along u₁ :: tail to last vertex (which is adjacent to u₀!)
    set last := (u₁ :: tail).getLast (List.cons_ne_nil u₁ tail)
    have hlast_mem : last ∈ u₁ :: tail := List.getLast_mem (List.cons_ne_nil u₁ tail)
    obtain ⟨c2, hr2, hc2last, hc2zeros, hc2out⟩ :=
      path_wave_sweep tail u₁ c1 hnd_rest hpath'.2 hc1u₁ hc1tail
    change c2 last = 2 at hc2last
    have hlast_adj : G.Adj last u₀ := hcl' (List.cons_ne_nil u₁ tail)
    have hne_lu₀ : last ≠ u₀ := G.ne_of_adj hlast_adj
    -- Step 3: last ⇒ u₀ (c3 u₀ = 2, all others 0), Step 4: u₀ ⇒ v₀ (c4 v₀ = 1, all others 0)
    have hc2u₀ : c2 u₀ = 1 := by
      rw [hc2out u₀ hnd_u₀]; simp [c1, hne_u₀u₁, hcu₀]
    have hc2v₀ : c2 v₀ = 0 := by
      have hv₀_not_rest : v₀ ∉ u₁ :: tail := fun hm => hv₀_not ((hmem' v₀).mp (List.mem_cons_of_mem u₀ hm))
      rw [hc2out v₀ hv₀_not_rest]; simp [c1, hu₁v.symm, hu₀_ne.symm, hcv₀]
    set c3 := Function.update (Function.update c2 last (c2 last - 2)) u₀ (c2 u₀ + 1)
    have hstep3 : PebStep G c2 c3 := PebStep.move c2 last u₀ hlast_adj (by omega)
    set c4 := Function.update (Function.update c3 u₀ (c3 u₀ - 2)) v₀ (c3 v₀ + 1)
    have hstep4 : PebStep G c3 c4 := PebStep.move c3 u₀ v₀ (huniv u₀ hu₀_ne).symm (by simp [c3, hc2u₀])
    have hreach : Reachable G c c4 :=
      reachable_trans (reachable_step hstep1) <|
      reachable_trans hr2 <|
      reachable_trans (reachable_step hstep3) (reachable_step hstep4)
    refine ⟨c4, hreach, ?_⟩
    unfold IsCleared mass
    rw [Finset.sum_eq_single v₀]
    · have hv₀_ne_last : v₀ ≠ last := fun heq => hv₀_not ((hmem' v₀).mp (List.mem_cons_of_mem u₀ (heq ▸ hlast_mem)))
      simp [c4, c3, hu₀_ne.symm, hv₀_ne_last, hc2v₀]
    · intro x _ hxv
      by_cases hxu₀ : x = u₀
      · subst hxu₀; simp [c4, c3, hu₀_ne, hc2u₀]
      · have hx_rest : x ∈ u₁ :: tail := by
          have hxC : x ∈ u₀ :: u₁ :: tail := (hmem' x).mpr (hcover x hxv)
          rcases List.mem_cons.mp hxC with rfl | h
          · exact absurd rfl hxu₀
          · exact h
        by_cases hxl : x = last
        · subst hxl; simp [c4, c3, hxv, hxu₀, hc2last]
        · simp [c4, c3, hxv, hxu₀, hxl, hc2zeros x hx_rest hxl]
    · intro h; exact absurd (Finset.mem_univ v₀) h

/-! ### Phase 1: Draining all rim vertices to `{0, 1}` into `v₀` -/

lemma drain_rim_vertices {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (v₀ : V) (huniv : ∀ u, u ≠ v₀ → G.Adj v₀ u) (c : Config V) :
    ∃ c' : Config V, Reachable G c c' ∧
      (∀ u, u ≠ v₀ → c' u = c u % 2) ∧
      c' v₀ = c v₀ + ∑ u ∈ Finset.univ.erase v₀, c u / 2 := by
  -- Induct on a Finset S ⊆ univ.erase v₀ of vertices drained so far
  have haux : ∀ (S : Finset V), v₀ ∉ S →
      ∃ c' : Config V, Reachable G c c' ∧
        (∀ u ∈ S, c' u = c u % 2) ∧
        (∀ u, u ≠ v₀ → u ∉ S → c' u = c u) ∧
        c' v₀ = c v₀ + ∑ u ∈ S, c u / 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨c, reachable_refl c, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ _ => rfl, by simp⟩
    | insert a S ha ih =>
      intro hv₀_not
      have hav : a ≠ v₀ := fun heq => hv₀_not (heq ▸ Finset.mem_insert_self a S)
      have hv₀_notS : v₀ ∉ S := fun h => hv₀_not (Finset.mem_insert_of_mem h)
      obtain ⟨c1, hr1, hS1, hout1, hv1⟩ := ih hv₀_notS
      have hc1a : c1 a = c a := hout1 a hav ha
      have hr2 := reachable_multi_move a v₀ (huniv a hav).symm (c a / 2) c1 (by omega)
      set c2 := Function.update (Function.update c1 a (c1 a - 2 * (c a / 2))) v₀ (c1 v₀ + c a / 2)
      refine ⟨c2, reachable_trans hr1 hr2, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · simp [c2, hav, hc1a]; omega
        · have hua : u ≠ a := fun heq => ha (heq ▸ huS)
          have huv : u ≠ v₀ := fun heq => hv₀_notS (heq ▸ huS)
          simp [c2, huv, hua, hS1 u huS]
      · intro u huv hu_not
        have hua : u ≠ a := fun heq => hu_not (heq ▸ Finset.mem_insert_self a S)
        have huS : u ∉ S := fun h => hu_not (Finset.mem_insert_of_mem h)
        simp [c2, huv, hua, hout1 u huv huS]
      · simp [c2, hv1, Finset.sum_insert ha]; ring
  obtain ⟨c', hr, hmem, _, hv⟩ := haux (Finset.univ.erase v₀) (Finset.notMem_erase v₀ Finset.univ)
  exact ⟨c', hr, fun u hu => hmem u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩), hv⟩

/-! ### Main General Unconditional Theorem -/

theorem universal_hub_perfectly_pebblable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V)
    (huniv : ∀ u, u ≠ v₀ → G.Adj v₀ u)
    (hcard6 : 6 ≤ Fintype.card V)
    (hdeg : ∀ u, u ≠ v₀ → ∃ w, w ≠ v₀ ∧ G.Adj u w)
    (hham : ∃ C : List V, C.Nodup ∧ IsPath G C ∧
      (∀ hne : C ≠ [], G.Adj (C.getLast hne) (C.head hne)) ∧
      (∀ w, w ≠ v₀ → w ∈ C) ∧ v₀ ∉ C)
    (hpathcov : ∀ S : Finset V, v₀ ∉ S → S.Nonempty →
      ∃ paths : List (List V),
        (∀ P ∈ paths, P ≠ [] ∧ P.Nodup ∧ IsPath G P ∧ v₀ ∉ P) ∧
        paths.Pairwise (fun P Q => ∀ x ∈ P, x ∉ Q) ∧
        (∀ x, x ∈ S ↔ ∃ P ∈ paths, x ∈ P) ∧
        paths.length ≤ max 1 (((Fintype.card V - 1 - S.card) + 1) / 2)) :
    IsPerfectlyPebblable G := by
  refine ⟨?_, ?_⟩
  · intro c hmass
    obtain ⟨c', hr, hrem, hv'⟩ := drain_rim_vertices v₀ huniv c
    -- Let S = {u ≠ v₀ | c' u = 1}, Z = {u ≠ v₀ | c' u = 0}
    set rim : Finset V := Finset.univ.erase v₀
    have hrim_card : rim.card = Fintype.card V - 1 := by
      simp [rim, Finset.card_erase_of_mem (Finset.mem_univ v₀)]
    set S : Finset V := rim.filter (fun u => c' u = 1)
    set Z : Finset V := rim.filter (fun u => c' u = 0)
    have hSZ_sum : S.card + Z.card = rim.card := by
      have hunion : S ∪ Z = rim := by
        ext u
        simp only [S, Z, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro hu
          have huv : u ≠ v₀ := (Finset.mem_erase.mp hu).1
          have hmod := hrem u huv
          have : c u % 2 = 0 ∨ c u % 2 = 1 := Nat.mod_two_eq_zero_or_one (c u)
          rcases this with h0 | h1
          · exact Or.inr ⟨hu, by omega⟩
          · exact Or.inl ⟨hu, by omega⟩
      have hdisj : Disjoint S Z := by
        rw [Finset.disjoint_left]
        intro u huS huZ
        have h1 := (Finset.mem_filter.mp huS).2
        have h0 := (Finset.mem_filter.mp huZ).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    -- Exact arithmetic identity: 2 * c' v₀ = c v₀ + Z.card + (mass c - rim.card)
    have hsum_rim : ∑ u ∈ rim, c u = 2 * (∑ u ∈ rim, c u / 2) + S.card := by
      have h1 : ∑ u ∈ rim, c u = ∑ u ∈ rim, (2 * (c u / 2) + c u % 2) := by
        apply Finset.sum_congr rfl
        intro u _; omega
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have h2 : ∑ u ∈ rim, c u % 2 = ∑ u ∈ S, 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not rim (fun u => c' u = 1)]
        have hleft : ∑ u ∈ rim.filter (fun u => c' u = 1), c u % 2 = ∑ u ∈ S, 1 := by
          apply Finset.sum_congr rfl
          intro u hu
          have huv : u ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
          have hc'1 : c' u = 1 := (Finset.mem_filter.mp hu).2
          rw [← hrem u huv, hc'1]
        have hright : ∑ u ∈ rim.filter (fun u => ¬c' u = 1), c u % 2 = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have huv : u ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
          have hne1 : c' u ≠ 1 := (Finset.mem_filter.mp hu).2
          have hmod := hrem u huv
          omega
        rw [hleft, hright, add_zero]
      rw [h2]; simp
    have hmass_split : mass c = c v₀ + ∑ u ∈ rim, c u := by
      unfold mass
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have h2cv' : 2 * c' v₀ = c v₀ + Z.card + (mass c - rim.card) := by
      omega
    have hne_rim : ∃ a : V, a ≠ v₀ := by
      have : 0 < rim.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp this
      exact ⟨a, (Finset.mem_erase.mp ha).1⟩
    by_cases hcv'1 : c' v₀ ≤ 1
    · -- Special case: c v₀ = 0, Z = ∅, mass c = |V| + 1 -> unique u₀ with c u₀ = 3, rest 1!
      have hcv0 : c v₀ = 0 := by omega
      have hZ0 : Z.card = 0 := by omega
      have hmass_eq : mass c = Fintype.card V + 1 := by omega
      have hrem1 : ∀ u, u ≠ v₀ → c u % 2 = 1 := by
        intro u huv
        have hu_rim : u ∈ rim := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
        have hu_notZ : u ∉ Z := by
          intro h; have := Finset.card_pos.mpr ⟨u, h⟩; omega
        have hne0 : c' u ≠ 0 := fun h0 => hu_notZ (Finset.mem_filter.mpr ⟨hu_rim, h0⟩)
        have hm := hrem u huv
        omega
      -- Every u ∈ rim has c u ≥ 1 and ∑ (c u / 2) = 1
      have hdiv_sum : ∑ u ∈ rim, c u / 2 = 1 := by omega
      have hex_u0 : ∃ u₀ ∈ rim, c u₀ / 2 = 1 := by
        by_contra hall
        push Not at hall
        have : ∑ u ∈ rim, c u / 2 ≠ 1 := by
          by_cases h0 : ∀ u ∈ rim, c u / 2 = 0
          · rw [Finset.sum_eq_zero h0]; omega
          · push Not at h0
            obtain ⟨u, hu, hne0⟩ := h0
            have hge2 : 2 ≤ c u / 2 := by have := hall u hu; omega
            have hle := Finset.single_le_sum (fun x _ => Nat.zero_le (c x / 2)) hu
            omega
        exact this hdiv_sum
      obtain ⟨u₀, hu₀_rim, hu₀_div⟩ := hex_u0
      have hu₀_ne : u₀ ≠ v₀ := (Finset.mem_erase.mp hu₀_rim).1
      have hcu₀ : c u₀ = 3 := by have := hrem1 u₀ hu₀_ne; omega
      have hones : ∀ w, w ≠ v₀ → w ≠ u₀ → c w = 1 := by
        intro w hwv hwu₀
        have hw_rim : w ∈ rim := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
        have hw_div0 : c w / 2 = 0 := by
          by_contra hne0
          have hpair : c u₀ / 2 + c w / 2 ≤ ∑ u ∈ rim, c u / 2 := by
            have hsub : ({u₀, w} : Finset V) ⊆ rim := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hu₀_rim
              · rw [Finset.mem_singleton.mp hx']; exact hw_rim
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => c x / 2) hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair hwu₀.symm] at hsum
            exact hsum
          omega
        have := hrem1 w hwv; omega
      obtain ⟨C, hCnd, hCpath, hCcl, hCcov, hCv₀⟩ := hham
      have hClen : 2 ≤ C.length := by
        have hsub : rim ⊆ C.toFinset := fun x hx => List.mem_toFinset.mpr (hCcov x (Finset.mem_erase.mp hx).1)
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hCnd] at hle
        omega
      exact ham_cycle_three_ones_clearable v₀ huniv C hCnd hCpath hCcl hCcov hCv₀ hClen u₀ hu₀_ne c hcv0 hcu₀ hones
    · -- Main case: c' v₀ ≥ 2!
      by_cases hSemp : S = ∅
      · -- All rim vertices are 0 in c', so Z.card = |V| - 1 ≥ 5, hence c' v₀ ≥ 4!
        have hZ_all : Z.card = rim.card := by simp [hSemp] at hSZ_sum; exact hSZ_sum
        have hc'v4 : 4 ≤ c' v₀ := by omega
        have hout0 : ∀ w, w ≠ v₀ → (∀ P ∈ ([] : List (List V)), w ∉ P) → c' w = 0 := by
          intro w hwv _
          have hw_rim : w ∈ rim := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
          have hw_notS : w ∉ S := by simp [hSemp]
          have hne1 : c' w ≠ 1 := fun h1 => hw_notS (Finset.mem_filter.mpr ⟨hw_rim, h1⟩)
          have hm := hrem w hwv
          omega
        have hcl' := hub_clear_path_cover v₀ huniv hdeg hne_rim [] c'
          (fun _ h => absurd h (List.not_mem_nil)) List.Pairwise.nil
          (fun _ h => absurd h (List.not_mem_nil)) hout0 (by simp; omega) (fun _ => by omega)
        exact clearable_of_reachable hr hcl'
      · have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSemp
        have hv₀_notS : v₀ ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        obtain ⟨paths, hvalid, hpair, hmem_S, hlen_bound⟩ := hpathcov S hv₀_notS hSnonempty
        have hZ_eq : Fintype.card V - 1 - S.card = Z.card := by omega
        rw [hZ_eq] at hlen_bound
        have hones : ∀ P ∈ paths, ∀ x ∈ P, c' x = 1 := by
          intro P hP x hx
          have hxS : x ∈ S := (hmem_S x).mpr ⟨P, hP, hx⟩
          exact (Finset.mem_filter.mp hxS).2
        have hout0 : ∀ w, w ≠ v₀ → (∀ P ∈ paths, w ∉ P) → c' w = 0 := by
          intro w hwv hnotP
          have hw_rim : w ∈ rim := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
          have hw_notS : w ∉ S := fun hm => by
            obtain ⟨P, hP, hxP⟩ := (hmem_S w).mp hm
            exact hnotP P hP hxP
          have hne1 : c' w ≠ 1 := fun h1 => hw_notS (Finset.mem_filter.mpr ⟨hw_rim, h1⟩)
          have hm := hrem w hwv
          omega
        have hvc : paths.length + 1 ≤ c' v₀ := by
          rcases max_cases 1 ((Z.card + 1) / 2) with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · omega
          · omega
        have hpaths_ne : paths ≠ [] := by
          intro hemp
          obtain ⟨x, hxS⟩ := hSnonempty
          obtain ⟨P, hP, _⟩ := (hmem_S x).mp hxS
          rw [hemp] at hP
          exact List.not_mem_nil hP
        have hcl' := hub_clear_path_cover v₀ huniv hdeg hne_rim paths c'
          hvalid hpair hones hout0 hvc (fun h => absurd h hpaths_ne)
        exact clearable_of_reachable hr hcl'
  · exact ⟨fun _ => 1, allOnes_not_stackable G (by omega)⟩


/-! ### Family 1: Ultra-Sparse Cone over Cycle Square `K_1 ∨ C_k^2` (`|V| = k + 1`, `|E| = 3k`) -/

/-- Cyclic step-1 or step-2 adjacency on `Fin k` (the cycle square `C_k^2`). -/
def cycleSqAdj (k : ℕ) (u v : Fin k) : Prop :=
  u ≠ v ∧ ((v.val + k - u.val) % k ≤ 2 ∨ (u.val + k - v.val) % k ≤ 2)

instance (k : ℕ) : DecidableRel (cycleSqAdj k) := by
  intro u v; unfold cycleSqAdj; infer_instance

/-- The cone over the cycle square `K_1 ∨ C_k^2` on `Option (Fin k)` (`none` is the hub `v₀`). -/
def coneCycleSq (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => cycleSqAdj k u v
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [cycleSqAdj, ne_comm, or_comm]⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp_all [cycleSqAdj]⟩

instance (k : ℕ) : DecidableRel (coneCycleSq k).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [coneCycleSq] <;> infer_instance

theorem coneCycleSq_card (k : ℕ) : Fintype.card (Option (Fin k)) = k + 1 := by
  simp

lemma cycleSqAdj_step1 (k : ℕ) (hk : 5 ≤ k) (i : Fin k) :
    cycleSqAdj k i ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  unfold cycleSqAdj
  have hi := i.isLt
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    by_cases h1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hval; omega
  · left
    dsimp only
    by_cases h1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1]
      have : i.val + 1 + k - i.val = 1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self]
      have : 0 + k - i.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]; omega

lemma cycleSqAdj_step2 (k : ℕ) (hk : 5 ≤ k) (i : Fin k) :
    cycleSqAdj k i ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ := by
  unfold cycleSqAdj
  have hi := i.isLt
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    by_cases h2 : i.val + 2 < k
    · rw [Nat.mod_eq_of_lt h2] at hval; omega
    · have : (i.val + 2) % k = i.val + 2 - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hval; omega
  · left
    dsimp only
    by_cases h2 : i.val + 2 < k
    · rw [Nat.mod_eq_of_lt h2]
      have : i.val + 2 + k - i.val = 2 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hm : (i.val + 2) % k = i.val + 2 - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have : i.val + 2 - k + k - i.val = 2 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]


lemma fin_shift_ne (k : ℕ) (_hk : 5 ≤ k) (i : Fin k) (a b : ℕ) (ha : a < k) (hb : b < k)
    (hab : a ≠ b) : (i.val + a) % k ≠ (i.val + b) % k := by
  intro h
  have h2 : a % k = b % k := Nat.ModEq.add_left_cancel' i.val h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  exact hab h2

/-- Exact edge count of `K_1 ∨ C_k^2`: `|E| = 3k` for every `k ≥ 5`. -/
theorem coneCycleSq_edge_card (k : ℕ) (hk : 5 ≤ k) :
    (coneCycleSq k).edgeFinset.card = 3 * k := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (coneCycleSq k)
  have hdeg_none : (coneCycleSq k).degree none = k := by
    rw [SimpleGraph.degree]
    have hset : (coneCycleSq k).neighborFinset none =
        Finset.univ.map ⟨Option.some, Option.some_injective _⟩ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      cases y <;> simp [coneCycleSq]
    rw [hset, Finset.card_map, Finset.card_fin]
  have hdeg_some : ∀ i : Fin k, (coneCycleSq k).degree (some i) = 5 := by
    intro i
    rw [SimpleGraph.degree]
    set p1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    set p2 : Fin k := ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩
    set m1 : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
    set m2 : Fin k := ⟨(i.val + (k - 2)) % k, Nat.mod_lt _ (by omega)⟩
    have hnb : (coneCycleSq k).neighborFinset (some i) =
        {none, some p1, some p2, some m1, some m2} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | none => simp [coneCycleSq]
      | some j =>
        simp only [coneCycleSq, cycleSqAdj, Option.some.injEq, reduceCtorEq, false_or]
        have hi := i.isLt
        have hj := j.isLt
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · have hne' : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
            have hmod_ne0 : (j.val + k - i.val) % k ≠ 0 := by
              intro h0
              by_cases hji : i.val ≤ j.val
              · have : j.val + k - i.val = (j.val - i.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
            have hcases : (j.val + k - i.val) % k = 1 ∨ (j.val + k - i.val) % k = 2 := by omega
            rcases hcases with hc1 | hc2
            · left; apply Fin.ext; dsimp [p1]
              by_cases hji : i.val ≤ j.val
              · have : j.val + k - i.val = (j.val - i.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc1
                rw [show i.val + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
              · rw [Nat.mod_eq_of_lt (by omega)] at hc1
                have : i.val + 1 = j.val + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            · right; left; apply Fin.ext; dsimp [p2]
              by_cases hji : i.val ≤ j.val
              · have : j.val + k - i.val = (j.val - i.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc2
                rw [show i.val + 2 = j.val by omega, Nat.mod_eq_of_lt hj]
              · rw [Nat.mod_eq_of_lt (by omega)] at hc2
                have : i.val + 2 = j.val + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have hne' : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
            have hmod_ne0 : (i.val + k - j.val) % k ≠ 0 := by
              intro h0
              by_cases hij : j.val ≤ i.val
              · have : i.val + k - j.val = (i.val - j.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
            have hcases : (i.val + k - j.val) % k = 1 ∨ (i.val + k - j.val) % k = 2 := by omega
            rcases hcases with hc1 | hc2
            · right; right; left; apply Fin.ext; dsimp [m1]
              by_cases hij : j.val ≤ i.val
              · have : i.val + k - j.val = (i.val - j.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc1
                have : i.val + (k - 1) = j.val + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              · rw [Nat.mod_eq_of_lt (by omega)] at hc1
                have : i.val + (k - 1) = j.val := by omega
                rw [this, Nat.mod_eq_of_lt hj]
            · right; right; right; apply Fin.ext; dsimp [m2]
              by_cases hij : j.val ≤ i.val
              · have : i.val + k - j.val = (i.val - j.val) + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc2
                have : i.val + (k - 2) = j.val + k := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              · rw [Nat.mod_eq_of_lt (by omega)] at hc2
                have : i.val + (k - 2) = j.val := by omega
                rw [this, Nat.mod_eq_of_lt hj]
        · rintro (rfl | rfl | rfl | rfl)
          · exact cycleSqAdj_step1 k hk i
          · exact cycleSqAdj_step2 k hk i
          · have hstep := cycleSqAdj_step1 k hk m1
            have hback : (⟨(m1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
              apply Fin.ext; dsimp [m1]
              rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            rw [hback] at hstep
            exact ⟨hstep.1.symm, hstep.2.symm⟩
          · have hstep := cycleSqAdj_step2 k hk m2
            have hback : (⟨(m2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
              apply Fin.ext; dsimp [m2]
              rw [Nat.mod_add_mod, show i.val + (k - 2) + 2 = i.val + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            rw [hback] at hstep
            exact ⟨hstep.1.symm, hstep.2.symm⟩
    rw [hnb]
    have hp1p2 : p1 ≠ p2 := fun h => fin_shift_ne k hk i 1 2 (by omega) (by omega) (by omega) (congrArg Fin.val h)
    have hp1m1 : p1 ≠ m1 := fun h => fin_shift_ne k hk i 1 (k - 1) (by omega) (by omega) (by omega) (congrArg Fin.val h)
    have hp1m2 : p1 ≠ m2 := fun h => fin_shift_ne k hk i 1 (k - 2) (by omega) (by omega) (by omega) (congrArg Fin.val h)
    have hp2m1 : p2 ≠ m1 := fun h => fin_shift_ne k hk i 2 (k - 1) (by omega) (by omega) (by omega) (congrArg Fin.val h)
    have hp2m2 : p2 ≠ m2 := fun h => fin_shift_ne k hk i 2 (k - 2) (by omega) (by omega) (by omega) (congrArg Fin.val h)
    have hm1m2 : m1 ≠ m2 := fun h => fin_shift_ne k hk i (k - 1) (k - 2) (by omega) (by omega) (by omega) (congrArg Fin.val h)
    simp [hp1p2, hp1m1, hp1m2, hp2m1, hp2m2, hm1m2]
  have htot : ∑ v : Option (Fin k), (coneCycleSq k).degree v = 6 * k := by
    rw [Fintype.sum_option, hdeg_none]
    simp [hdeg_some]
    ring
  omega

/-- Helper: appending a vertex adjacent to the last element of a path preserves `IsPath`. -/
lemma isPath_append_singleton {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (x : V), IsPath G L →
      (∀ hne : L ≠ [], G.Adj (L.getLast hne) x) → IsPath G (L ++ [x])
  | [], _, _, _ => trivial
  | [a], x, _, hadj => ⟨by simpa using hadj (List.cons_ne_nil a []), trivial⟩
  | a :: b :: rest, x, hpath, hadj =>
    ⟨hpath.1, isPath_append_singleton (b :: rest) x hpath.2
      (fun hne => by simpa [List.getLast_cons hne] using hadj (List.cons_ne_nil a (b :: rest)))⟩

lemma map_reverse_cons_getLast {α β : Type*} (f : α → β) (a : α) (as : List α)
    (hne : ((a :: as).reverse.map f) ≠ []) :
    ((a :: as).reverse.map f).getLast hne = f a := by
  have heq : (a :: as).reverse.map f = as.reverse.map f ++ [f a] := by
    rw [List.reverse_cons, List.map_append, List.map_singleton]
  have h1 : ∀ (L : List β) (hL : L ≠ []), L = as.reverse.map f ++ [f a] → L.getLast hL = f a := by
    rintro _ _ rfl
    exact List.getLast_append_singleton _
  exact h1 _ hne heq

lemma flatten_map_map {α β : Type*} (f : α → β) (L : List (List α)) :
    (L.map (List.map f)).flatten = L.flatten.map f := by
  induction L with
  | nil => rfl
  | cons P rest ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

/-- Cyclic list of length `m` starting at `start` (mod `k`). -/
def cycList (k : ℕ) (hk : 0 < k) (start : ℕ) : ℕ → List (Fin k)
  | 0 => []
  | m + 1 => ⟨start % k, Nat.mod_lt _ hk⟩ :: cycList k hk (start + 1) m

lemma cycList_length (k : ℕ) (hk : 0 < k) (start m : ℕ) :
    (cycList k hk start m).length = m := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih => simp [cycList, ih]

lemma cycList_getElem (k : ℕ) (hk : 0 < k) (start : ℕ) :
    ∀ (m idx : ℕ) (h : idx < (cycList k hk start m).length),
      ((cycList k hk start m)[idx]).val = (start + idx) % k
  | 0, _, h => by simp [cycList] at h
  | m + 1, 0, _ => by simp [cycList]
  | m + 1, idx + 1, h => by
    simp only [cycList, List.getElem_cons_succ]
    rw [cycList_getElem k hk (start + 1) m idx (by simpa [cycList] using h)]
    congr 1; omega

lemma cycList_full_nodup_and_mem (k : ℕ) (hk : 0 < k) (start : ℕ) :
    (cycList k hk start k).Nodup ∧ ∀ x : Fin k, x ∈ cycList k hk start k := by
  have hnodup : (cycList k hk start k).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hval := congrArg Fin.val hij
    rw [cycList_getElem k hk start k i.val i.isLt, cycList_getElem k hk start k j.val j.isLt] at hval
    have hi : i.val < k := lt_of_lt_of_eq i.isLt (cycList_length k hk start k)
    have hj : j.val < k := lt_of_lt_of_eq j.isLt (cycList_length k hk start k)
    apply Fin.ext
    have h2 : i.val % k = j.val % k := Nat.ModEq.add_left_cancel' start hval
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  have hmem : ∀ x : Fin k, x ∈ cycList k hk start k := by
    intro x
    have hcard : (cycList k hk start k).toFinset.card = Fintype.card (Fin k) := by
      rw [List.toFinset_card_of_nodup hnodup, cycList_length, Fintype.card_fin]
    have heq : (cycList k hk start k).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ x)
  exact ⟨hnodup, hmem⟩

/-- Split a cyclic-step-1 list `xs` into `C_k^2`-paths separated by runs of `≥ 2` zeros. -/
def splitSqRuns (k : ℕ) (inS : Fin k → Bool) :
    ℕ → List (Fin k) → List (Fin k) → List (List (Fin k))
  | _, cur, [] => if cur.isEmpty then [] else [cur.reverse]
  | skip, cur, x :: xs =>
    if inS x then
      if skip ≤ 1 ∧ !cur.isEmpty then
        splitSqRuns k inS 0 (x :: cur) xs
      else
        (if cur.isEmpty then [] else [cur.reverse]) ++ splitSqRuns k inS 0 [x] xs
    else
      splitSqRuns k inS (skip + 1) cur xs

lemma splitSqRuns_valid {k : ℕ} (hk : 5 ≤ k) (inS : Fin k → Bool) :
    ∀ (m start skip : ℕ) (cur : List (Fin k)),
      (∀ (a : Fin k) (as : List (Fin k)), cur = a :: as → skip ≤ 1 →
        start % k = (a.val + skip + 1) % k) →
      IsPath (coneCycleSq k) (cur.reverse.map Option.some) →
      (∀ P ∈ splitSqRuns k inS skip cur (cycList k (by omega) start m),
        P ≠ [] ∧ IsPath (coneCycleSq k) (P.map Option.some)) ∧
      (splitSqRuns k inS skip cur (cycList k (by omega) start m)).flatten =
        cur.reverse ++ (cycList k (by omega) start m).filter (fun x => inS x) ∧
      2 * (splitSqRuns k inS skip cur (cycList k (by omega) start m)).length ≤
        (cycList k (by omega) start m).countP (fun x => !inS x) +
        (if cur.isEmpty then 2 else 2 + min skip 2) := by
  intro m
  induction m with
  | zero =>
    intro start skip cur _ hcur_path
    simp only [cycList, splitSqRuns, List.filter_nil, List.append_nil, List.countP_nil]
    cases cur with
    | nil => simp
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton]
      exact ⟨fun P hP => ⟨by rw [hP]; simp, by rw [hP]; exact hcur_path⟩, trivial, by omega⟩
  | succ m ih =>
    intro start skip cur hlink hcur_path
    set x : Fin k := ⟨start % k, Nat.mod_lt _ (by omega)⟩
    have hcyc : cycList k (by omega) start (m + 1) = x :: cycList k (by omega) (start + 1) m := rfl
    rw [hcyc]
    simp only [splitSqRuns]
    by_cases hx : inS x = true
    · simp only [hx, ↓reduceIte, List.filter_cons_of_pos, List.countP_cons, Bool.not_true,
        Bool.false_eq_true]
      cases cur with
      | nil =>
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte,
          List.nil_append, List.reverse_nil]
        have hlink' : ∀ (a' : Fin k) (as' : List (Fin k)), [x] = a' :: as' → 0 ≤ 1 →
            (start + 1) % k = (a'.val + 0 + 1) % k := by
          intro a' as' heq _; cases heq; dsimp [x]; rw [Nat.add_zero, Nat.mod_add_mod]
        obtain ⟨h1, h2, h3⟩ := ih (start + 1) 0 [x] hlink' trivial
        refine ⟨h1, by simpa using h2, ?_⟩
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.zero_le 2),
          add_zero] at h3
        omega
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.not_false, Bool.false_eq_true, and_true, ↓reduceIte]
        by_cases hsk : skip ≤ 1
        · simp only [hsk, ↓reduceIte]
          have hax : cycleSqAdj k a x := by
            have hdist := hlink a as rfl hsk
            have hx_eq : x = ⟨(a.val + skip + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by simpa [x] using hdist)
            rw [hx_eq]
            have hskip01 : skip = 0 ∨ skip = 1 := by omega
            rcases hskip01 with rfl | rfl
            · simpa using cycleSqAdj_step1 k hk a
            · simpa [Nat.add_assoc] using cycleSqAdj_step2 k hk a
          have hpath' : IsPath (coneCycleSq k) ((x :: a :: as).reverse.map Option.some) := by
            rw [List.reverse_cons, List.map_append, List.map_singleton]
            apply isPath_append_singleton _ _ hcur_path
            intro hne
            rw [map_reverse_cons_getLast Option.some a as hne]
            exact hax
          have hlink' : ∀ (a' : Fin k) (as' : List (Fin k)), x :: a :: as = a' :: as' → 0 ≤ 1 →
              (start + 1) % k = (a'.val + 0 + 1) % k := by
            intro a' as' heq _; cases heq; dsimp [x]; rw [Nat.add_zero, Nat.mod_add_mod]
          obtain ⟨h1, h2, h3⟩ := ih (start + 1) 0 (x :: a :: as) hlink' hpath'
          refine ⟨h1, ?_, ?_⟩
          · rw [h2]; simp [List.reverse_cons, List.append_assoc]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.zero_le 2),
              add_zero] at h3
            omega
        · simp only [hsk, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
            List.flatten_cons, List.length_cons]
          have hlink' : ∀ (a' : Fin k) (as' : List (Fin k)), [x] = a' :: as' → 0 ≤ 1 →
              (start + 1) % k = (a'.val + 0 + 1) % k := by
            intro a' as' heq _; cases heq; dsimp [x]; rw [Nat.add_zero, Nat.mod_add_mod]
          obtain ⟨h1, h2, h3⟩ := ih (start + 1) 0 [x] hlink' trivial
          refine ⟨?_, ?_, ?_⟩
          · rintro P (rfl | hP)
            · exact ⟨by simp, hcur_path⟩
            · exact h1 P hP
          · rw [h2]; simp [List.append_assoc]
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.zero_le 2),
              add_zero] at h3
            have : min skip 2 = 2 := Nat.min_eq_right (by omega)
            omega
    · have hx_f : inS x = false := Bool.eq_false_iff.mpr hx
      simp only [hx_f, Bool.false_eq_true, ↓reduceIte, List.countP_cons, Bool.not_false]
      rw [List.filter_cons_of_neg (by simp [hx_f])]
      have hlink' : ∀ (a' : Fin k) (as' : List (Fin k)), cur = a' :: as' → skip + 1 ≤ 1 →
          (start + 1) % k = (a'.val + (skip + 1) + 1) % k := by
        intro a' as' heq hle1
        have hsk0 : skip = 0 := by omega
        have h0 := hlink a' as' heq (by omega)
        rw [hsk0] at h0 ⊢
        have hmod : (start + 1) % k = (start % k + 1) % k := by rw [Nat.mod_add_mod]
        rw [hmod, h0, Nat.mod_add_mod]
      obtain ⟨h1, h2, h3⟩ := ih (start + 1) (skip + 1) cur hlink' hcur_path
      refine ⟨h1, h2, ?_⟩
      cases cur with
      | nil => simp only [List.isEmpty_nil, ↓reduceIte] at h3 ⊢; omega
      | cons a as => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h3 ⊢; omega

lemma cycList_append (k : ℕ) (hk : 0 < k) (start a b : ℕ) :
    cycList k hk start (a + b) = cycList k hk start a ++ cycList k hk (start + a) b := by
  induction a generalizing start with
  | zero => simp [cycList]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]
    simp only [cycList, List.cons_append]
    congr 1
    rw [ih (start + 1)]
    congr 2; omega

/-- Helper: flattening a nodup list of lists implies each list is nodup and pairwise disjoint. -/
lemma nodup_and_pairwise_of_flatten_nodup {α : Type*} :
    ∀ (L : List (List α)), L.flatten.Nodup →
      (∀ P ∈ L, P.Nodup) ∧ L.Pairwise (fun P Q => ∀ x ∈ P, x ∉ Q)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | P :: rest, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨hPnd, hrest_nd, hdisj⟩ := hnd
    obtain ⟨h1, h2⟩ := nodup_and_pairwise_of_flatten_nodup rest hrest_nd
    refine ⟨?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hPnd
      · exact h1 Q hQ'
    · rw [List.pairwise_cons]
      refine ⟨?_, h2⟩
      intro Q hQ x hxP hxQ
      exact hdisj x hxP x (List.mem_flatten.mpr ⟨Q, hQ, hxQ⟩) rfl

/-- Main unconditional theorem for Family 1: `K_1 ∨ C_k^2` is perfectly pebblable for all `k ≥ 5`,
with `|V| = k + 1` and `|E| = 3k = 3(|V| - 1)`. -/
theorem coneCycleSq_perfectly_pebblable (k : ℕ) (hk : 5 ≤ k) :
    IsPerfectlyPebblable (coneCycleSq k) := by
  apply universal_hub_perfectly_pebblable (coneCycleSq k) none
  · intro u hu; cases u with | none => exact absurd rfl hu | some _ => trivial
  · simp; omega
  · intro u hu
    cases u with
    | none => exact absurd rfl hu
    | some i =>
      exact ⟨some ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩, Option.some_ne_none _,
        cycleSqAdj_step1 k hk i⟩
  · -- Hamiltonian cycle on rim = cycList k _ 0 k mapped by Option.some
    refine ⟨(cycList k (by omega) 0 k).map Option.some, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((cycList_full_nodup_and_mem k (by omega) 0).1).map (Option.some_injective _)
    · have hpath_cyc : ∀ (m start : ℕ), IsPath (coneCycleSq k) ((cycList k (by omega) start m).map Option.some) := by
        intro m
        induction m with
        | zero => intro _; trivial
        | succ m ih =>
          intro start
          cases m with
          | zero => trivial
          | succ m' =>
            simp only [cycList, List.map_cons, IsPath]
            refine ⟨?_, ih (start + 1)⟩
            have h := cycleSqAdj_step1 k hk ⟨start % k, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨((start % k) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(start + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [Nat.mod_add_mod])
            rw [heq] at h
            exact h
      exact hpath_cyc k 0
    · intro hne
      have hlast : ((cycList k (by omega) 0 k).map Option.some).getLast hne =
          some ⟨k - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp only [List.getElem_map]
        congr 1
        apply Fin.ext
        rw [cycList_getElem k (by omega) 0 k _ _]
        simp only [List.length_map, cycList_length, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hhead : ((cycList k (by omega) 0 k).map Option.some).head hne = some ⟨0, by omega⟩ := by
        rw [List.head_eq_getElem]
        simp only [List.getElem_map]
        congr 1
        apply Fin.ext
        rw [cycList_getElem k (by omega) 0 k 0 _]
        simp
      rw [hlast, hhead]
      have h := cycleSqAdj_step1 k hk ⟨k - 1, by omega⟩
      have heq : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [show k - 1 + 1 = k by omega])
      rw [heq] at h
      exact h
    · intro w hw
      cases w with
      | none => exact absurd rfl hw
      | some i => exact List.mem_map_of_mem ((cycList_full_nodup_and_mem k (by omega) 0).2 i)
    · simp
  · -- Path cover for any nonempty S ⊆ Fin k
    intro S hnone_not hSne
    set inS : Fin k → Bool := fun i => decide (some i ∈ S)
    have hZ_count : ∀ start : ℕ,
        (cycList k (by omega) start k).countP (fun x => !inS x) =
          Fintype.card (Option (Fin k)) - 1 - S.card := by
      intro start
      have hnd := (cycList_full_nodup_and_mem k (by omega) start).1
      have hmem := (cycList_full_nodup_and_mem k (by omega) start).2
      rw [List.countP_eq_length_filter]
      have hfilt_nd : ((cycList k (by omega) start k).filter (fun x => !inS x)).Nodup := hnd.filter _
      rw [← List.toFinset_card_of_nodup hfilt_nd]
      set S_fin : Finset (Fin k) := Finset.univ.filter (fun i => some i ∈ S)
      have hS_card : S_fin.card = S.card := by
        have hbij : S = S_fin.map ⟨Option.some, Option.some_injective _⟩ := by
          ext x
          cases x with
          | none => simp [hnone_not]
          | some i => simp [S_fin]
        rw [hbij, Finset.card_map]
      have hcompl : ((cycList k (by omega) start k).filter (fun x => !inS x)).toFinset =
          Finset.univ \ S_fin := by
        ext i
        simp [List.mem_toFinset, hmem i, inS, S_fin]
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hS_card, coneCycleSq_card]
      omega
    by_cases hgap : ∃ i₀ : Fin k, inS i₀ = false ∧
        inS ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = false
    · obtain ⟨i₀, hi0, hi1⟩ := hgap
      set start : ℕ := i₀.val + 2
      set rawPaths := splitSqRuns k inS 0 [] (cycList k (by omega) start (k - 2))
      set paths := rawPaths.map (fun P => P.map Option.some)
      have hsplit_cyc : cycList k (by omega) start k =
          cycList k (by omega) start (k - 2) ++ cycList k (by omega) (start + (k - 2)) 2 := by
        have h1 : cycList k (by omega) start k = cycList k (by omega) start ((k - 2) + 2) := by
          congr 1; omega
        rw [h1, cycList_append]
      have hlast2 : ∀ y ∈ cycList k (by omega) (start + (k - 2)) 2, inS y = false := by
        intro y hy
        simp only [cycList, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · have heq : (⟨(start + (k - 2)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ := by
            apply Fin.ext; dsimp [start]
            have : i₀.val + 2 + (k - 2) = i₀.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
          rw [heq]; exact hi0
        · have heq : (⟨(start + (k - 2) + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(i₀.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp [start]
            have : i₀.val + 2 + (k - 2) + 1 = (i₀.val + 1) + k := by omega
            rw [this, Nat.add_mod_right]
          rw [heq]; exact hi1
      obtain ⟨hval, hflat, hlen⟩ := splitSqRuns_valid hk inS (k - 2) start 0 []
        (fun _ _ h => by cases h) trivial
      simp only [List.reverse_nil, List.nil_append, List.isEmpty_nil, ↓reduceIte] at hflat hlen
      have hflat_full : rawPaths.flatten = (cycList k (by omega) start k).filter (fun x => inS x) := by
        rw [hflat, hsplit_cyc, List.filter_append]
        have hfilt0 : (cycList k (by omega) (start + (k - 2)) 2).filter (fun x => inS x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp [hlast2 y hy]
        rw [hfilt0, List.append_nil]
      have hflat_nd : paths.flatten.Nodup := by
        have hraw_nd : rawPaths.flatten.Nodup := by
          rw [hflat_full]
          exact ((cycList_full_nodup_and_mem k (by omega) start).1).filter _
        rw [show paths.flatten = rawPaths.flatten.map Option.some from flatten_map_map Option.some rawPaths]
        exact hraw_nd.map (Option.some_injective _)
      obtain ⟨hp_nd, hp_pair⟩ := nodup_and_pairwise_of_flatten_nodup paths hflat_nd
      have hzeros_split : (cycList k (by omega) start (k - 2)).countP (fun x => !inS x) + 2 =
          (cycList k (by omega) start k).countP (fun x => !inS x) := by
        rw [hsplit_cyc, List.countP_append]
        have hc2 : (cycList k (by omega) (start + (k - 2)) 2).countP (fun x => !inS x) = 2 := by
          rw [List.countP_eq_length.mpr (fun y hy => by simp [hlast2 y hy]), cycList_length]
        omega
      refine ⟨paths, ?_, hp_pair, ?_, ?_⟩
      · intro P hP
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
        obtain ⟨hQne, hQpath⟩ := hval Q hQ
        refine ⟨by simpa using hQne, hp_nd (Q.map Option.some) hP, hQpath, by simp⟩
      · intro x
        cases x with
        | none =>
          constructor
          · intro h; exact absurd h hnone_not
          · rintro ⟨P, hP, hxP⟩
            obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hP
            simp at hxP
        | some i =>
          have hmem_flat : some i ∈ paths.flatten ↔ ∃ P ∈ paths, some i ∈ P := List.mem_flatten
          rw [← hmem_flat,
            show paths.flatten = rawPaths.flatten.map Option.some from flatten_map_map Option.some rawPaths,
            List.mem_map_of_injective (Option.some_injective _), hflat_full, List.mem_filter]
          simp [inS, (cycList_full_nodup_and_mem k (by omega) start).2 i]
      · have hlen' : 2 * paths.length ≤ Fintype.card (Option (Fin k)) - 1 - S.card := by
          have : paths.length = rawPaths.length := List.length_map _
          rw [this]
          have hlen_raw : 2 * rawPaths.length ≤
              (cycList k (by omega) start (k - 2)).countP (fun x => !inS x) + 2 := hlen
          have hz := hZ_count start
          omega
        have : paths.length ≤ ((Fintype.card (Option (Fin k)) - 1 - S.card) + 1) / 2 := by omega
        exact le_trans this (le_max_right _ _)
    · push Not at hgap
      set P_raw := (cycList k (by omega) 0 k).filter (fun x => inS x)
      set P := P_raw.map Option.some
      have hPne : P ≠ [] := by
        obtain ⟨x, hxS⟩ := hSne
        cases x with
        | none => exact absurd hxS hnone_not
        | some i =>
          have hi_in : i ∈ P_raw := List.mem_filter.mpr
            ⟨(cycList_full_nodup_and_mem k (by omega) 0).2 i, by simp [inS, hxS]⟩
          exact List.ne_nil_of_mem (List.mem_map_of_mem hi_in)
      have hPnd : P.Nodup :=
        (((cycList_full_nodup_and_mem k (by omega) 0).1).filter _).map (Option.some_injective _)
      have hPpath : IsPath (coneCycleSq k) P := by
        have hfilt_path : ∀ (m start : ℕ),
            (∀ (a : ℕ), a + 1 < m →
              inS ⟨(start + a) % k, Nat.mod_lt _ (by omega)⟩ = true ∨
              inS ⟨(start + a + 1) % k, Nat.mod_lt _ (by omega)⟩ = true) →
            IsPath (coneCycleSq k) (((cycList k (by omega) start m).filter (fun x => inS x)).map Option.some) := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ih =>
            intro start hno2
            cases m with
            | zero => simp [cycList, IsPath]
            | succ m1 =>
              set x0 : Fin k := ⟨start % k, Nat.mod_lt _ (by omega)⟩
              have hcyc1 : cycList k (by omega) start (m1 + 1) = x0 :: cycList k (by omega) (start + 1) m1 := rfl
              rw [hcyc1]
              by_cases hx0 : inS x0 = true
              · rw [List.filter_cons_of_pos hx0, List.map_cons]
                cases m1 with
                | zero => simp [cycList, IsPath]
                | succ m2 =>
                  set x1 : Fin k := ⟨(start + 1) % k, Nat.mod_lt _ (by omega)⟩
                  have hcyc2 : cycList k (by omega) (start + 1) (m2 + 1) =
                      x1 :: cycList k (by omega) (start + 2) m2 := rfl
                  rw [hcyc2]
                  by_cases hx1 : inS x1 = true
                  · rw [List.filter_cons_of_pos hx1, List.map_cons]
                    refine ⟨?_, ?_⟩
                    · have h := cycleSqAdj_step1 k hk x0
                      have heq : (⟨(x0.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x1 :=
                        Fin.ext (by dsimp [x0, x1]; rw [Nat.mod_add_mod])
                      rw [heq] at h; exact h
                    · rw [← List.map_cons, ← List.filter_cons_of_pos hx1, ← hcyc2]
                      exact ih (m2 + 1) (by omega) (start + 1) (fun a ha => by
                        have h := hno2 (a + 1) (by omega)
                        rwa [show start + (a + 1) = start + 1 + a by omega] at h)
                  · have hx1f : inS x1 = false := Bool.eq_false_iff.mpr hx1
                    rw [List.filter_cons_of_neg (by simp [hx1f])]
                    cases m2 with
                    | zero => simp [cycList, IsPath]
                    | succ m3 =>
                      set x2 : Fin k := ⟨(start + 2) % k, Nat.mod_lt _ (by omega)⟩
                      have hcyc3 : cycList k (by omega) (start + 2) (m3 + 1) =
                          x2 :: cycList k (by omega) (start + 3) m3 := rfl
                      rw [hcyc3]
                      have hx2 : inS x2 = true := by
                        have h12 := hno2 1 (by omega)
                        rcases h12 with h1 | h2
                        · exact absurd (by simpa [x1] using h1) hx1
                        · simpa [x2, Nat.add_assoc] using h2
                      rw [List.filter_cons_of_pos hx2, List.map_cons]
                      refine ⟨?_, ?_⟩
                      · have h := cycleSqAdj_step2 k hk x0
                        have heq : (⟨(x0.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = x2 :=
                          Fin.ext (by dsimp [x0, x2]; rw [Nat.mod_add_mod])
                        rw [heq] at h; exact h
                      · rw [← List.map_cons, ← List.filter_cons_of_pos hx2, ← hcyc3]
                        exact ih (m3 + 1) (by omega) (start + 2) (fun a ha => by
                          have h := hno2 (a + 2) (by omega)
                          rwa [show start + (a + 2) = start + 2 + a by omega] at h)
              · rw [List.filter_cons_of_neg (by simp [Bool.eq_false_iff.mpr hx0])]
                exact ih m1 (by omega) (start + 1) (fun a ha => by
                  have h := hno2 (a + 1) (by omega)
                  rwa [show start + (a + 1) = start + 1 + a by omega] at h)
        apply hfilt_path k 0
        intro a ha
        have hi := hgap ⟨a, by omega⟩
        by_cases h1 : inS ⟨(0 + a) % k, Nat.mod_lt _ (by omega)⟩ = true
        · exact Or.inl h1
        · right
          have h1f : inS ⟨a, by omega⟩ = false := by
            have heq : (⟨(0 + a) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨a, by omega⟩ :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : a < k)])
            rw [heq] at h1
            exact Bool.eq_false_iff.mpr h1
          have h2ne := hi h1f
          have h2t : inS ⟨(a + 1) % k, Nat.mod_lt _ (by omega)⟩ = true := by
            cases h : inS ⟨(a + 1) % k, Nat.mod_lt _ (by omega)⟩
            · exact absurd h h2ne
            · rfl
          simpa using h2t
      refine ⟨[P], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact ⟨hPne, hPnd, hPpath, by simp [P]⟩
      · intro x
        cases x with
        | none => simp [hnone_not, P]
        | some i =>
          simp only [List.mem_singleton, exists_eq_left, P, P_raw,
            List.mem_map_of_injective (Option.some_injective _), List.mem_filter]
          simp [inS, (cycList_full_nodup_and_mem k (by omega) 0).2 i]
      · simp

/-! ### Family 2: Unconditional Proof of Csernák–Soukup's Theorem 6.13 (`W_k`, `k ≥ 3`) -/

/-- Vertex type of Csernák–Soukup's block-wheel `W_k` (`k ≥ 3`):
`none` is one distinguished hub vertex `v_* ∈ B_*`, `some (Sum.inl a)` (`a : Fin 4`) are
the remaining 4 vertices of `B_*`, and `some (Sum.inr (i, b))` (`i : Fin k, b : Fin 5`)
are the `k` rim cliques `B_0, ..., B_{k-1}` of size 5. -/
abbrev BlockWheelV (k : ℕ) := Option (Fin 4 ⊕ (Fin k × Fin 5))

/-- Adjacency of rim blocks `i, j ∈ Fin k` in `W_k`: same block or cyclic distance 1. -/
def rimBlockAdj (k : ℕ) (i j : Fin k) : Prop :=
  i = j ∨ (j.val + k - i.val) % k = 1 ∨ (i.val + k - j.val) % k = 1

instance (k : ℕ) : DecidableRel (rimBlockAdj k) := by
  intro i j; unfold rimBlockAdj; infer_instance

/-- Csernák–Soukup's block-wheel graph `W_k` (`|V| = 5(k + 1)`, `|E| = 60k + 10` for `k ≥ 3`). -/
def blockWheel (k : ℕ) : SimpleGraph (BlockWheelV k) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some (Sum.inl a), some (Sum.inl b) => a ≠ b
    | some (Sum.inl _), some (Sum.inr _) => True
    | some (Sum.inr _), some (Sum.inl _) => True
    | some (Sum.inr p), some (Sum.inr q) => p ≠ q ∧ rimBlockAdj k p.1 q.1
  symm := ⟨by
    intro x y h
    rcases x with _ | (a | p) <;> rcases y with _ | (b | q) <;>
      simp_all [rimBlockAdj, eq_comm, or_comm]⟩
  loopless := ⟨by
    intro x h
    rcases x with _ | (a | p) <;> simp_all⟩

instance (k : ℕ) : DecidableRel (blockWheel k).Adj := by
  intro x y
  rcases x with _ | (a | p) <;> rcases y with _ | (b | q) <;> dsimp [blockWheel] <;> infer_instance

theorem blockWheel_card (k : ℕ) : Fintype.card (BlockWheelV k) = 5 * (k + 1) := by
  simp [BlockWheelV]; ring

lemma rimBlockAdj_step1 (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    rimBlockAdj k i ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  right; left
  have hi := i.isLt
  dsimp only
  by_cases h1 : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h1]
    have : i.val + 1 + k - i.val = 1 + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have : i.val + 1 = k := by omega
    rw [this, Nat.mod_self]
    have : 0 + k - i.val = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

/-- Exact edge count of `W_k`: `|E(W_k)| = 60k + 10` for every `k ≥ 3`. -/
theorem blockWheel_edge_card (k : ℕ) (hk : 3 ≤ k) :
    (blockWheel k).edgeFinset.card = 60 * k + 10 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (blockWheel k)
  have hdeg_none : (blockWheel k).degree none = 5 * k + 4 := by
    rw [SimpleGraph.degree]
    have hset : (blockWheel k).neighborFinset none = Finset.univ.erase none := by
      ext y; rw [SimpleGraph.mem_neighborFinset]; cases y <;> simp [blockWheel]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, blockWheel_card]
    omega
  have hdeg_inl : ∀ a : Fin 4, (blockWheel k).degree (some (Sum.inl a)) = 5 * k + 4 := by
    intro a
    rw [SimpleGraph.degree]
    have hset : (blockWheel k).neighborFinset (some (Sum.inl a)) =
        Finset.univ.erase (some (Sum.inl a)) := by
      ext y; rw [SimpleGraph.mem_neighborFinset]; rcases y with _ | (b | q) <;> simp [blockWheel, ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, blockWheel_card]
    omega
  have hdeg_inr : ∀ p : Fin k × Fin 5, (blockWheel k).degree (some (Sum.inr p)) = 19 := by
    intro ⟨i, b⟩
    rw [SimpleGraph.degree]
    set p1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    set m1 : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
    have hi := i.isLt
    have hshift : ∀ a c : ℕ, a < k → c < k → a ≠ c → (i.val + a) % k ≠ (i.val + c) % k := by
      intro a c ha hc hac heq
      have h2 : a % k = c % k := Nat.ModEq.add_left_cancel' i.val heq
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h2
      exact hac h2
    have hip1 : i ≠ p1 := fun h => hshift 0 1 (by omega) (by omega) (by omega)
      (by simpa [p1, Nat.mod_eq_of_lt hi] using congrArg Fin.val h)
    have him1 : i ≠ m1 := fun h => hshift 0 (k - 1) (by omega) (by omega) (by omega)
      (by simpa [m1, Nat.mod_eq_of_lt hi] using congrArg Fin.val h)
    have hp1m1 : p1 ≠ m1 := fun h => hshift 1 (k - 1) (by omega) (by omega) (by omega)
      (congrArg Fin.val h)
    have hrim_iff : ∀ j : Fin k, rimBlockAdj k i j ↔ j ∈ ({i, p1, m1} : Finset (Fin k)) := by
      intro j
      simp only [rimBlockAdj, Finset.mem_insert, Finset.mem_singleton]
      have hj := j.isLt
      constructor
      · rintro (rfl | h1 | h2)
        · exact Or.inl rfl
        · right; left; apply Fin.ext; dsimp [p1]
          by_cases hji : i.val ≤ j.val
          · have : j.val + k - i.val = (j.val - i.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
            rw [show i.val + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
          · rw [Nat.mod_eq_of_lt (by omega)] at h1
            have : i.val + 1 = j.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · right; right; apply Fin.ext; dsimp [m1]
          by_cases hij : j.val ≤ i.val
          · have : i.val + k - j.val = (i.val - j.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
            have : i.val + (k - 1) = j.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · rw [Nat.mod_eq_of_lt (by omega)] at h2
            have : i.val + (k - 1) = j.val := by omega
            rw [this, Nat.mod_eq_of_lt hj]
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact rimBlockAdj_step1 k hk i
        · have hstep := rimBlockAdj_step1 k hk m1
          have hback : (⟨(m1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
            apply Fin.ext; dsimp [m1]
            rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          rw [hback] at hstep
          rcases hstep with heq | h1 | h2
          · exact Or.inl heq.symm
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h2)
    set A : Finset (BlockWheelV k) := {none}
    set B : Finset (BlockWheelV k) := Finset.univ.map ⟨fun a => some (Sum.inl a), by intro _ _ h; cases h; rfl⟩
    set C : Finset (BlockWheelV k) :=
      ((({i, p1, m1} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin 5))).erase (i, b)).map
        ⟨fun q => some (Sum.inr q), by intro _ _ h; cases h; rfl⟩
    have hnb : (blockWheel k).neighborFinset (some (Sum.inr (i, b))) = (A ∪ B) ∪ C := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_union, A, B, C, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
        true_and, Finset.mem_erase, Finset.mem_product]
      rcases y with _ | (a | ⟨j, b'⟩)
      · simp [blockWheel]
      · simp only [blockWheel, reduceCtorEq, false_or, true_iff]
        left; exact ⟨a, rfl⟩
      · simp only [blockWheel, hrim_iff, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          false_or]
        constructor
        · rintro ⟨h1, h2⟩
          right; exact ⟨(j, b'), ⟨fun heq => h1 heq.symm, h2, trivial⟩, rfl⟩
        · rintro (⟨_, ha⟩ | ⟨⟨a, b1⟩, ⟨h1, h2, _⟩, heq⟩)
          · cases ha
          · cases heq; exact ⟨fun h => h1 h.symm, h2⟩
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro y hyA hyB
      simp only [A, Finset.mem_singleton] at hyA; subst hyA
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and] at hyB
      obtain ⟨_, h⟩ := hyB; cases h
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]; intro y hyAB hyC
      simp only [C, Finset.mem_map] at hyC
      obtain ⟨q, _, rfl⟩ := hyC
      simp only [Finset.mem_union, A, B, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
        true_and] at hyAB
      rcases hyAB with h | ⟨_, h⟩ <;> cases h
    rw [hnb, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
    have hcA : A.card = 1 := Finset.card_singleton _
    have hcB : B.card = 4 := by simp [B]
    have hcC : C.card = 14 := by
      simp only [C, Finset.card_map]
      have hmem_ib : (i, b) ∈ ({i, p1, m1} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin 5)) := by
        simp
      rw [Finset.card_erase_of_mem hmem_ib, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have h3 : ({i, p1, m1} : Finset (Fin k)).card = 3 := by simp [hip1, him1, hp1m1]
      rw [h3]
    omega
  have htot : ∑ v : BlockWheelV k, (blockWheel k).degree v = 120 * k + 20 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, hdeg_none]
    simp [hdeg_inl, hdeg_inr]
    ring
  omega

/-- Helper: concatenating two paths where every vertex of the first is adjacent to every vertex
of the second preserves `IsPath`. -/
lemma isPath_append_of_all_adj {V : Type*} {G : SimpleGraph V} :
    ∀ (A B : List V), IsPath G A → IsPath G B → (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) → IsPath G (A ++ B)
  | [], _, _, hB, _ => hB
  | [_a], [], _, _, _ => trivial
  | [a], b :: _bs, _, hB, hadj => ⟨hadj a List.mem_cons_self b List.mem_cons_self, hB⟩
  | a :: c :: rest, B, hA, hB, hadj =>
    ⟨hA.1, isPath_append_of_all_adj (c :: rest) B hA.2 hB
      (fun x hx y hy => hadj x (List.mem_cons_of_mem a hx) y hy)⟩

/-- Rim-block adjacency graph on `Fin k`. -/
def rimBlockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ rimBlockAdj k i j
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Splitting a list of rim blocks into contiguous runs of non-empty blocks. -/
def splitBlockRuns {k : ℕ} (hasElem : Fin k → Bool) :
    List (Fin k) → List (Fin k) → List (List (Fin k))
  | cur, [] => if cur.isEmpty then [] else [cur.reverse]
  | cur, i :: rest =>
    if hasElem i then
      splitBlockRuns hasElem (i :: cur) rest
    else
      (if cur.isEmpty then [] else [cur.reverse]) ++ splitBlockRuns hasElem [] rest

lemma splitBlockRuns_props {k : ℕ} (hk : 3 ≤ k) (hasElem : Fin k → Bool) :
    ∀ (m start : ℕ) (cur : List (Fin k)),
      (∀ (a : Fin k) (as : List (Fin k)), cur = a :: as →
        start % k = (a.val + 1) % k) →
      IsPath (rimBlockGraph k) cur.reverse →
      (∀ P ∈ splitBlockRuns hasElem cur (cycList k (by omega) start m),
        P ≠ [] ∧ IsPath (rimBlockGraph k) P) ∧
      (splitBlockRuns hasElem cur (cycList k (by omega) start m)).flatten =
        cur.reverse ++ (cycList k (by omega) start m).filter (fun i => hasElem i) ∧
      (splitBlockRuns hasElem cur (cycList k (by omega) start m)).length ≤
        (cycList k (by omega) start m).countP (fun i => !hasElem i) + 1 := by
  intro m
  induction m with
  | zero =>
    intro start cur _ hcur_path
    simp only [cycList, splitBlockRuns, List.filter_nil, List.append_nil, List.countP_nil]
    cases cur with
    | nil => simp
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton]
      exact ⟨fun P hP => ⟨by rw [hP]; simp, by rw [hP]; exact hcur_path⟩, trivial, by omega⟩
  | succ m ih =>
    intro start cur hlink hcur_path
    set x : Fin k := ⟨start % k, Nat.mod_lt _ (by omega)⟩
    have hcyc : cycList k (by omega) start (m + 1) = x :: cycList k (by omega) (start + 1) m := rfl
    rw [hcyc]
    simp only [splitBlockRuns]
    by_cases hx : hasElem x = true
    · simp only [hx, ↓reduceIte, List.filter_cons_of_pos, List.countP_cons, Bool.not_true,
        Bool.false_eq_true]
      have hlink' : ∀ (a' : Fin k) (as' : List (Fin k)), x :: cur = a' :: as' →
          (start + 1) % k = (a'.val + 1) % k := by
        intro a' as' heq; cases heq; dsimp [x]; rw [Nat.mod_add_mod]
      have hcur_path' : IsPath (rimBlockGraph k) (x :: cur).reverse := by
        rw [List.reverse_cons]
        apply isPath_append_singleton _ _ hcur_path
        intro hne
        cases cur with
        | nil => simp at hne
        | cons a as =>
          have hlast : (a :: as).reverse.getLast hne = a := by simp
          rw [hlast]
          have hstep := hlink a as rfl
          have hx_eq : x = ⟨(a.val + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simpa [x] using hstep)
          rw [hx_eq]
          refine ⟨?_, rimBlockAdj_step1 k hk a⟩
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          have ha := a.isLt
          by_cases ha1 : a.val + 1 < k
          · rw [Nat.mod_eq_of_lt ha1] at hv; omega
          · rw [show a.val + 1 = k by omega, Nat.mod_self] at hv; omega
      obtain ⟨h1, h2, h3⟩ := ih (start + 1) (x :: cur) hlink' hcur_path'
      refine ⟨h1, ?_, by omega⟩
      rw [h2]; simp [List.reverse_cons, List.append_assoc]
    · have hxf : hasElem x = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.countP_cons, Bool.not_false]
      rw [List.filter_cons_of_neg (by simp [hxf])]
      obtain ⟨h1, h2, h3⟩ := ih (start + 1) [] (fun _ _ h => by cases h) trivial
      cases cur with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append, List.reverse_nil] at h1 h2 h3 ⊢
        exact ⟨h1, h2, by omega⟩
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons, List.flatten_cons, List.length_cons] at h1 h2 h3 ⊢
        refine ⟨?_, ?_, by omega⟩
        · rintro P (rfl | hP)
          · exact ⟨by simp, hcur_path⟩
          · exact h1 P hP
        · rw [h2]; simp [List.reverse_nil]

/-- Vertices of rim block `i` belonging to `S`. -/
def rimBlockVerts {k : ℕ} (S : Finset (BlockWheelV k)) (i : Fin k) : List (BlockWheelV k) :=
  ((List.finRange 5).filter (fun b => decide (some (Sum.inr (i, b)) ∈ S))).map
    (fun b => some (Sum.inr (i, b)))

/-- Expand a list of rim blocks into a single vertex list in `blockWheel k`. -/
def expandRimRun {k : ℕ} (S : Finset (BlockWheelV k)) (run : List (Fin k)) :
    List (BlockWheelV k) :=
  (run.map (rimBlockVerts S)).flatten

lemma rimBlockVerts_isPath {k : ℕ} (S : Finset (BlockWheelV k)) (i : Fin k) :
    IsPath (blockWheel k) (rimBlockVerts S i) := by
  have hnd : ((List.finRange 5).filter (fun b => decide (some (Sum.inr (i, b)) ∈ S))).Nodup :=
    (List.nodup_finRange 5).filter _
  have hgen : ∀ (bs : List (Fin 5)), bs.Nodup →
      IsPath (blockWheel k) (bs.map (fun b => some (Sum.inr (i, b)))) := by
    intro bs
    induction bs with
    | nil => intro _; trivial
    | cons b bs' ih =>
      intro h
      cases bs' with
      | nil => trivial
      | cons b2 rest =>
        refine ⟨?_, ih (List.nodup_cons.mp h).2⟩
        have hne : b ≠ b2 := fun heq => (List.nodup_cons.mp h).1 (heq ▸ List.mem_cons_self)
        exact ⟨fun heq => hne (congrArg Prod.snd heq), Or.inl rfl⟩
  exact hgen _ hnd

lemma expandRimRun_isPath {k : ℕ} (S : Finset (BlockWheelV k)) :
    ∀ (run : List (Fin k)),
      IsPath (rimBlockGraph k) run →
      (∀ i ∈ run, rimBlockVerts S i ≠ []) →
      IsPath (blockWheel k) (expandRimRun S run)
  | [], _, _ => trivial
  | [i], _, _ => by
    simpa [expandRimRun] using rimBlockVerts_isPath S i
  | i :: j :: rest, hpath, hne => by
    have hadj_ij : (rimBlockGraph k).Adj i j := hpath.1
    have hrest : IsPath (blockWheel k) (expandRimRun S (j :: rest)) :=
      expandRimRun_isPath S (j :: rest) hpath.2 (fun r hr => hne r (List.mem_cons_of_mem i hr))
    have hA : IsPath (blockWheel k) (rimBlockVerts S i) := rimBlockVerts_isPath S i
    have hB_ne : rimBlockVerts S j ≠ [] := hne j (List.mem_cons_of_mem i List.mem_cons_self)
    have hhead_in_j : ∀ (y : BlockWheelV k) (ys : List (BlockWheelV k)),
        expandRimRun S (j :: rest) = y :: ys → y ∈ rimBlockVerts S j := by
      intro y ys heq
      simp only [expandRimRun, List.map_cons, List.flatten_cons] at heq
      cases hjb : rimBlockVerts S j with
      | nil => exact absurd hjb hB_ne
      | cons b0 bs0 =>
        rw [hjb, List.cons_append] at heq
        cases heq
        exact List.mem_cons_self
    have happ_head : ∀ (A B : List (BlockWheelV k)),
        IsPath (blockWheel k) A → IsPath (blockWheel k) B →
        (∀ (a : BlockWheelV k) (y : BlockWheelV k) (ys : List (BlockWheelV k)),
          a ∈ A → B = y :: ys → (blockWheel k).Adj a y) →
        IsPath (blockWheel k) (A ++ B) := by
      intro A
      induction A with
      | nil => intro B _ hB _; exact hB
      | cons a as ih =>
        intro B hA' hB' hlink
        cases as with
        | nil =>
          cases B with
          | nil => trivial
          | cons y ys => exact ⟨hlink a y ys List.mem_cons_self rfl, hB'⟩
        | cons a2 as2 =>
          exact ⟨hA'.1, ih B hA'.2 hB' (fun x y ys hx hB => hlink x y ys (List.mem_cons_of_mem a hx) hB)⟩
    simp only [expandRimRun, List.map_cons, List.flatten_cons]
    apply happ_head (rimBlockVerts S i) (expandRimRun S (j :: rest)) hA hrest
    intro a y ys ha hB_eq
    have hyj := hhead_in_j y ys hB_eq
    simp only [rimBlockVerts, List.mem_map, List.mem_filter] at ha hyj
    obtain ⟨ba, _, rfl⟩ := ha
    obtain ⟨by_, _, rfl⟩ := hyj
    exact ⟨fun h => hadj_ij.1 (congrArg Prod.fst h), hadj_ij.2⟩

lemma expandRimRun_nodup {k : ℕ} (S : Finset (BlockWheelV k)) (run : List (Fin k))
    (hnd : run.Nodup) : (expandRimRun S run).Nodup := by
  induction run with
  | nil => simp [expandRimRun]
  | cons i rest ih =>
    obtain ⟨hi_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    simp only [expandRimRun, List.map_cons, List.flatten_cons]
    rw [List.nodup_append]
    refine ⟨?_, ih hrest_nd, ?_⟩
    · exact ((List.nodup_finRange 5).filter _).map (fun _ _ h => by cases h; rfl)
    · intro x hx y hy hxy
      subst hxy
      simp only [rimBlockVerts, List.mem_map] at hx
      obtain ⟨b, _, rfl⟩ := hx
      simp only [List.mem_flatten, List.mem_map] at hy
      obtain ⟨L, ⟨j, hj, rfl⟩, hmem⟩ := hy
      simp only [rimBlockVerts, List.mem_map] at hmem
      obtain ⟨b', _, heq⟩ := hmem
      cases heq
      exact hi_not hj

lemma mem_expandRimRun {k : ℕ} (S : Finset (BlockWheelV k)) (run : List (Fin k))
    (x : BlockWheelV k) :
    x ∈ expandRimRun S run ↔ ∃ i ∈ run, ∃ b : Fin 5, x = some (Sum.inr (i, b)) ∧ x ∈ S := by
  simp only [expandRimRun, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨L, ⟨i, hi, rfl⟩, hmem⟩
    simp only [rimBlockVerts, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hmem
    obtain ⟨b, hbS, rfl⟩ := hmem
    exact ⟨i, hi, b, rfl, hbS⟩
  · rintro ⟨i, hi, b, rfl, hbS⟩
    refine ⟨rimBlockVerts S i, ⟨i, hi, rfl⟩, ?_⟩
    simp [rimBlockVerts, hbS]

/-- Main unconditional theorem for Family 2: Csernák–Soukup's block-wheel `W_k` (`k ≥ 3`)
is *unconditionally* perfectly pebblable (eliminating the Almost Stacked Hypothesis from
Theorem 6.13 of arXiv:2610.09650). -/
theorem blockWheel_perfectly_pebblable (k : ℕ) (hk : 3 ≤ k) :
    IsPerfectlyPebblable (blockWheel k) := by
  apply universal_hub_perfectly_pebblable (blockWheel k) none
  · intro u hu; cases u with | none => exact absurd rfl hu | some _ => trivial
  · rw [blockWheel_card]; omega
  · intro u hu
    rcases u with _ | (a | p)
    · exact absurd rfl hu
    · exact ⟨some (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)), Option.some_ne_none _, trivial⟩
    · exact ⟨some (Sum.inl ⟨0, by omega⟩), Option.some_ne_none _, trivial⟩
  · -- Hamiltonian cycle on the rim: hub4 ++ expandRimRun univ (cycList 0 k)
    set L_hub : List (BlockWheelV k) := (List.finRange 4).map (fun a => some (Sum.inl a))
    set L_rim : List (BlockWheelV k) := expandRimRun Finset.univ (cycList k (by omega) 0 k)
    have hL_hub_nd : L_hub.Nodup :=
      (List.nodup_finRange 4).map (fun _ _ h => by cases h; rfl)
    have hL_hub_path : IsPath (blockWheel k) L_hub := by
      have hgen : ∀ (as : List (Fin 4)), as.Nodup →
          IsPath (blockWheel k) (as.map (fun a => some (Sum.inl a))) := by
        intro as
        induction as with
        | nil => intro _; trivial
        | cons a rest ih =>
          intro hnd
          cases rest with
          | nil => trivial
          | cons a2 rest2 =>
            refine ⟨?_, ih (List.nodup_cons.mp hnd).2⟩
            exact fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
      exact hgen _ (List.nodup_finRange 4)
    have hcyc_path : IsPath (rimBlockGraph k) (cycList k (by omega) 0 k) := by
      have hgen : ∀ (m start : ℕ), IsPath (rimBlockGraph k) (cycList k (by omega) start m) := by
        intro m
        induction m with
        | zero => intro _; trivial
        | succ m ih =>
          intro start
          cases m with
          | zero => trivial
          | succ m' =>
            simp only [cycList, IsPath]
            refine ⟨?_, ih (start + 1)⟩
            set a : Fin k := ⟨start % k, Nat.mod_lt _ (by omega)⟩
            have heq : (⟨(start + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(a.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [a]; rw [Nat.mod_add_mod])
            rw [heq]
            refine ⟨?_, rimBlockAdj_step1 k hk a⟩
            intro h
            have hv := congrArg Fin.val h; dsimp only at hv
            have ha := a.isLt
            by_cases ha1 : a.val + 1 < k
            · rw [Nat.mod_eq_of_lt ha1] at hv; omega
            · rw [show a.val + 1 = k by omega, Nat.mod_self] at hv; omega
      exact hgen k 0
    have hL_rim_path : IsPath (blockWheel k) L_rim :=
      expandRimRun_isPath Finset.univ (cycList k (by omega) 0 k) hcyc_path (fun i _ => by
        intro hemp
        have hmem : some (Sum.inr (i, ⟨0, by omega⟩)) ∈ rimBlockVerts Finset.univ i := by
          simp [rimBlockVerts]
        rw [hemp] at hmem; exact List.not_mem_nil hmem)
    have hL_rim_nd : L_rim.Nodup :=
      expandRimRun_nodup Finset.univ _ (cycList_full_nodup_and_mem k (by omega) 0).1
    have hhub_rim_adj : ∀ a ∈ L_hub, ∀ b ∈ L_rim, (blockWheel k).Adj a b := by
      intro a ha b hb
      simp only [L_hub, List.mem_map] at ha
      obtain ⟨a', _, rfl⟩ := ha
      obtain ⟨i, _, b', rfl, _⟩ := (mem_expandRimRun Finset.univ _ b).mp hb
      trivial
    refine ⟨L_hub ++ L_rim, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hL_hub_nd, hL_rim_nd, ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [L_hub, List.mem_map] at ha
      obtain ⟨a', _, rfl⟩ := ha
      obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun Finset.univ _ _).mp hb
      cases heq
    · exact isPath_append_of_all_adj L_hub L_rim hL_hub_path hL_rim_path hhub_rim_adj
    · intro hne
      have hrim_ne : L_rim ≠ [] := by
        intro hemp
        have hmem : some (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)) ∈ L_rim :=
          (mem_expandRimRun Finset.univ _ _).mpr
            ⟨⟨0, by omega⟩, (cycList_full_nodup_and_mem k (by omega) 0).2 _, ⟨0, by omega⟩, rfl, Finset.mem_univ _⟩
        rw [hemp] at hmem; exact List.not_mem_nil hmem
      have hhub_ne : L_hub ≠ [] := by simp [L_hub]
      have hlast_mem : (L_hub ++ L_rim).getLast hne ∈ L_rim := by
        rw [List.getLast_append_of_ne_nil _ hrim_ne]
        exact List.getLast_mem hrim_ne
      have hhead_mem : (L_hub ++ L_rim).head hne ∈ L_hub := by
        rw [List.head_append_of_ne_nil hhub_ne]
        exact List.head_mem hhub_ne
      exact (hhub_rim_adj _ hhead_mem _ hlast_mem).symm
    · intro w hw
      rw [List.mem_append]
      rcases w with _ | (a | ⟨i, b⟩)
      · exact absurd rfl hw
      · left; exact List.mem_map_of_mem (List.mem_finRange a)
      · right
        exact (mem_expandRimRun Finset.univ _ _).mpr
          ⟨i, (cycList_full_nodup_and_mem k (by omega) 0).2 i, b, rfl, Finset.mem_univ _⟩
    · intro hmem
      rw [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · simp [L_hub] at h1
      · obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun Finset.univ _ _).mp h2
        cases heq
  · -- Path cover for any nonempty S ⊆ V \ {none}
    intro S hnone_not hSne
    set hubList : List (BlockWheelV k) :=
      ((List.finRange 4).filter (fun a => decide (some (Sum.inl a) ∈ S))).map (fun a => some (Sum.inl a))
    have hhub_nd : hubList.Nodup :=
      ((List.nodup_finRange 4).filter _).map (fun _ _ h => by cases h; rfl)
    have hhub_path : IsPath (blockWheel k) hubList := by
      have hgen : ∀ (as : List (Fin 4)), as.Nodup →
          IsPath (blockWheel k) (as.map (fun a => some (Sum.inl a))) := by
        intro as
        induction as with
        | nil => intro _; trivial
        | cons a rest ih =>
          intro hnd
          cases rest with
          | nil => trivial
          | cons a2 rest2 =>
            refine ⟨?_, ih (List.nodup_cons.mp hnd).2⟩
            exact fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
      exact hgen _ ((List.nodup_finRange 4).filter _)
    set hasElem : Fin k → Bool := fun i => decide (rimBlockVerts S i ≠ [])
    set rawRuns := splitBlockRuns hasElem [] (cycList k (by omega) 0 k)
    obtain ⟨hrun_val, hrun_flat, hrun_len⟩ := splitBlockRuns_props hk hasElem k 0 []
      (fun _ _ h => by cases h) trivial
    simp only [List.reverse_nil, List.nil_append] at hrun_flat
    have hraw_nd : rawRuns.flatten.Nodup := by
      rw [hrun_flat]
      exact ((cycList_full_nodup_and_mem k (by omega) 0).1).filter _
    obtain ⟨hrun_each_nd, hrun_pair⟩ := nodup_and_pairwise_of_flatten_nodup rawRuns hraw_nd
    have hrun_all_ne : ∀ r ∈ rawRuns, ∀ i ∈ r, rimBlockVerts S i ≠ [] := by
      intro r hr i hi
      have hmem : i ∈ rawRuns.flatten := List.mem_flatten.mpr ⟨r, hr, hi⟩
      rw [hrun_flat, List.mem_filter] at hmem
      exact of_decide_eq_true hmem.2
    set e := (cycList k (by omega) 0 k).countP (fun i => !hasElem i)
    have hrun_len' : rawRuns.length ≤ e + 1 := hrun_len
    by_cases he0 : e = 0
    · have hlen1 : rawRuns.length ≤ 1 := by omega
      set rimP : List (BlockWheelV k) := expandRimRun S rawRuns.flatten
      have hrimP_path : IsPath (blockWheel k) rimP := by
        dsimp [rimP]
        cases hrr : rawRuns with
        | nil => simp [expandRimRun, IsPath]
        | cons r rs =>
          have hrs : rs = [] := by
            rw [hrr] at hlen1
            cases rs with
            | nil => rfl
            | cons _ _ => simp at hlen1
          subst hrs
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
          have hr_mem : r ∈ splitBlockRuns hasElem [] (cycList k (by omega) 0 k) := by
            change r ∈ rawRuns; rw [hrr]; exact List.mem_cons_self
          exact expandRimRun_isPath S r (hrun_val r hr_mem).2
            (hrun_all_ne r (by rw [hrr]; exact List.mem_cons_self))
      have hrimP_nd : rimP.Nodup := expandRimRun_nodup S rawRuns.flatten hraw_nd
      set P : List (BlockWheelV k) := hubList ++ rimP
      have hP_path : IsPath (blockWheel k) P := by
        apply isPath_append_of_all_adj hubList rimP hhub_path hrimP_path
        intro a ha b hb
        simp only [hubList, List.mem_map] at ha
        obtain ⟨a', _, rfl⟩ := ha
        obtain ⟨_, _, _, rfl, _⟩ := (mem_expandRimRun S _ b).mp hb
        trivial
      have hP_nd : P.Nodup := by
        rw [List.nodup_append]
        refine ⟨hhub_nd, hrimP_nd, ?_⟩
        intro a ha b hb hab; subst hab
        simp only [hubList, List.mem_map] at ha
        obtain ⟨_, _, rfl⟩ := ha
        obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S _ _).mp hb
        cases heq
      have hP_mem : ∀ x : BlockWheelV k, x ∈ S ↔ x ∈ P := by
        intro x
        rw [List.mem_append]
        rcases x with _ | (a | ⟨i, b⟩)
        · constructor
          · intro h; exact absurd h hnone_not
          · rintro (h1 | h2)
            · simp [hubList] at h1
            · obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S _ _).mp h2; cases heq
        · constructor
          · intro hS
            left; exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hS⟩)
          · rintro (h1 | h2)
            · simp only [hubList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq] at h1
              obtain ⟨a', haS, heq⟩ := h1; cases heq; exact haS
            · obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S _ _).mp h2; cases heq
        · constructor
          · intro hS
            right
            have hi_has : hasElem i = true := by
              apply decide_eq_true
              intro hemp
              have hmem : some (Sum.inr (i, b)) ∈ rimBlockVerts S i := by
                simp [rimBlockVerts, hS]
              rw [hemp] at hmem; exact List.not_mem_nil hmem
            have hi_flat : i ∈ rawRuns.flatten := by
              rw [hrun_flat, List.mem_filter]
              exact ⟨(cycList_full_nodup_and_mem k (by omega) 0).2 i, hi_has⟩
            exact (mem_expandRimRun S _ _).mpr ⟨i, hi_flat, b, rfl, hS⟩
          · rintro (h1 | h2)
            · simp [hubList] at h1
            · obtain ⟨_, _, _, _, hS⟩ := (mem_expandRimRun S _ _).mp h2; exact hS
      have hP_ne : P ≠ [] := by
        obtain ⟨x, hxS⟩ := hSne
        exact List.ne_nil_of_mem ((hP_mem x).mp hxS)
      refine ⟨[P], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro Q hQ; rw [List.mem_singleton.mp hQ]
        refine ⟨hP_ne, hP_nd, hP_path, fun hnone => hnone_not ((hP_mem none).mpr hnone)⟩
      · intro x; simp [hP_mem x]
      · simp
    · have he1 : 1 ≤ e := by omega
      set rimPaths : List (List (BlockWheelV k)) := rawRuns.map (expandRimRun S)
      set paths : List (List (BlockWheelV k)) :=
        (if hubList.isEmpty then [] else [hubList]) ++ rimPaths
      have hZ_ge : 5 * e ≤ Fintype.card (BlockWheelV k) - 1 - S.card := by
        set emptyBlocks : Finset (Fin k) := Finset.univ.filter (fun i => !hasElem i)
        have he_card : emptyBlocks.card = e := by
          dsimp [e]
          rw [List.countP_eq_length_filter]
          have hnd_f : ((cycList k (by omega) 0 k).filter (fun i => !hasElem i)).Nodup :=
            ((cycList_full_nodup_and_mem k (by omega) 0).1).filter _
          rw [← List.toFinset_card_of_nodup hnd_f]
          congr 1; ext i
          simp [emptyBlocks, List.mem_toFinset, (cycList_full_nodup_and_mem k (by omega) 0).2 i]
        set emptyVerts : Finset (BlockWheelV k) :=
          (emptyBlocks ×ˢ (Finset.univ : Finset (Fin 5))).map
            ⟨fun q => some (Sum.inr q), by intro _ _ h; cases h; rfl⟩
        have hdisj : Disjoint emptyVerts (insert none S) := by
          rw [Finset.disjoint_left]
          intro x hxE hxS
          simp only [emptyVerts, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true] at hxE
          obtain ⟨⟨i, b⟩, hiE, rfl⟩ := hxE
          change some (Sum.inr (i, b)) ∈ insert none S at hxS
          simp only [Finset.mem_insert, reduceCtorEq, false_or] at hxS
          simp only [emptyBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.not_eq_true', hasElem, decide_eq_false_iff_not, not_not] at hiE
          have hmem : some (Sum.inr (i, b)) ∈ rimBlockVerts S i := by simp [rimBlockVerts, hxS]
          rw [hiE] at hmem; exact List.not_mem_nil hmem
        have hcard_le : emptyVerts.card + (insert none S).card ≤ Fintype.card (BlockWheelV k) := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        have hcE : emptyVerts.card = 5 * e := by
          simp [emptyVerts, Finset.card_product, he_card]; ring
        have hcIS : (insert none S).card = S.card + 1 := Finset.card_insert_of_notMem hnone_not
        omega
      have hrim_pair : rimPaths.Pairwise (fun P Q => ∀ x ∈ P, x ∉ Q) := by
        rw [List.pairwise_map]
        exact hrun_pair.imp (fun {r1 r2} hdisj x hx1 hx2 => by
          obtain ⟨i1, hi1, b1, rfl, _⟩ := (mem_expandRimRun S r1 x).mp hx1
          obtain ⟨i2, hi2, b2, heq, _⟩ := (mem_expandRimRun S r2 _).mp hx2
          cases heq
          exact hdisj i1 hi1 hi2)
      refine ⟨paths, ?_, ?_, ?_, ?_⟩
      · intro P hP
        simp only [paths, List.mem_append] at hP
        rcases hP with hH | hR
        · split_ifs at hH with hhe
          · exact absurd hH List.not_mem_nil
          · rw [List.mem_singleton.mp hH]
            refine ⟨fun hemp => by simp [hemp] at hhe, hhub_nd, hhub_path, by simp [hubList]⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
          obtain ⟨hr_ne, hr_path⟩ := hrun_val r hr
          refine ⟨?_, expandRimRun_nodup S r (hrun_each_nd r hr),
            expandRimRun_isPath S r hr_path (hrun_all_ne r hr), ?_⟩
          · obtain ⟨i, ri, rfl⟩ := List.exists_cons_of_ne_nil hr_ne
            have hi_ne := hrun_all_ne (i :: ri) hr i List.mem_cons_self
            obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil hi_ne
            intro hemp
            have hmem : v ∈ expandRimRun S (i :: ri) := by
              simp [expandRimRun, hv]
            rw [hemp] at hmem; exact List.not_mem_nil hmem
          · intro hnone
            obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S r none).mp hnone
            cases heq
      · dsimp [paths]
        split_ifs with hhe
        · simpa using hrim_pair
        · rw [List.cons_append, List.nil_append, List.pairwise_cons]
          refine ⟨?_, hrim_pair⟩
          intro Q hQ x hxH hxQ
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hQ
          simp only [hubList, List.mem_map] at hxH
          obtain ⟨_, _, rfl⟩ := hxH
          obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S r _).mp hxQ
          cases heq
      · intro x
        rcases x with _ | (a | ⟨i, b⟩)
        · constructor
          · intro h; exact absurd h hnone_not
          · rintro ⟨P, hP, hnone⟩
            simp only [paths, List.mem_append] at hP
            rcases hP with hH | hR
            · split_ifs at hH with hhe
              · exact absurd hH List.not_mem_nil
              · rw [List.mem_singleton.mp hH] at hnone; simp [hubList] at hnone
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hR
              obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S r none).mp hnone; cases heq
        · constructor
          · intro hS
            have ha_mem : some (Sum.inl a) ∈ hubList :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hS⟩)
            have hne : hubList.isEmpty = false := by
              cases h : hubList with
              | nil => rw [h] at ha_mem; exact absurd ha_mem List.not_mem_nil
              | cons _ _ => rfl
            refine ⟨hubList, ?_, ha_mem⟩
            simp [paths, hne]
          · rintro ⟨P, hP, hxP⟩
            simp only [paths, List.mem_append] at hP
            rcases hP with hH | hR
            · split_ifs at hH with hhe
              · exact absurd hH List.not_mem_nil
              · rw [List.mem_singleton.mp hH] at hxP
                simp only [hubList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq] at hxP
                obtain ⟨a', haS, heq⟩ := hxP; cases heq; exact haS
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hR
              obtain ⟨_, _, _, heq, _⟩ := (mem_expandRimRun S r _).mp hxP; cases heq
        · constructor
          · intro hS
            have hi_has : hasElem i = true := by
              apply decide_eq_true
              intro hemp
              have hmem : some (Sum.inr (i, b)) ∈ rimBlockVerts S i := by simp [rimBlockVerts, hS]
              rw [hemp] at hmem; exact List.not_mem_nil hmem
            have hi_flat : i ∈ rawRuns.flatten := by
              rw [hrun_flat, List.mem_filter]
              exact ⟨(cycList_full_nodup_and_mem k (by omega) 0).2 i, hi_has⟩
            obtain ⟨r, hr, hir⟩ := List.mem_flatten.mp hi_flat
            refine ⟨expandRimRun S r, ?_, (mem_expandRimRun S r _).mpr ⟨i, hir, b, rfl, hS⟩⟩
            exact List.mem_append_right _ (List.mem_map_of_mem hr)
          · rintro ⟨P, hP, hxP⟩
            simp only [paths, List.mem_append] at hP
            rcases hP with hH | hR
            · split_ifs at hH with hhe
              · exact absurd hH List.not_mem_nil
              · rw [List.mem_singleton.mp hH] at hxP; simp [hubList] at hxP
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hR
              obtain ⟨_, _, _, _, hS⟩ := (mem_expandRimRun S r _).mp hxP; exact hS
      · have hplen : paths.length ≤ e + 2 := by
          have h1 : paths.length ≤ 1 + rimPaths.length := by
            dsimp [paths]; split_ifs <;> simp
          have h2 : rimPaths.length = rawRuns.length := List.length_map _
          omega
        have : paths.length ≤ ((Fintype.card (BlockWheelV k) - 1 - S.card) + 1) / 2 := by omega
        exact le_trans this (le_max_right _ _)

end SparsePerfectPebbling

/-! ### Axiom Verification -/
#print axioms SparsePerfectPebbling.allOnes_not_stackable
#print axioms SparsePerfectPebbling.clearable_imp_stackable
#print axioms SparsePerfectPebbling.triangle_stack_clearable
#print axioms SparsePerfectPebbling.universal_hub_perfectly_pebblable
#print axioms SparsePerfectPebbling.coneCycleSq_card
#print axioms SparsePerfectPebbling.coneCycleSq_edge_card
#print axioms SparsePerfectPebbling.coneCycleSq_perfectly_pebblable
#print axioms SparsePerfectPebbling.blockWheel_card
#print axioms SparsePerfectPebbling.blockWheel_edge_card
#print axioms SparsePerfectPebbling.blockWheel_perfectly_pebblable
