module

/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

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
end ModularityEditDistance

/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
@[expose] public section

open SimpleGraph Finset BigOperators

namespace ModularityEditDistance

section
variable {V : Type*} [Fintype V] [DecidableEq V]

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
  sorry

theorem pure_deletion_bound_at_most_one_leaf (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 5 ≤ Fintype.card V)
    (hno_iso : ∀ v : V, 1 ≤ G.degree v)
    (hle1 : (Finset.univ.filter (fun v : V => G.degree v = 1)).card ≤ 1) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ HasPosMod H ∧ editDist G H ≤ Fintype.card V / 2 + 1 := by
  sorry

end

theorem mcDiarmid_skerman_question_4 :
    ∀ n : ℕ, 4 ≤ n →
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
          HasPosMod H ∧ editDist G H ≤ n / 2 + 1 := by
  sorry

end ModularityEditDistance
