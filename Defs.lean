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
