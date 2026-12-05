module

/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
public import Defs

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
