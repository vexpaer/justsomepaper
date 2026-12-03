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

/-! Extremal bounds and equality conditions for finite simple graphs with vertex-disjoint edge maps and no exclusive three-vertex path; includes sizes divisible by five. -/

namespace EdgeMappingsP3

open Finset SimpleGraph

section GeneralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsDisjointEdgeMap (H : SimpleGraph V) (f : Sym2 V → Sym2 V) : Prop :=
  ∀ e ∈ H.edgeSet, ¬ (f e).IsDiag ∧ ∀ v, v ∈ e → v ∉ f e

def IsInternalEdgeMap (H : SimpleGraph V) (f : Sym2 V → Sym2 V) : Prop :=
  IsDisjointEdgeMap H f ∧ ∀ e ∈ H.edgeSet, f e ∈ H.edgeSet

def IsExclusiveP3 (H : SimpleGraph V) (f : Sym2 V → Sym2 V) (c a b : V) : Prop :=
  H.Adj c a ∧ H.Adj c b ∧ a ≠ b ∧
    (∀ v ∈ ({c, a, b} : Finset V), v ∉ f s(c, a) ∧ v ∉ f s(c, b))

variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem edge_bound_P3 {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b) :
    H.edgeFinset.card ≤ 2 * Fintype.card V := by
  sorry

theorem equality_characterization_P3 {f : Sym2 V → Sym2 V}
    (hf : IsDisjointEdgeMap H f) (hno : ∀ c a b, ¬ IsExclusiveP3 H f c a b)
    (heq : H.edgeFinset.card = 2 * Fintype.card V) :
    (∀ v : V, H.degree v = 4) ∧
    (∀ c a b : V, H.Adj c a → H.Adj c b → a ≠ b → H.Adj a b) ∧
    5 ∣ Fintype.card V := by
  sorry

end GeneralGraph

noncomputable def sP3 (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (f : Sym2 (Fin n) → Sym2 (Fin n)),
    H.edgeFinset.card = m ∧ IsInternalEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b }

noncomputable def pP3 (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (f : Sym2 (Fin n) → Sym2 (Fin n)),
    H.edgeFinset.card = m ∧ IsDisjointEdgeMap H f ∧ ∀ c a b, ¬ IsExclusiveP3 H f c a b }

theorem sP3_five_mul (k : ℕ) : sP3 (5 * k) = 10 * k ∧ pP3 (5 * k) = 10 * k := by
  sorry

theorem sP3_four : sP3 4 = 6 ∧ pP3 4 = 6 := by
  sorry

theorem disproof_prop21 (k : ℕ) (hk : 1 ≤ k) :
    sP3 (6 * k) ≤ pP3 (6 * k) ∧ pP3 (6 * k) ≤ 12 * k ∧ 12 * k < 15 * k := by
  sorry

end EdgeMappingsP3
