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

/-!
# Challenge: TxGraffiti Conjecture 1

TxGraffiti Conjecture 1, recorded by R. Davila, B. Brimkov and R. Pepper in
[arXiv:2507.17780](https://arxiv.org/abs/2507.17780): every nontrivial connected finite
simple graph $G$ with maximum degree $\Delta(G) \ge 2$ satisfies
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)},$$
where $\alpha$ is the independence number (`SimpleGraph.indepNum`), $a$ the annihilation
number (the largest $k$ such that the $k$ smallest degrees sum to at most the number of
edges) and $R$ the Havel–Hakimi residue (the number of zeros left when the Havel–Hakimi
process is run on the degree sequence). The hypothesis $\Delta \ge 2$ also forces $G$ to be
nontrivial.

The definitions and the statement are copied verbatim from google-deepmind/formal-conjectures
at commit `8cabe3a7dd21e0bbe41cf19121fb55b36541e15c`
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Degrees,AnnihilationNumber,Residue}.lean`
and `FormalConjectures/Arxiv/2507.17780/1.lean`, The Formal Conjectures Authors, Apache-2.0).
Only imports, attributes and comments differ, the namespace `Arxiv.«2507.17780»` is renamed
`TxGraffitiConjecture1` because Palomar requires plain identifier components, the final
`omega` of the termination proof of `residueAux` is dropped because `rw` already closes that
goal on Lean v4.35.0, and the `grind` proof of `havelHakimiStep_length_cons` is replaced by an
explicit `simp`/`rw` proof (`grind` leaves a module-private auxiliary lemma, so the Challenge and
Solution copies would not be identical for Comparator). Definitions and statements are unchanged.

The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph. This is the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Calculate the limit: The number of edges (Sum of degrees / 2)
  letI limit := G.edgeFinset.card
  -- The set of all multisets of degrees that sum to less than or equal to `limit`
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

/--
Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence.
Assumes the input list `s` is sorted descending.
Removes the first element `d`, decrements the next `d` elements by 1, and re-sorts the list descending.
-/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    -- Split the rest into the part to decrement (first d elements) and the remaining part.
    let (to_decrement, remaining) := rest.splitAt d
    -- Decrement the elements
    let decremented := to_decrement.map (· - 1)
    -- Combine and re-sort descending.
    (decremented ++ remaining).mergeSort (· ≥ ·)

/--
`havelHakimiStep` drops the list length by exactly one on a nonempty list.
This is the termination measure for the well-founded `residueAux` below.
-/
theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  -- upstream proves this with `grind`; `grind` stores its proof in a module-private auxiliary
  -- lemma, which would make the Challenge and Solution copies differ, so we spell it out
  simp only [havelHakimiStep, List.splitAt_eq, List.length_mergeSort, List.length_append,
    List.length_map]
  rw [← List.length_append, List.take_append_drop]

/--
Auxiliary function to calculate the residue recursively.
Applies Havel-Hakimi steps until the sequence consists only of zeros or is empty.
-/
def residueAux : List ℕ → ℕ
  | [] => 0        -- Empty sequence, residue is 0.
  | 0 :: s => 1 + s.length -- If the largest degree is 0 (and the list is sorted), all are 0.
  | d :: rest => residueAux (havelHakimiStep (d :: rest)) -- Apply one reduction step and recurse.
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]
  -- upstream ends with `omega`; on Lean v4.35.0 `rw` already closes the goal

/--
Computes the residue of a graph `G`, i.e. the number of zeros remaining after iteratively
applying the Havel-Hakimi algorithm to the degree sequence until all remaining degrees are zero.
-/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Get the degree sequence sorted in descending order and apply `residueAux`.
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

end SimpleGraph

open SimpleGraph

namespace TxGraffitiConjecture1

/--
TxGraffiti [Conjecture 1](https://arxiv.org/abs/2507.17780):
for every nontrivial connected graph $G$ with $\Delta(G) \ge 2$,
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)}.$$
-/
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hConn : G.Connected)
    (_hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + residue G : ℝ) / G.maxDegree ≤ G.indepNum := by
  sorry

end TxGraffitiConjecture1

end
