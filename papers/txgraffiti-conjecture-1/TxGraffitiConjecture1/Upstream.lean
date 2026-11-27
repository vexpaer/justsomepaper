/-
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

public import FormalConjectures.Arxiv.«2507.17780».«1»
public import TxGraffitiConjecture1.Proof

/-!
# Statement check against upstream

This file imports the *unmodified* upstream problem file
`FormalConjectures/Arxiv/2507.17780/1.lean` (whose proof is `sorry`) and shows
that `TxGraffitiConjecture1.tx_graffiti_conjecture_1` proves exactly its
statement: the proof term below is checked against the upstream declaration's
type, `type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_1`.
-/

public section

namespace TxGraffitiConjecture1

/-- The upstream statement `Arxiv.«2507.17780».tx_graffiti_conjecture_1`, proved. -/
theorem upstream_tx_graffiti_conjecture_1 :
    type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_1 :=
  @tx_graffiti_conjecture_1

/-- info: 'TxGraffitiConjecture1.upstream_tx_graffiti_conjecture_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms upstream_tx_graffiti_conjecture_1

end TxGraffitiConjecture1

end
