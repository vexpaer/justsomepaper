import FischermannUMD.Graph
import FischermannUMD.PrivateNeighbors
import FischermannUMD.PairGraph
import FischermannUMD.PairGraphGeneral
import FischermannUMD.PairBounds
import FischermannUMD.MainTheorem
import FischermannUMD.Extremal

namespace FischermannUMD

/-!
# Complete Resolution of the Fischermann–Rautenbach–Volkmann (2003) Conjecture

Combines the universal upper bound (`fischermann_upper_bound`) and the matching
extremal construction (`extremalGraph`) into a single self-contained theorem
establishing
  `m(n, γ) = (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`
for all `γ ≥ 2` and `n ≥ 3 * γ`.
-/

/-- **Complete Resolution of the Fischermann–Rautenbach–Volkmann (2003) Conjecture**:
For all integers `γ ≥ 2` and `n ≥ 3 * γ`:
1. Every finite simple graph `G` on `n` vertices without isolated vertices having a
   unique minimum dominating set of cardinality `γ` satisfies
   `G.edgeCount ≤ (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`.
2. Conversely, there exists a finite simple graph `G` on `n` vertices without isolated
   vertices having a unique minimum dominating set of cardinality `γ` with
   `G.edgeCount = (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`. -/
theorem fischermann_conjecture_complete (n γ : Nat) (hγ : γ ≥ 2) (hn : n ≥ 3 * γ) :
    (∀ (G : SimpleGraph n) (D : Fin n → Bool),
      G.noIsolated → G.isUniqueMinDomSet D → cardBool D = γ →
      G.edgeCount ≤ (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)) ∧
    (∃ (G : SimpleGraph n) (D : Fin n → Bool),
      G.noIsolated ∧ G.isUniqueMinDomSet D ∧ cardBool D = γ ∧
      G.edgeCount = (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)) := by
  constructor
  · intro G D hnoIso humd hcard
    subst hcard
    exact fischermann_upper_bound G D hnoIso humd hγ
  · exact ⟨extremalGraph n γ, extD n γ,
      extremalGraph_noIsolated n γ hγ hn,
      extremalGraph_isUniqueMinDomSet n γ hγ hn,
      cardBool_extD n γ (by omega),
      extremalGraph_edgeCount n γ hγ hn⟩

#print axioms fischermann_upper_bound
#print axioms extremalGraph_edgeCount
#print axioms fischermann_conjecture_complete

end FischermannUMD
