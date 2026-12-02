import Pomaro.OrderedField
import Pomaro.Certificates
import Pomaro.Remark51
import Pomaro.BoundaryEdges
import Pomaro.Interior

namespace Pomaro

/-- Unified End-to-End Resolution of Pomaro's (2026) Conjecture & Remark 5.1
    over ANY OrderedFieldSqrt5 F (zero Mathlib, zero sorry, zero custom axioms):
      1. Remark 5.1: all 6 edge derivative factors and D23 are strictly nonzero on their intervals.
      2. Boundary uniqueness: E12, E13, and E23 each admit at most one critical point.
      3. Interior uniqueness: G2Prim = H2Prim = 0 admits at most one solution in
         [2/15, 4/27] × [1/15, 25/243], localized in [2473/17280, 1237/8640] × [2377/25920, 14273/155520]. -/
theorem pomaro_conjecture_uniqueness {F : Type} [OrderedFieldSqrt5 F] :
    (∀ u : F, ofInt 0 /ᶠ ofInt 1 ≤ᶠ u → u ≤ᶠ ofInt 13 /ᶠ ofInt 100 →
      evalPoly5 ds12Red u ≠ fzero ∧ evalPoly5 dt12Red u ≠ fzero) ∧
    (∀ v : F, ofInt 0 /ᶠ ofInt 1 ≤ᶠ v → v ≤ᶠ ofInt 7 /ᶠ ofInt 25 →
      evalPoly5 ds13Red v ≠ fzero ∧ evalPoly5 dt13Red v ≠ fzero) ∧
    (∀ l : F, ofInt 0 /ᶠ ofInt 1 ≤ᶠ l → l ≤ᶠ ofInt 1 /ᶠ ofInt 1 →
      evalPoly5 ds23Red l ≠ fzero ∧ evalPoly5 dt23Red l ≠ fzero ∧ evalPoly5 d23Poly l ≠ fzero) ∧
    (∀ u₁ u₂ : F, ofInt 0 /ᶠ ofInt 1 ≤ᶠ u₁ → u₁ ≤ᶠ ofInt 13 /ᶠ ofInt 100 →
      ofInt 0 /ᶠ ofInt 1 ≤ᶠ u₂ → u₂ ≤ᶠ ofInt 13 /ᶠ ofInt 100 →
      evalPoly5 polyL12 u₁ = fzero → evalPoly5 polyL12 u₂ = fzero → u₁ = u₂) ∧
    (∀ v₁ v₂ : F, ofInt 0 /ᶠ ofInt 1 ≤ᶠ v₁ → v₁ ≤ᶠ ofInt 7 /ᶠ ofInt 25 →
      ofInt 0 /ᶠ ofInt 1 ≤ᶠ v₂ → v₂ ≤ᶠ ofInt 7 /ᶠ ofInt 25 →
      evalPoly5 polyL13 v₁ = fzero → evalPoly5 polyL13 v₂ = fzero → v₁ = v₂) ∧
    (∀ l₁ l₂ : F, ofInt 0 /ᶠ ofInt 1 ≤ᶠ l₁ → l₁ ≤ᶠ ofInt 1 /ᶠ ofInt 1 →
      ofInt 0 /ᶠ ofInt 1 ≤ᶠ l₂ → l₂ ≤ᶠ ofInt 1 /ᶠ ofInt 1 →
      evalPoly5 polyL23 l₁ = fzero → evalPoly5 polyL23 l₂ = fzero → l₁ = l₂) ∧
    (∀ s₁ t₁ s₂ t₂ : F,
      ofInt 2 /ᶠ ofInt 15 ≤ᶠ s₁ → s₁ ≤ᶠ ofInt 4 /ᶠ ofInt 27 →
      ofInt 1 /ᶠ ofInt 15 ≤ᶠ t₁ → t₁ ≤ᶠ ofInt 25 /ᶠ ofInt 243 →
      ofInt 2 /ᶠ ofInt 15 ≤ᶠ s₂ → s₂ ≤ᶠ ofInt 4 /ᶠ ofInt 27 →
      ofInt 1 /ᶠ ofInt 15 ≤ᶠ t₂ → t₂ ≤ᶠ ofInt 25 /ᶠ ofInt 243 →
      evalBivarD G2Prim s₁ t₁ = fzero → evalBivarD H2Prim s₁ t₁ = fzero →
      evalBivarD G2Prim s₂ t₂ = fzero → evalBivarD H2Prim s₂ t₂ = fzero →
      s₁ = s₂ ∧ t₁ = t₂) :=
  ⟨fun u h1 h2 => ⟨ds12Red_ne_zero u h1 h2, dt12Red_ne_zero u h1 h2⟩,
   fun v h1 h2 => ⟨ds13Red_ne_zero v h1 h2, dt13Red_ne_zero v h1 h2⟩,
   fun l h1 h2 => ⟨ds23Red_ne_zero l h1 h2, dt23Red_ne_zero l h1 h2, d23Poly_ne_zero l h1 h2⟩,
   edge_E12_unique,
   edge_E13_unique,
   edge_E23_unique,
   interior_unique⟩

-- Axiom audit of all main theorems (zero custom axioms, zero sorryAx)
#print axioms Pomaro.pomaro_conjecture_uniqueness
#print axioms Pomaro.interior_root_localized
#print axioms Pomaro.interior_unique
#print axioms Pomaro.edge_E12_unique
#print axioms Pomaro.edge_E13_unique
#print axioms Pomaro.edge_E23_unique

end Pomaro
