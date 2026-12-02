import MO338730Formal.F2LinAlg
import MO338730Formal.ChordDiagram
import MO338730Formal.RankBoundary
import MO338730Formal.CountingBound

/-!
# Root Module for MO-338730 ("Words and ranks", H. A. Helfgott) Formalization

Re-exports all formally verified theorems (pure Lean 4.36.0, zero Mathlib, zero `sorry`):
- `MO338730Formal.offDiagRankLe_implies_diag_rankLe` (Theorem 1)
- `MO338730Formal.countBetween_mod_two` (`A'(w) mod 2 = M(w)`)
- `MO338730Formal.kerToColoring_valid`, `coloringToKer_left_inv`,
  `kerToColoring_right_inv`, `coloringToKer_in_ker` (Theorem 2: exact bijection)
- `MO338730Formal.rankLe_ker_card_bound` (`2^n ≤ 2^s * |ker A|`)
- `MO338730Formal.helfgott_mo338730_boundary_theorem` (End-to-end unified theorem)
- `MO338730Formal.euler_genus_le_three_r` (`n + 1 - b ≤ 3 * r`)
- `MO338730Formal.genusUpperBound_le` (Theorem 3: explicit counting bound)
-/
