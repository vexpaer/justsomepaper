import Erdos845.Basic
import Erdos845.Canonical
import Erdos845.UniformBound
import Erdos845.SeedCert
import Erdos845.AlexeevFamily
import Erdos845.ExtremalSeedCert
import Erdos845.ExtremalFamily
import Erdos845.ScaledWeights
import Erdos845.OptimalRatio
import Erdos845.DensityClassification

/-!
# Erdős Problem #845 — Pure Lean 4.33.1 Formalization

Complete, zero-`sorry`, zero-Mathlib formalization of the arithmetic and combinatorial
backbone of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds
for Erdős Problem #845* (synced through v2.2.1, including `extremal.tex` v1.3.0,
`stronger-density-obstruction.tex` v1.5.0, `optimal-ratio.tex` v2.2.1, and
`density-classification.tex` v1.11.0):

- **Section 2 (`Erdos845.Canonical`)**: Canonical least representatives `m_x(r)`, carry-reduction
  minimality (`canonicalVal_le_of_comb`), exact representability criterion (`exists_pqRep_ge_iff`),
  and existence/characterization of the greatest least term `M_{p,q}(n)` (`maxLeastTerm`).
- **Theorem 2 (`Erdos845.UniformBound`)**: Universal ratio bound `thm_uniform` for arbitrary
  coprime `p, q ≥ 2` (`< P * M_{p,q}(n)` where `P = leastPowGt p q`), plus corollaries
  `thm_uniform_3smooth` (strict ratio `< 4` for distinct `3`-smooth summands) and
  `thm_uniform_odd_p` (strict ratio `< 2p` for distinct `2^i * p^j` summands for every odd `p ≥ 3`).
- **Theorem 3 (`Erdos845.SeedCert`, `Erdos845.AlexeevFamily`)**: Pure kernel-verified finite seed
  certificates (`decide`, zero `native_decide`) combined with the complete infinite parity-descent
  proof (`thm_alexeev_exact_ratio`) establishing for ALL `t : Nat` that Alexeev's sequence `n_t`
  has `M_{3,2}(n_t) = 2^t * 19683` and exact optimal ratio `59049 / 16384`.
- **v1.3.0 Extremal Infinite Family (`Erdos845.ExtremalSeedCert`, `Erdos845.ExtremalFamily`)**:
  Pure kernel-verified finite seed certificates (via sound 3-adic row-carry interval propagation
  `ucLoop` across all 231 windows and 2-adic gcd pruning across `(AExt, bExt]` mod `2^64`) combined
  with the complete infinite parity-descent proof (`thm_extremal_exact_ratio`) establishing for
  ALL `t : Nat` that `nSeqExt t` has exact optimal ratio `8192 / 2187`, plus v1.5.0 exact threshold
  ordering (`thm_threshold_ordering`) and knot disjointness at `C = 18/5` (`thm_knot_disjointness_18_5`).
- **v2.2.1 Scaled-Weight Density (`Erdos845.ScaledWeights`)**: Exact positive rationals `QPos`,
  row-least exponents `rowLeastExp` / `rowLeastWeight`, and zero-Mathlib proof of density of
  scaled `(p, q)`-smooth weights (`scaledWeight_dense`).
- **v2.2.1 Optimal Ratio & Simultaneous Bank Obstruction (`Erdos845.OptimalRatio`)**:
  Finite simultaneous bank obstruction (`lem_bank`), macroscopic obstruction cover
  (`thm_macroscopic_obstruction_cover`), and the universal optimal spread theorem for arbitrary
  coprime `p, q ≥ 2` (`thm_optimal_spread_main`, `thm_optimal_spread_3smooth`, `thm_optimal_spread_odd_p`).
- **v2.2.1 / v1.11.0 Density Classification & Guard Obstruction (`Erdos845.DensityClassification`)**:
  Algebraic, closed-interval, and strict-lattice jump non-cancellation (`thm_algebraic_jump_noncancellation`,
  `thm_closed_jump_noncancellation`, `thm_strict_lattice_no_unit`), irrationality of `1 + √5`
  (`thm_golden_not_rational`), below-golden gap (`thm_below_golden_gap`), strict guard preservation
  (`thm_strict_guard_preservation_pos`, `thm_strict_guard_preservation_neg`), stateful left/right
  guard-preserving bank obstruction (`lem_guards_left`, `lem_guards_right`), and the last-resonance
  bracket at `C* ≈ 3.9315098` (`thm_last_resonance_bracket`).
-/
