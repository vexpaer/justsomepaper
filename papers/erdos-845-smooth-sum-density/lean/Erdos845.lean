import Erdos845.Basic
import Erdos845.Canonical
import Erdos845.UniformBound
import Erdos845.SeedCert
import Erdos845.AlexeevFamily
import Erdos845.ExtremalSeedCert
import Erdos845.ExtremalFamily

/-!
# Erdős Problem #845 — Pure Lean 4.33.1 Formalization

Complete, zero-`sorry`, zero-Mathlib formalization of the arithmetic and combinatorial
backbone of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds
for Erdős Problem #845* (including the v1.3.0 extremal infinite family `extremal.tex` and
v1.5.0 threshold/knot-disjointness core `stronger-density-obstruction.tex`):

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
-/
