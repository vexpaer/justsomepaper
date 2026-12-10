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
import Erdos845.Subcritical
import Erdos845.AtomicSpectrum
import Erdos845.WideRadix
import Erdos845.BinaryExceptions

/-!
# Erdős Problem #845 — Pure Lean 4.33.1 Formalization

Complete, zero-`sorry`, zero-Mathlib formalization of the arithmetic, modular, and combinatorial
backbone of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds
for Erdős Problem #845* (synced through **v2.6.0**, covering `extremal.tex` v1.3.0,
`stronger-density-obstruction.tex` v1.5.0, `density-classification.tex` v1.11.0,
`optimal-ratio.tex` v2.2.1, `subcritical.tex`, `complete-atomic-spectrum.tex` v2.3.0,
`finite-scale.tex` v2.4.0, `wide-radix.tex` v2.5.0, and `binary-exceptions.tex` v2.6.0):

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
  Pure kernel-verified finite seed certificates combined with the complete infinite parity-descent
  proof (`thm_extremal_exact_ratio`) establishing for ALL `t : Nat` that `nSeqExt t` has exact
  optimal ratio `8192 / 2187`, plus v1.5.0 exact threshold ordering (`thm_threshold_ordering`)
  and knot disjointness at `C = 18/5` (`thm_knot_disjointness_18_5`).
- **v2.2.1 Scaled-Weight Density (`Erdos845.ScaledWeights`)**: Exact positive rationals `QPos`,
  row-least exponents `rowLeastExp` / `rowLeastWeight`, and zero-Mathlib proof of density of
  scaled `(p, q)`-smooth weights (`scaledWeight_dense`).
- **v2.2.1 Optimal Ratio & Simultaneous Bank Obstruction (`Erdos845.OptimalRatio`)**:
  Finite simultaneous bank obstruction (`lem_bank`), macroscopic obstruction cover
  (`thm_macroscopic_obstruction_cover`), and the universal optimal spread theorem for arbitrary
  coprime `p, q ≥ 2` (`thm_optimal_spread_main`, `thm_optimal_spread_3smooth`, `thm_optimal_spread_odd_p`).
- **v2.2.1 / v1.11.0 Density Classification & Guard Obstruction (`Erdos845.DensityClassification`)**:
  Algebraic, closed-interval, and strict-lattice jump non-cancellation, irrationality of `1 + √5`,
  below-golden gap, strict guard preservation, stateful left/right guard-preserving bank obstruction,
  and the last-resonance bracket at `C* ≈ 3.9315098`.
- **Subcritical Asymptotics (`Erdos845.Subcritical`, `subcritical.tex`)**: Annulus `p`-exponent
  uniqueness (`annulus_unique_p_exp`), subset-sum injectivity for arbitrary coprime `p, q ≥ 2`
  including composite `q` (`annulus_sum_injective`, `annulus_distinct_sums_nodup`), closed-vs-strict
  factor `q`, width-two exact `3`-smooth count (`exists_unique_pow2_in_halfopen`), and uniform
  digit mean/variance identities (`digit_mean_identity`, `digit_variance_identity`).
- **Complete Atomic Spectrum & Finite-Scale (`Erdos845.AtomicSpectrum`, v2.3.0 & v2.4.0)**:
  Sharp-family basic bounds (`sharp_family_basic_bounds`) and phase-room inequality
  (`phase_room_ineq`), unique digits in `[r, p - 1]` mod `p` (`unique_digit_mod_p`),
  paired bottom endpoint test (`bottom_test_kills_above`), full-row surjectivity
  (`full_row_step_surjective`), finite-scale physical bridge (`physical_window_bridge_coin_inside`),
  and exact residue-class transfer bound (`residue_class_transfer_bound`).
- **Wide-Radix Thresholds (`Erdos845.WideRadix`, v2.5.0)**: Lemma `lem:block` deterministic
  continuation (`short_block_survival`, `long_block_second_row_full`, `long_block_survival`,
  `deterministic_continuation_all_blocks`), threshold quadratic (`threshold_quadratic_iff`),
  exact touching at `(2, 5)` (`binary_exact_touching_q5`), complete binary classification for all
  odd `q ≥ 5` (`binary_wide_radix_classification`), logarithmic density geometric identity,
  last-gap strict separation, and eventual-uniform width inequality.
- **Remaining Binary-Base Thresholds (`Erdos845.BinaryExceptions`, v2.6.0)**: General binary
  block floor bounds, `q = 3` Lemma `lem:lock` (`q3_lock_inductive`) + exact `ℚ[c]` (`K3`)
  arithmetic + sound pruned simultaneous DFS (`dfsCover_sound`) + kernel-verified upper lock
  certificate covering all `4096` residues mod `2^12` across `[1, 3]` (`q3_upper_all_4096_residues_lock`)
  and lower obstruction (`r = 59943 mod 2^18` dies on all 45 phase cases of `(2/3, 256/(81 c))`),
  `q = 7` exact `7 mod 32` obstruction & analytic survival bounds, `q = 15` analytic survival
  bounds, and unified `erdos845_v260_end_to_end_master`.
-/
