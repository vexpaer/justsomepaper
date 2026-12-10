# Erdős Problem #845 — Pure Lean 4.33.1 Formalization (v2.6.0)

Pure Lean 4 (`v4.33.1`, zero Mathlib dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero custom axioms, zero compiler warnings) formalization of the arithmetic, modular, combinatorial, and finite-certificate proofs of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds for Erdős Problem #845* through **v2.6.0** (covering the main manuscript, `extremal.tex` v1.3.0, `stronger-density-obstruction.tex` v1.5.0, `density-classification.tex` v1.11.0, `optimal-ratio.tex` v2.2.1, `subcritical.tex`, `complete-atomic-spectrum.tex` v2.3.0, `finite-scale.tex` v2.4.0, `wide-radix.tex` v2.5.0, and `binary-exceptions.tex` v2.6.0).

## Summary Metrics

- **Toolchain**: `leanprover/lean4:v4.33.1` (zero external dependencies)
- **Library Modules**: **14** modules (`16` `.lean` files including `Erdos845.lean` and `Audit.lean`), **12,998** lines
- **Theorems & Lemmas**: **376** proved theorems/lemmas (`0 sorry`, `0 native_decide`, `0 custom axioms`, `0 warnings`)
- **Axiom Audit (`Audit.lean`)**: **81** core declarations audited; every declaration depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or fewer)
- **CI Workflow**: [`.github/workflows/erdos-845-smooth-sum-density-lean.yml`](../../../.github/workflows/erdos-845-smooth-sum-density-lean.yml)

## Module Map

| Module | Manuscript Scope | Key Formalized Results |
| --- | --- | --- |
| `Erdos845/Basic.lean` | Preliminaries | `(p, q)`-denominations `IsPQDenom`, valid representations `IsPQRep`, base-`q` expansion, coprime modular inverses (`exists_mod_inv`) |
| `Erdos845/Canonical.lean` | §2 | Canonical least representatives `m_x(r)`, carry-reduction minimality (`canonicalVal_le_of_comb`), exact representability criterion (`exists_pqRep_ge_iff`), greatest least term `maxLeastTerm_spec` |
| `Erdos845/UniformBound.lean` | Theorem 2 | Universal ratio bound `thm_uniform` (`< P * M_{p,q}(n)`), `thm_uniform_3smooth` (`< 4`), `thm_uniform_odd_p` (`< 2p`) |
| `Erdos845/SeedCert.lean` & `AlexeevFamily.lean` | Theorem 3 | Kernel-verified finite seed certificates + infinite parity descent `thm_alexeev_exact_ratio` (`59049 / 16384` for all `t : Nat`) |
| `Erdos845/ExtremalSeedCert.lean` & `ExtremalFamily.lean` | `extremal.tex` (v1.3.0) & v1.5.0 | Kernel-verified seed certificates + infinite parity descent `thm_extremal_exact_ratio` (`8192 / 2187` for all `t : Nat`), `thm_threshold_ordering`, `thm_knot_disjointness_18_5` |
| `Erdos845/ScaledWeights.lean` | `optimal-ratio.tex` (v2.2.1) | Exact positive rationals `QPos`, `rowLeastExp` / `rowLeastWeight`, zero-Mathlib density of scaled `(p, q)`-smooth weights (`scaledWeight_dense`) |
| `Erdos845/OptimalRatio.lean` | `optimal-ratio.tex` (v2.2.1) | Finite simultaneous bank obstruction (`lem_bank`), macroscopic obstruction cover (`thm_macroscopic_obstruction_cover`), universal optimal spread (`thm_optimal_spread_main`, `thm_optimal_spread_3smooth`, `thm_optimal_spread_odd_p`) |
| `Erdos845/DensityClassification.lean` | `density-classification.tex` (v1.11.0 / v2.2.1) | Algebraic/closed/strict jump non-cancellation, irrationality of `1 + √5`, below-golden gap, strict guard preservation, stateful left/right guard-preserving bank obstructions (`lem_guards_left`, `lem_guards_right`), last-resonance bracket at `C* ≈ 3.9315098` |
| `Erdos845/Subcritical.lean` | `subcritical.tex` | Annulus `p`-exponent uniqueness (`annulus_unique_p_exp`), subset-sum injectivity for arbitrary coprime `p, q ≥ 2` including composite `q` (`annulus_sum_injective`, `annulus_distinct_sums_nodup`), closed-vs-strict factor `q`, width-two (`p=3, q=2, C=2`) exact `3`-smooth count (`exists_unique_pow2_in_halfopen`), uniform digit mean & variance identities (`digit_mean_identity`, `digit_variance_identity`) |
| `Erdos845/AtomicSpectrum.lean` | `complete-atomic-spectrum.tex` (v2.3.0) & `finite-scale.tex` (v2.4.0) | Sharp-family bounds (`sharp_family_basic_bounds`) and phase-room inequality (`phase_room_ineq`), unique digits in `[r, p - 1]` mod `p`, paired bottom endpoint test (`bottom_test_kills_above`), full-row surjectivity (`full_row_step_surjective`), physical window bridge (`physical_window_bridge_coin_inside`), exact residue-class transfer bound (`residue_class_transfer_bound`) |
| `Erdos845/WideRadix.lean` | `wide-radix.tex` (v2.5.0) | Lemma `lem:block` deterministic continuation (`short_block_survival`, `long_block_second_row_full`, `long_block_survival`, `deterministic_continuation_all_blocks`), threshold quadratic (`threshold_quadratic_iff`), exact touching at `(2, 5)` (`binary_exact_touching_q5`), complete binary classification for all odd `q ≥ 5` (`binary_wide_radix_classification`), logarithmic density geometric identity, last-gap separation, eventual-uniform width inequality |
| `Erdos845/BinaryExceptions.lean` | `binary-exceptions.tex` (v2.6.0) | General binary block floor bounds, `q = 3` Lemma `lem:lock` (`q3_lock_inductive`) + exact `ℚ[c]` (`K3`) arithmetic + sound pruned simultaneous DFS (`dfsCover_sound`) + kernel-verified upper lock certificate covering all `4096 = 2^12` residues across `[1, 3]` (`q3_upper_all_4096_residues_lock`) and lower obstruction (`r = 59943 mod 2^18` dies on all 45 cases of `(2/3, 256/(81 c))`), `q = 7` exact `7 mod 32` obstruction & analytic survival bounds, `q = 15` analytic survival bounds, and unified `erdos845_v260_end_to_end_master` |

## Reproduction

```bash
cd papers/erdos-845-smooth-sum-density/lean
lake clean && lake build
lake env lean Audit.lean
```

The verbatim clean-build and axiom-audit transcript is recorded in [`lake_build.log`](lake_build.log).
Analytic Haar-measure / profile-limit asymptotic bridges remain manuscript proofs with exact Python replays (`verify_optimal_ratio.py`, `verify_subcritical.py`, `verify_guard_jumps.py`, `verify-complete-atomic-spectrum.py`, `verify-finite-scale.py`, `verify-wide-radix.py`, `verify-binary-exceptions.py`).
