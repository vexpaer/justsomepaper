# Pure Lean 4.33.1 Formalization — Erdős Problem #845 (v2.2.1 Sync)

Zero-`sorry`, zero-Mathlib, zero-`native_decide` Lean 4.33.1 formalization of the arithmetic and combinatorial backbone of *Smooth-Sum Representations, Density Transition, and Uniform Ratio Bounds for Erdős Problem #845* (synced through **v2.2.1**, covering `paper.tex` §2, Theorem 2, Theorem 3, `extremal.tex` v1.3.0, `stronger-density-obstruction.tex` v1.5.0, `optimal-ratio.tex` v2.2.1, and `density-classification.tex` v1.11.0).

## Quick Verification

```bash
cd lean
lake clean && lake build && lake env lean Audit.lean
```

- **Toolchain**: `leanprover/lean4:v4.33.1` (zero external dependencies, zero Mathlib)
- **Scale**: **12 `.lean` files** (10 library modules + `Erdos845.lean` + `Audit.lean`), **11,261 lines**, **312 theorems/lemmas**
- **Axiom Audit**: **43 headline declarations** audited in `Audit.lean` — every declaration depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or subset; `thm_threshold_ordering` is axiom-free)
- **Hygiene**: `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `unsafe`, `0` custom `axiom`, `0` build warnings (`13/13` Lake build jobs succeeded; full transcript in [lake_build.log](lake_build.log))

## Module Inventory

| Module | Lines | Scope & Headline Theorems |
| --- | ---: | --- |
| `Erdos845/Basic.lean` | 382 | Coprime `(p, q)`-smooth arithmetic, `PQRep` / `IsPQValid`, `leastPowGt`, radix carry primitives |
| `Erdos845/Canonical.lean` | 1,071 | Section 2: canonical least representatives `m_x(r)`, carry-reduction minimality (`canonicalVal_le_of_comb`), exact representability (`exists_pqRep_ge_iff`), greatest least term `M_{p,q}(n)` (`maxLeastTerm_spec`) |
| `Erdos845/UniformBound.lean` | 1,293 | Theorem 2 (`thm:uniform`): universal strict bound `< P * M_{p,q}(n)` (`thm_uniform`), distinct 3-smooth `< 4` (`thm_uniform_3smooth`), odd `p` `< 2p` (`thm_uniform_odd_p`) |
| `Erdos845/SeedCert.lean` | 549 | Theorem 3 (`thm:alex`) finite seed certificates (pure kernel `decide`: `total_smooth_le_A_lt_n0`, `cutoff_sound`, `seed_ratio_sound`, `high_ratio_sound`) |
| `Erdos845/AlexeevFamily.lean` | 1,027 | Theorem 3 (`thm:alex`) complete infinite parity-descent proof (`thm_alexeev_exact_ratio`: exact optimal spread `59049/16384` and `M_{3,2}(n_t) = 2^t * 19683` for all `t : Nat`) |
| `Erdos845/ExtremalSeedCert.lean` | 973 | v1.3.0 `extremal.tex` finite seed certificates via sound 3-adic row-carry interval propagation `ucLoop` across all 231 windows and 2-adic gcd pruning (`ext_total_smooth_le_A_lt_n0`, `ext_cutoff_sound`, `buildRows_sound`, `ext_lower_ratio_sound`, `ext_upper_ratio_sound`) |
| `Erdos845/ExtremalFamily.lean` | 811 | v1.3.0 `extremal.tex` complete infinite parity-descent proof (`thm_extremal_exact_ratio`: exact optimal spread `8192/2187` for all `t : Nat`) + v1.5.0 threshold ordering (`thm_threshold_ordering`) & `C = 18/5` knot disjointness (`thm_knot_disjointness_18_5`) |
| `Erdos845/ScaledWeights.lean` | 1,091 | v2.2.1 `optimal-ratio.tex` §2: exact positive rationals `QPos`, `rowLeastExp` / `rowLeastWeight`, zero-Mathlib density of scaled `(p, q)`-smooth weights (`scaledWeight_dense`) |
| `Erdos845/OptimalRatio.lean` | 1,576 | v2.2.1 `optimal-ratio.tex` §2: simultaneous bank obstruction (`lem_bank`), macroscopic obstruction cover (`thm_macroscopic_obstruction_cover`, `gamma_lt_min_q_div_qH`), universal optimal spread theorems (`thm_optimal_spread_main`, `thm_optimal_spread_3smooth`, `thm_optimal_spread_odd_p`) |
| `Erdos845/DensityClassification.lean` | 2,383 | v2.2.1 `optimal-ratio.tex` §3 & v1.11.0 `density-classification.tex`: jump non-cancellation (`thm_algebraic_jump_noncancellation`, `thm_closed_jump_noncancellation`, `thm_strict_lattice_no_unit`), irrationality of `1 + √5` (`thm_golden_not_rational`), below-golden gap (`thm_below_golden_gap`), strict guard preservation (`thm_strict_guard_preservation_pos`, `thm_strict_guard_preservation_neg`), stateful left/right guard-preserving bank obstructions (`lem_guards_left`, `lem_guards_right`), and last-resonance bracket at `C* ≈ 3.9315098` (`thm_last_resonance_bracket`) |
| `Erdos845.lean` & `Audit.lean` | 105 | Root re-export and 43-declaration axiom audit |

## Scope Boundary

- **Machine-checked in Lean 4.33.1**: All finite-horizon arithmetic, combinatorial, canonical carry-reduction, uniform strict spread, Alexeev & extremal infinite-family parity-descent, scaled-weight density, simultaneous bank obstruction, compact cover, universal optimal-spread obstruction, algebraic/closed/strict jump non-cancellation, strict guard preservation, below-golden gap, stateful guard-preserving bank obstruction (`lem_guards_left` / `lem_guards_right`), and last-resonance bracket theorems.
- **Analytic / paper-and-Python scope**: Infinite-dimensional Haar-measure and scale-profile limit bridges (`f_C(x)`, `D_C = 1 - ∫ f_C dλ`, right-continuity / jump-size analytic identities in Theorem 1 and `optimal-ratio.tex` §3) and the independent `subcritical.pdf` supplement remain in the LaTeX manuscripts and exact Python replays.
