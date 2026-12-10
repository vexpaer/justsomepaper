# Lean 4 Formalization — Exact Antisymmetric Entanglement Cost, Minimum-Cost Locus & Mixed Werner Endpoint (v1.0.0–v1.5.0)

Standalone, zero-Mathlib **Lean 4.33.1** (`leanprover/lean4:v4.33.1`) formalization of the exact algebraic, matrix-Clifford, signed-transport, rank-sensitive swap, strong-converse, quantitative Slater-locus stability, and mixed Werner endpoint plateau core across all six releases of `papers/antisymmetric-ququart-exact-cost/`:

* **v1.0.0** (`antisymmetric-ququart-exact-cost.tex`): Signed Gram Theorem (Theorem 1), Hodge-real `4 × 4` basis and chiral Clifford relations with all `1,296` Gram tensor entries (§2 & Corollary), and polarized Werner–Holevo channels `Φ_{x,d}` (§3).
* **v1.1.0** (`five-dimensional/antisymmetric-ququint-exact-cost.tex`): Signed strengthening in `d = 4` (Lemma 1), exact 1-ebit cost in `d = 5` for arbitrary companions (Theorem 1), and finite-copy thresholds `T_6 = 1/11, T_7 = 1/4, T_8 = 4/11, T_9 = 13/29` (Theorem 2).
* **v1.2.0** (`all-dimensions/exact-antisymmetric-entanglement-cost.tex`): Rank-sensitive swap bound with `κ = 2/5` (self-complementary) and `κ = 8/15` (arbitrary companion) (Lemma 1), exact 1-ebit cost for **every** `d ≥ 6` with self-complementary companion (Theorem 1), arbitrary-companion polynomial certificate for **every** `6 ≤ d ≤ 17` (and strict violation at `d = 18`), and mixed-dimensional product purity induction `2⁻ⁿ`.
* **v1.3.0** (`strong-converse/antisymmetric-locc-strong-converse.tex`): Schmidt-truncation Cauchy–Schwarz bound (Eq. (1)), partial-transpose trace norm `1 + 2/d` and strict LOCC threshold separation `1 + 2/d < 2 ↔ d ≥ 3` (Theorem 1), two-copy local Bell-pair overlap `β_d = (d - 1)/(2 d)`, floor-rate superadditivity, and large-dimension limit `lim_{d→∞} 1/β_d = 2` (§2).
* **v1.4.0** (`minimum-cost-locus/minimum-cost-slater-locus.tex`): Dimension-dependent stability constants `C_d` (`C_2 = 0, C_3 = 6, C_4 = 44, C_5 = 72, C_d = 8 d` for `d ≥ 6`), kernel-verified `81`-entry `d = 3` compressed swap `(I + Swap)/4`, quantitative Hodge stability (`d = 4`), Haar deficit elimination (`d = 5`), symbolic all-`d ≥ 6` piecewise fractional-linear transport minimum and `6 R / c_d ≤ 8 d`, universal `d ≥ 5` skew-SVD overlap assembly (Lemma 1), tilted test completing-the-square & `D² / (4 C)` optimization (Theorem 1), and exact `d = 4` Hodge witness threshold `p = 2/5` with distance `(5 p - 2)/3`.
* **v1.5.0** (`mixed-werner-endpoint/mixed-werner-endpoint.tex`): Exact plateau radius `r_d = 1 / (32 (C_d + 1))`, uniform radical & Young quartic plateau assembly for all `d ≥ 2`, `0 ≤ r ≤ r_d`, `0 ≤ s ≤ 1` (Theorem 1), standalone `B_{1/3}` purity bound and sharpness, two-site obstruction threshold `rs = 1 / (d + 1)` certifying optimal `Θ(1/d)` arbitrary-companion plateau order (§2), spectral test domination orientation, and complex interpolation exponents `1/(2q) = (1 - θ)/2 + θ/4` (§3).

## Verification Summary

| Metric | Verified Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.1` (zero Mathlib, zero external dependencies) |
| Source files | 9 Lean files (7 library modules + umbrella `AntisymExactCost.lean` + `Audit.lean`) |
| Total lines | 4,706 |
| Theorems / Definitions | 228 theorems · 66 definitions/structures |
| Axiom-audited theorems | 77 (`Audit.lean`) |
| Build & audit gates | **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`, 0 `unsafe`** |
| Axioms used | Strictly standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) or axiom-free |

## 1-to-1 Paper-to-Lean Mapping

| Paper / Result | Lean Module | Key Verified Theorems |
| --- | --- | --- |
| Ordered field & finite-sum backbone | `AntisymExactCost/RatBasic.lean` | `OrderedField`, `Q`, `fsum`, `fsum_cauchy_schwarz`, `orderedFieldGrindCommRing` |
| v1.0.0 §2: Hodge-real basis, chiral Clifford relations & 1,296 Gram entries | `AntisymExactCost/HodgeCliffordQuquart.lean` | `hodgeV_skew`, `hodgeV_orthonormal`, `hodgeV_chiral_clifford_left`, `hodgeV_chiral_clifford_right`, `ququart_gram_tensor_all_1296`, `ququart_gram_alpha_beta_gamma`, `ququart_nfold_purity` |
| v1.0.0 Theorem 1 & §3: Signed Gram Theorem & Polarized Werner–Holevo | `AntisymExactCost/SignedGramTheorem.lean` | `deficit_amgm_lower`, `deficit_amgm_attained`, `signed_gram_group_assembly`, `signed_gram_theorem_upper`, `signed_gram_theorem_attained`, `adjInvPrefixSum_eq_prefixCap_small`, `prefixCap_odd_diag`, `prefixCap_even_diag`, `polarized_wh_identities`, `polarized_wh_high_polarization` |
| v1.1.0 Lemma 1, Theorems 1–2 (`d = 5` & `d = 6..9` thresholds) | `AntisymExactCost/FiveAndAllDimensions.lean` | `reverse_triangle_sq_2d`, `pair_norm_triangle_sq`, `group_cross_margin_ge`, `signed_strengthening_d4`, `ququint_exact_purity`, `thresholds_d6_to_d9_exact` |
| v1.2.0 Lemma 1 & Theorem 1 (All `d ≥ 2`, `6 ≤ d ≤ 17`, mixed products) | `AntisymExactCost/FiveAndAllDimensions.lean` | `ratioR_sub_ratioR2`, `ratioR2_lt_ratioR`, `five_sub_ratioR2`, `ratioR_sub_five_halves`, `five_halves_lt_ratioR`, `rank_swap_convex_comb`, `rank_swap_intersection`, `rank_six_kappa_bounds`, `all_dim_self_complementary_purity`, `arbitrary_companion_d6_to_d17_cert`, `mixed_dim_product_purity` |
| v1.3.0 Theorem 1 & §2 (Strong-converse LOCC irreversibility & `d → ∞` limit) | `AntisymExactCost/StrongConverseAndLimit.lean` | `schmidt_truncation_cs`, `formation_overlap_sq_bound`, `partial_transpose_trace_norm_eq`, `strict_locc_threshold_separation`, `two_copy_bell_overlap`, `large_dim_inverse_overlap_limit`, `floor_rate_superadditive` |
| v1.4.0 Lemma 1 & Theorem 1 (Minimum LOCC cost locus & quantitative gap) | `AntisymExactCost/MinimumCostLocus.lean` | `slaterConst_eq_zero_iff`, `slaterConst_pos`, `compressed_swap_d3_all_81`, `d3_min_four_thirds`, `d3_overlap_cap`, `d3_stability_bound`, `d4_pairwise_deficit_lower`, `d4_weighted_cs_3`, `d4_dominant_pair_deficit`, `d4_off_pair_imag_bound`, `d4_hodge_stability_bound`, `d5_haar_deficit_elimination`, `ratioR2_add_15_div_5_sub`, `transport_branches_pos`, `d_ge_6_transport_lower`, `d_ge_6_constant_bound`, `skew_svd_simple_wedge_overlap`, `tilted_test_complete_square`, `quantitative_cost_excess_opt`, `d4_hodge_scope_example` |
| v1.5.0 Theorem 1 & §§2–3 (Mixed Werner endpoint plateau, `Θ(1/d)` order & interpolation) | `AntisymExactCost/MixedWernerEndpoint.lean` | `plateauRadius_pos`, `plateauRadius_lt_one`, `quartic_radical_coeff_bounds`, `quartic_young_ineq`, `plateau_weight_bound`, `exact_norm_plateau_bound`, `standalone_B_third_identity`, `standalone_B_third_bound`, `standalone_B_third_sharp`, `two_site_obstruction_threshold`, `two_site_obstruction_strict`, `arbitrary_companion_upper_order`, `spectral_test_domination`, `complex_interpolation_exponents` |

## Honest Scope Boundary

This Lean 4 package rigorously formalizes the complete algebraic, matrix-Clifford, finite-certificate, signed-transport, rank-sensitive swap, strong-converse, quantitative stability, and quartic-plateau inequality backbone of v1.0.0–v1.5.0 over any `OrderedField K` (and `ℤ` / `ℤ[i]` for exact finite combinatorial and Hodge-real identities). Analytic and Hilbert-space operator-theoretic steps—specifically Stinespring dilation, Haar averaging over 4-planes and `U ⊗ U` twirling, Takagi/skew-SVD factorization, Schatten Hölder/superfidelity on operators, exponential concentration, compact convex minimax, complex Schatten interpolation, von Neumann vs. Rényi-2 entropy monotonicity, and Hayden–Horodecki–Terhal asymptotic regularization—are kept as explicit theorem interfaces matching the LaTeX manuscripts and accompanying Python replay scripts.

## Local Reproduction

```bash
cd papers/antisymmetric-ququart-exact-cost/lean
lake build
lake env lean Audit.lean
```

A verbatim build and axiom-audit transcript is archived in [`lake_build.log`](lake_build.log).
