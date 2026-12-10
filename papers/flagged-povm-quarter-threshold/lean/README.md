# Lean 4 Formalization: Flagged POVM Quarter Threshold, Native `1/15` Guarantee & Diffuse Gaussian Visibility Curve

Self-contained **pure Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, **11 Lean files, 5,665 lines, 236 theorems/lemmas, 64 axiom-audited declarations, 0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms only**) covering the complete algebraic, variational, operator-space, convex-mixture, combinatorial, and exact rational-certificate core of all three manuscripts in this folder: [`paper.tex`](../paper.tex) (v1.0.0), [`native-lower.tex`](../native-lower.tex) (v1.1.0), and [`gaussian-aspect.tex`](../gaussian-aspect.tex) (v1.2.0).

## Build & Axiom Audit

```bash
lake clean && lake build && lake env lean Audit.lean
```

See [`lake_build.log`](lake_build.log) for the recorded local build and `#print axioms` output. Every audited declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (with pure kernel `decide` certificates using zero axioms). This suite is also verified automatically in GitHub Actions via [`.github/workflows/flagged-povm-quarter-threshold.yml`](../../../.github/workflows/flagged-povm-quarter-threshold.yml).

## Paper-to-Lean 1-to-1 Theorem Map

| Paper Statement | Lean 4 Declaration | File |
| --- | --- | --- |
| White-noise depolarization preserves POVMs, traces & commutes with outcome merging (`paper.tex` §2, `native-lower.tex` §2) | `depolarize_isPOVM`, `depolarize_tr`, `depolarize_commutes_merging` | `FlaggedPOVM/OperatorModel.lean` |
| Elementary `1/d` native protocol (`native-lower.tex` §4, covering `1 ≤ d ≤ 15`) | `elementary_inv_d_protocol`, `elementary_inv_d_ge_1_15` | `FlaggedPOVM/OperatorModel.lean` |
| State-discrimination corollary (`native-lower.tex` Theorem 1) | `state_discrimination_consequence` | `FlaggedPOVM/OperatorModel.lean` |
| **Lemma 1 (Pooled repair)** (`native-lower.tex` §2, `lem:repair`) | `pooled_repair_lemma` | `FlaggedPOVM/PooledRepair.lean` |
| **Flagged visibility calibration** `v = f/(4f+3m)` for lumped (`f ≥ 4m`) & separate (`f ≥ 6m`) flags, plus `1/4` limit (`paper.tex` Theorem 1 & §2) | `flagMix_div_m_eq_noise_div_D`, `flagSeparate_x_gt_vis`, `flagged_lumped_calibration`, `flagged_limit_quarter` | `FlaggedPOVM/FlaggedLower.lean` |
| MSS admissibility `L > (1 + 1/√C)²` & local-condition slack (`native-lower.tex` §4) | `params_mss_admissible`, `local_condition_slack` | `FlaggedPOVM/BalancedCost.lean` |
| Analytic group-count bound & optimality `x = 4^{1/3}` giving `1/((1+4^{1/3})³ - 2)` (`native-lower.tex` §3) | `ceil_div_le_linear`, `analytic_group_count_bound`, `analytic_opt_identity` | `FlaggedPOVM/BalancedCost.lean` |
| Exact convexity of `g_L`, `G_k` & second-order rounding bound `F_d(h, k) ≤ G_k(h/d) + 2(L-1)k/d²` (`native-lower.tex` §4) | `gCost_second_order_identity`, `gCost_taylor_bound_half`, `balanced_rounding_bound`, `gCost_convex`, `Gk_affine_of_endpoints` | `FlaggedPOVM/BalancedCost.lean` |
| **2,977-case exact rational certificate** (`16 ≤ d < 50`): max `67579951/4510000 < 15`, attained at `(17, 41)` (`native-lower.tex` §4) | `interm_pair_count`, `checkAllInterm_true`, `interm_2977_cert`, `interm_attained_17_41` | `FlaggedPOVM/BalancedCost.lean` |
| **Tail bound for all `d ≥ 50`** (`q = 25/51`): `C(L + 12(L-1)/50²) + 421/50 = 11672881/781250 < 15` (`native-lower.tex` §4) | `tail_Gk_bound`, `tail_balanced_cost_bound`, `tail_inv_vis_lt_15` | `FlaggedPOVM/BalancedCost.lean` |
| **Asymptotic large-dimension bound** (`q = 1/2`): `CL + 29217/3500 = 259863/17500` (`liminf u_d ≥ 17500/259863`) (`native-lower.tex` Theorem 1 & §4) | `asymptotic_Gk_bound`, `asymptotic_inv_vis_eq` | `FlaggedPOVM/BalancedCost.lean` |
| Deterministic Gaussian obstruction algebra: `g(t²) = t²/(1+t)²` monotonicity, exact tangent/Jensen at `c = 1`, `𝔼[b]` & `𝔼[t]` identities, and `m = ⌊√D⌋` reduction (`paper.tex` §3–§4) | `gSqrt_strict_mono`, `gSqrt_tangent_at_one`, `gSqrt_jensen_at_one`, `expected_signal_and_leakage`, `unrestricted_limsup_quarter_reduction` | `FlaggedPOVM/GaussianAlgebra.lean` |
| **Eqs. (3)–(5) Clipping, budget & perspective monotonicity** (`gaussian-aspect.tex` §1–§2): Frobenius identity, singular-value clipping lower bound & attainment, trace-budget ratio, `r = 2t/(1+t²) ∈ (0,1]`, strict antitone `ℓ_r(z)`, finite Jensen & perspective Jensen | `frob_dist_identity`, `singular_clipping_lower_bound`, `singular_clipping_attained`, `singular_clipping_sum_lower_bound`, `budget_leakage_le_ratio`, `aspect_r_in_unit`, `ell_r_sub_ell_one`, `ell_r_strict_antitone`, `perspective_scaling_le`, `jensen_finite`, `perspective_jensen_finite` | `FlaggedPOVM/GaussianAspectClip.lean` |
| **Eqs. (1), (7) Variational duality, concavity, unique root `a_γ` & upper bound `v*(γ)`** (`gaussian-aspect.tex` Theorem 1 & §2): `Φ_s(a)` identities, zero-calculus supergradient & global max at `B(a)`, `L(v) = 0` (`v ≤ 1/4`) and `L(v) = +∞` (`v > J²`), monotonicity of `U(a) - B(a)²`, uniqueness of `a_γ`, and sharp upper-bound closure | `FiniteLaw.phi_eq_neg_tail`, `FiniteLaw.phi_eq_U_B`, `FiniteLaw.phi_at_B`, `FiniteLaw.phi_supergradient`, `FiniteLaw.phi_global_max_at_B`, `FiniteLaw.U_sub_B_sq_nonneg`, `FiniteLaw.phi_le_zero_below_half`, `FiniteLaw.phi_unbounded_above_J`, `FiniteLaw.U_sub_B_sq_mono`, `FiniteLaw.B_and_U_mono_nonneg`, `FiniteLaw.root_eq_unique`, `FiniteLaw.upper_bound_from_lowercost` | `FlaggedPOVM/GaussianAspectVar.lean` |
| **Eqs. (9)–(10) Matching native projective simulation** (`gaussian-aspect.tex` §3): deficient-mode fraction `p ≤ (3/2)(1 - J²)γ < γ`, 5-digit bracket `0.72050 < 64/(9π²) < 0.72052` (`> 1/3`), finite balance & flag-axis margin `x_m - v_m`, small-flag direct-sum visibility, operator repair mixture identity & inverse depolarization at `1/D` | `deficient_mode_fraction_bound`, `pi_bound_gives_J_sq_bounds`, `finite_balance_core_and_flag`, `small_flag_direct_sum_visibility`, `repair_convex_mixture_identity`, `inverse_depolarize_inv_d` | `FlaggedPOVM/GaussianAspectRepair.lean` |
| **Eq. (2) Endpoint expansions, asymptotic constant & finite-dimension bound** (`gaussian-aspect.tex` §4): small-`γ` `π²` cancellation, Beta integral `16/105`, large-`γ` constant `315π/4096`, compact range `[1/7, 7]` characterization, and `m² = D L` balancing identity `(L/m + m/D)² = 4L/D` | `small_aspect_pi_cancellation`, `beta_integral_half_two`, `large_aspect_asym_constant`, `min_le_affine_iff_outside_one_seventh_seven`, `finite_dim_balance_identity` | `FlaggedPOVM/GaussianAspectRepair.lean` |

## Scope Boundary

This Lean 4 package formally verifies the complete algebraic, variational, operator-space, convex-mixture, balanced-subdivision, convexity/Taylor-remainder, exact rational-certificate, and asymptotic-constant backbone of all three manuscripts (`paper.tex` v1.0.0, `native-lower.tex` v1.1.0, and `gaussian-aspect.tex` v1.2.0) over any abstract `OrderedField K` (witnessed by the concrete rational field `Q` in `RatBasic.lean`) and abstract finite-dimensional `OperatorSpace`.

The external Marcus–Spielman–Srivastava (Kadison–Singer) partition theorem, finite-dimensional compactness / Naimark dilation on complex Hilbert spaces, and the continuous random-matrix / probability estimates (Marchenko–Pastur convergence, McDiarmid/net concentration, Knowles–Yin isotropic local law, and continuous quarter-circle integrals) remain manuscript proofs corroborated by the Python scripts (`verify.py`, `verify_native_lower.py`, `verify_gaussian_aspect.py`).
