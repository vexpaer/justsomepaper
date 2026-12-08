# Lean 4 Formalization: Flagged POVM Quarter Threshold & Native `1/15` Guarantee

Self-contained **pure Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms only**) of the algebraic, convex-mixture, combinatorial, and exact rational-certificate core of [`native-lower.tex`](../native-lower.tex) (v1.1.0) and [`paper.tex`](../paper.tex) (v1.0.0).

## Build & Axiom Audit

```bash
lake clean && lake build && lake env lean Audit.lean
```

See [`lake_build.log`](lake_build.log) for the recorded local build and `#print axioms` output. Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (with pure kernel `decide` certificates using zero axioms).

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
| Deterministic Gaussian obstruction algebra: `g(t²) = t²/(1+t)²` monotonicity, exact tangent/Jensen at `c = 1`, `𝔼[b]` & `𝔼[t]` identities, and `m = ⌊√D⌋` reduction to `limsup_D u_D ≤ 1/4` (`paper.tex` §3–§4) | `gSqrt_strict_mono`, `gSqrt_tangent_at_one`, `gSqrt_jensen_at_one`, `expected_signal_and_leakage`, `unrestricted_limsup_quarter_reduction` | `FlaggedPOVM/GaussianAlgebra.lean` |

## Scope Boundary

This Lean 4 package formally verifies the complete algebraic, convex-mixture, balanced-subdivision, convexity/Taylor-remainder, and exact rational-certificate backbone of `native-lower.tex` (v1.1.0) and `paper.tex` (v1.0.0) over any abstract `OrderedField K` (witnessed by the concrete rational field `Q` in `RatBasic.lean`) and abstract finite-dimensional `OperatorSpace`.

The external Marcus–Spielman–Srivastava (Kadison–Singer) partition theorem, finite-dimensional compactness / Naimark dilation on complex Hilbert spaces, the probabilistic Marchenko–Pastur / Gaussian concentration estimates of `paper.tex` §3–§4 (Lemma 1), and the companion Gaussian-aspect curve in [`gaussian-aspect.tex`](../gaussian-aspect.tex) remain manuscript proofs corroborated by the Python scripts (`verify.py`, `verify_native_lower.py`, `verify_gaussian_aspect.py`).
