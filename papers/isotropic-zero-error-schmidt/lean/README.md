# Lean 4 Formalization: Exact Zero-Error Entanglement Cost of Isotropic States and Finite Schmidt-Number Thresholds

Standalone **Lean 4.33.1** (`leanprover/lean4:v4.33.1`) formalization with **zero Mathlib dependencies** for **`papers/isotropic-zero-error-schmidt/`** (v2.0.0, Ximing Wang, 2026-12-10).

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.33.1` (pure Lean 4 core / `Init` only; zero external dependencies)
- **Structure**: 6 library modules (`IsotropicZeroErrorSchmidt/*.lean`) + root aggregator (`IsotropicZeroErrorSchmidt.lean`) + axiom audit (`Audit.lean`) — **8 Lean files, 3,237 lines, 197 proved theorems/lemmas**
- **Build & Audit**: `lake clean && lake build && lake env lean Audit.lean` passes with **0 errors, 0 warnings** (verbatim transcript in [`lake_build.log`](lake_build.log))
- **Cleanliness**: **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom `axiom`**, **0 `unsafe`**
- **Axioms**: All **47** audited main theorems in `Audit.lean` depend strictly on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), a strict subset thereof, or no axioms at all.

## Module & Theorem Map (v2.0.0)

| Paper Result | Lean Module | Key Formalized Theorems |
| --- | --- | --- |
| Ordered-field & exact `Q` arithmetic foundation | `RatBasic.lean` | `OrderedField`, `Q` (exact reduced rationals), `ofNat`, `ofInt`, `fsum`, `fsum_cauchy_schwarz`, `Lean.Grind.CommRing` bridge |
| **Theorem 1** (§§1 & 6): Two-qubit rank-3 exact classification $r_1^2 + r_2^2 \le 1/2$ & identical-copy threshold $(2+\sqrt{2})/4$ | `TwoQubitClassification.lean` | `star3_eigenvector`, `star3_rayleigh_upper_bound`, `quarter_disk_cauchy_schwarz_iff`, `quarter_circle_seed_moments`, `two_qubit_identical_rank3_transition` |
| **Theorems 2, 3 & Corollary 4** (§2): Exact regularized zero-error cost $\log_2 \max\{1, dF\}$, exact coherence cost $\log_2(1 + (d-1)r)$, size-tilted Bernoulli monotone coupling, transport imbalance & shell autocorrelation, finite mixed-dimension overhead ($\le \lceil \log_2 Q \rceil + 1$) & exact qubit / divisible budgets | `SizeTiltedTransport.lean` | `factorCapacity_eq_dF`, `isotropicSingletFraction_coherenceFromFidelity`, `coherenceFromFidelity_isotropicSingletFraction`, `tiltedProb_ge_r`, `tiltedProb_le_one`, `bernoulli_size_tilt_product_identity`, `imbalance_sum_zero`, `transport_imbalance_matching`, `transport_quotient_autocorrelation_exact`, `transport_shell_conservation`, `randomized_rounding_affine_invariance`, `overhead_support_lt_two_Q`, `ceil_lt_two_Q`, `equal_dim_divisible_threshold`, `common_base_divisible_threshold` |
| **Theorems 5, 6, 7** (§§3–5): Full-Schmidt-number transition (deleted-vertex resolvent & Fourier boundary seed), identical-copy formula $F = 1/(1+(d-1)a^2)$, and low-rank ($\prod q_i \le k$) moment recovery & feasibility equivalence | `FullAndLowRankThresholds.lean` | `fsum_weighted_cauchy_schwarz`, `subsetSum_prod`, `deleted_vertex_gap_from_resolvent`, `deleted_vertex_full_fidelity_lt_one`, `full_threshold_necessity_core`, `full_threshold_fourier_norm_identity`, `full_threshold_boundary_seed_zero_at_origin`, `full_threshold_boundary_seed_pos_away_from_origin`, `full_threshold_identical_copy_formula`, `low_rank_moment_recovery`, `low_rank_feasibility_iff` |
| **Theorem 8** (§8): Three-qubit rank-3 strict separation between coherence ($r^4 + 78 r^2 - 15 = 0$) and Schmidt-number thresholds, triangle Rayleigh SOS, Krawtchouk seed transform, Pauli-layer inequalities, and exact rational endpoint certificates | `ThreeCopySeparation.lean` | `three_copy_coherence_quartic_iff`, `three_copy_triangle_witness_exact`, `triangle_rayleigh_upper_bound`, `krawtchouk_seed_transform`, `three_copy_lower_endpoint_cert`, `three_copy_lower_endpoint_identities`, `pauli_layer_inequality_case1`, `pauli_layer_inequality_case2`, `three_copy_upper_endpoint_cert` |
| **Theorems 9, 10, 11** (§§9–11): Higher-copy power-of-two parity & hyperbola identities, rank-4 plane-mixture conservation, dual-code Fourier incidence, and high-distance rank-8 / rank-16 exact integer contractions | `HigherCopyPowers.lean` | `parity_sum_identity`, `parity_diff_identity`, `parity_hyperbola_identity`, `rank4_plane_mixture_conservation`, `dual_code_fourier_incidence`, `rank8_high_distance_contraction_int`, `rank16_high_distance_contraction_int` |

## Honest Scope Boundary

This formalization verifies the complete **algebraic, combinatorial, order-theoretic, spectral/Rayleigh SOS, Fourier/Krawtchouk, and exact rational certificate backbone** of Theorems 1–11 and Corollary 4 over an abstract `OrderedField` (and concretely over exact reduced rationals `Q`). Operator-space realizations in finite-dimensional Hilbert spaces (LOCC/twirling equivalence of isotropic states to diagonal/coherence states, $\mathrm{Tr}(\Phi_k \rho)$ operational interpretation, and asymptotic $\lim_{n\to\infty} \frac{1}{n}\log_2 k_n$ logarithm limits) remain in the manuscript [`isotropic-zero-error-schmidt.tex`](../isotropic-zero-error-schmidt.tex) and accompanying Python verification scripts (`verify_transport.py`, `verify_moments.py`).

## Reproducing Locally

```bash
lake clean && lake build && lake env lean Audit.lean
```
