# Lean 4 Formalization: Alon–Defant Multipartite Irredundance (v1.2.0)

Standalone, zero-Mathlib **Lean 4 (`v4.33.1`)** formalization of the main theorems, exact values, mixed open-neighborhood profile, and quantitative stability algebraic/combinatorial backbone for:
- `paper.tex` (Theorem 1, §§2–4 tensor-rank compression & completion, §5 exact heavy-regime values, §6 / `mixed-profile.md` exact mixed open-neighborhood profile & additive approximation, and §7 vertex-deletion robustness);
- `stability.tex` (v1.2.0, §§2–6: fiber reversal rules, two-step Dirichlet minorization & spectral Poincaré stability, Eq. (3) social-vertex deficit bounds & light-part sharpness, dominant-part deficit decomposition `δ = δ_0 + δ_L + δ_H`, `thm:heavy` margin-dependent & margin-free stability, gap-free obstruction counterexample `(3/5, 3/5, p_3)`, and balanced bipartite cross-dual classification).

## Verification Status

- **Toolchain**: Pure Lean `v4.33.1`, zero external dependencies (no Mathlib).
- **Scale**: **9 library modules** (+ `AlonDefant.lean` + `Audit.lean` = **11 `.lean` files**), **7,565 lines**, **306 theorems/lemmas**, **104 definitions/structures**, **34 axiom-audited declarations**.
- **Build & Audit**: `lake clean && lake build` completes all **12/12 jobs** with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`, 0 `unsafe`**.
- **Axioms**: Every audited theorem in `Audit.lean` depends strictly on standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`). Full verbatim log: [lake_build.log](lake_build.log).

## Module Map

| Module | Lines | Theorems | Scope |
|---|---:|---:|---|
| `AlonDefant/RatLinAlg.lean` | 717 | 60 | Exact rational linear algebra, rank, quotient-space orthogonality bound |
| `AlonDefant/TensorRank.lean` | 623 | 26 | Tensor-rank / matrix-rank setup for multipartite products |
| `AlonDefant/Compression.lean` | 655 | 24 | Single-coordinate downset compression (`rank_compress_le`) |
| `AlonDefant/FullCompression.lean` | 662 | 30 | Full iterated compression to compressed downsets (`exists_compressed_downset`) |
| `AlonDefant/Completion.lean` | 516 | 17 | Heavy-coordinate completion (`exists_complete_downset_with_heavy`) |
| `AlonDefant/GraphProduct.lean` | 778 | 10 | Direct graph products, irredundance, and $K_3 \times K_3$ base case (`k3_x_k3_no_4_social`) |
| `AlonDefant/MainTheorem.lean` | 1,458 | 39 | Theorem 1 (`alon_defant_conjecture_1_2`), `strict_replacement`, §7 `vertex_deletion_robustness` |
| `AlonDefant/ExactValuesAndProfile.lean` | 1,252 | 60 | §5 exact heavy-regime formula (`heavy_exact_value_formula`), §6 constant-product invariant, $H$-fiber prefix optimality, Ferrers-shape exact DP (`ferrersDP_le_of_shape`, `ferrersDP_exists_shape`), additive approximation (`approx_shape_additive_guarantee`), and $K_{2,1}^3 \times K_3$ witness (`mixed_witness_K21_cube_K3`) |
| `AlonDefant/Stability.lean` | 852 | 40 | `stability.tex` §§2–6: `fiber_singleton_reversal_ratio`, `two_step_dirichlet_minorization`, `spectral_poincare_stability`, `social_vertex_bound_small_d`/`large_d`, `lonely_vertex_mass_lower_bound`, `sharpness_deficit_factorization`/`pos_of_light`, `dominant_deficit_decomposition`/`components_nonneg`, `heavy_margin_stability`, `heavy_margin_free_stability`, `gap_free_obstruction_counterexample`, `balanced_bipartite_weight_self_dual`, `balanced_bipartite_cross_dual_classification` |

## Honest Scope Boundary

Analytical/asymptotic arguments outside pure finite rational/combinatorial Lean — specifically Friedgut's biased intersection stability theorem, Russo's formula / logit integration yielding $\tanh(2\gamma)$ in the balanced bipartite regime, and $o_p(1)$ asymptotic limits — remain in `stability.tex` and the companion Python verification scripts.

## How to Reproduce

```bash
lake clean && lake build
lake env lean Audit.lean
```
