# Lean 4 Formalization — The Sharp Low-Trace Spectral Bound for the $5 \times 5$ SNIEP

Standalone pure **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) accompanying `../paper.tex` (*"The Sharp Low-Trace Spectral Bound for the $5 \times 5$ Symmetric Nonnegative Inverse Eigenvalue Problem"*).

## Build & Axiom Verification

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Dependencies**: None (pure Lean 4 core + self-contained `OrderedField` layer in `Sniep5SharpBound/RatBasic.lean`)
- **Audit result**: All 46 audited domain theorems compile with **0 errors, 0 warnings** and depend strictly on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound` — or no axioms at all for kernel `decide` theorems). Full verbatim build and audit log is recorded in `lake_build.log`.

## Module Architecture & 1-to-1 Paper Mapping

| File | Paper Reference | Machine-Checked Lean 4 Theorems |
|---|---|---|
| `Sniep5SharpBound/RatBasic.lean` | Core algebra | Self-contained `OrderedField K` typeclass + exact `Rat` instance (zero Mathlib) |
| `Sniep5SharpBound/ExtremalFamily.lean` | **Thm. 1.1 (eqs. (2)–(4)), Prop. 2.1, Eq. (JKS)** | `QpolyHom_eq_scale`, `Qpoly_at_S`, `Qpoly_at_S_neg`, `Qpoly_at_half`, `Qpoly_at_upper`, `Qpoly_strictMono_nonneg`, `Qpoly_root_unique`, `Qpoly_le_zero_iff_le_root`, `Qpoly_eq_golden_shift`, `prop_extremal_bounds`, `Qpoly_discriminant`, `Qpoly_strict_improvement_jks`, `A_star_symm`, `A_star_nonneg`, `A_star_tr`, `A_star_charpoly_general`, `A_star_charpoly_identity`, `A_star_spectrum_exact`, `A_star_eigenvalue_order` |
| `Sniep5SharpBound/SupportReduction.lean` | **Lemma 3.1, Lemma 3.2, Theorem 3.3** | `block3_second_eig_le_trace`, `lemma_irred_block_4_1`, `lemma_irred_block_3_2`, `lemma_irred_lambda4_strict`, `lemma_kkt_licq`, `lemma_kkt_alpha_zero_beta_pos`, `graph5_exhaustive_classification` (kernel `by decide` over all $2^{10}=1024$ graphs), `graph5_complement_duality`, `graph5_exact_census` (252 admissible = 180 leaf + 12 $C_5$ + 60 House), `lemma_leaf_interlacing_bound`, `det4_P5_submatrix_pos`, `det3_C5_submatrix_pos` |
| `Sniep5SharpBound/PentagramConvexity.lean` | **Lemma 4.1, Lemma 4.2, Proof of Theorem 1.1** | `gtFun_zero`, `gtFun_bounds`, `lemma_pentagram_norm`, `lemma_pentagram_cos_sq`, `lemma_pentagram_det_recursion`, `lemma_pentagram_sign_lock`, `hDeriv1_pos`, `hDeriv2_pos`, `lemma_convex_h_ratio_exact`, `lemma_convex_schur_ineq`, `lemma_convex_hessian_pd`, `lemma_simplex_vertex_max`, `lemma_trig_algebraic_factorization`, `lemma_cos_ineq_iff_Qpoly_le_zero`, `theorem_main_sniep5_closure` |
| `Sniep5SharpBound.lean` | Root re-export | Re-exports all four library modules |
| `Audit.lean` | Axiom audit | Runs `#print axioms` on all 46 domain theorems |
| `lake_build.log` | Verification log | Verbatim `lake clean && lake build`, `lake env lean Audit.lean`, and hygiene checks |

## Transparent Scope Boundary

Because this formalization is intentionally standalone in pure Lean 4 core (zero Mathlib) over an arbitrary `OrderedField K`, the boundary between **directly machine-checked proofs** and **classical real-analytic interfaces** is stated explicitly:

- **100% Machine-Checked in Lean 4 Kernel**:
  - Every algebraic, spectral, determinant, discriminant, and inequality step in Proposition 2.1 (including the exact $5 \times 5$ characteristic polynomial identity of $A^*(S)$, exact eigenvalue ordering, and the strict improvement $81 Q((4+S)/9, S) = (1-2S)(55+33S+2S^2) > 0$ over Jin–Ke–Sui 2026).
  - Every block-eigenvalue reduction in Lemma 3.1, LICQ and $\beta \ge 1/5$ in Lemma 3.2, **full kernel-verified (`by decide`) classification of all $2^{10} = 1024$ labeled 5-vertex graphs** in Theorem 3.3, Cauchy-interlacing leaf elimination arithmetic, and exact $4 \times 4$ ($P_5$) and $3 \times 3$ ($C_5$) triangular submatrix determinant lower bounds.
  - Self-polar pentagram norm, squared-cosine, and orientation-locking determinant recursion in Lemma 4.1.
  - Exact logarithmic-derivative ratio, Schur-complement strict inequality, and Sylvester positive-definiteness of the Hessian $\nabla^2 f_t(x, y)$ in Lemma 4.2.
  - Full strict-convexity maximum principle on the 4-simplex $\Delta_S$, the exact trigonometric-algebraic factorization $(4t^3 - 3t) - (\frac{2t(t-S)}{1-S} - 1) = \frac{(t-1)Q(t,S)}{1-S}$, and the Theorem 1.1 closure (`theorem_main_sniep5_closure`).
- **Classical Real-Analytic Interfaces Taken as Hypotheses Where Applicable**:
  - Real spectral theorem / Perron–Frobenius / Cauchy interlacing / KKT existence on compact $\mathcal{S}_5$, and the real-analytic derivative/monotonicity identities for $\arccos$, $\cos(3\theta) = 4\cos^3\theta - 3\cos\theta$, and $\cos(2\theta) = 2\cos^2\theta - 1$ connecting the Hessian positive-definiteness (`lemma_convex_hessian_pd`) to strict convexity of $\Phi_t$ (`lemma_simplex_vertex_max`) and the cosine inequality (`lemma_cos_ineq_iff_Qpoly_le_zero`).
