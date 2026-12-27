# Lean 4 Formalization — The Sharp Low-Trace Spectral Bound for the $5 \times 5$ SNIEP

Standalone pure **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero custom axioms) accompanying `../paper.tex` (*"The Sharp Low-Trace Spectral Bound for the $5 \times 5$ Symmetric Nonnegative Inverse Eigenvalue Problem"*).

## Build, Axiom Verification & CI

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Toolchain**: `leanprover/lean4:v4.33.1`
- **Dependencies**: None (pure Lean 4 core + self-contained `OrderedField` layer in `Sniep5SharpBound/RatBasic.lean`)
- **Scale**: 7 `.lean` files (5 library modules + root module + `Audit.lean`), 5,338 lines, 217 `theorem`/`lemma` declarations.
- **Audit result**: All **65** audited flagship theorems compile with **0 errors, 0 warnings** and depend strictly on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound` — or no axioms at all for kernel `decide` theorems). Full verbatim build and audit log is recorded in `lake_build.log`, and automated verification runs in `.github/workflows/sniep-5x5-sharp-low-trace-bound-lean.yml`.

## Module Architecture & 1-to-1 Paper Mapping

| File | Paper Reference | Machine-Checked Lean 4 Theorems |
|---|---|---|
| `Sniep5SharpBound/RatBasic.lean` | Core algebra | Self-contained `OrderedField K` typeclass + exact `Rat` instance (zero Mathlib, 140 lemmas) |
| `Sniep5SharpBound/ExtremalFamily.lean` | **Thm. 1.1 (eqs. (2)–(4)), Prop. 2.1, Eq. (JKS)** | `QpolyHom_eq_scale`, `Qpoly_at_S`, `Qpoly_at_S_neg`, `Qpoly_at_half`, `Qpoly_at_upper`, `Qpoly_strictMono_nonneg`, `Qpoly_root_unique`, `Qpoly_le_zero_iff_le_root`, `Qpoly_eq_golden_shift`, `prop_extremal_bounds`, `Qpoly_discriminant`, `Qpoly_strict_improvement_jks`, `A_star_symm`, `A_star_nonneg`, `A_star_tr`, `A_star_charpoly_general`, `A_star_charpoly_identity`, `A_star_spectrum_exact`, `A_star_eigenvalue_order` |
| `Sniep5SharpBound/SupportReduction.lean` | **Lemma 3.1, Lemma 3.2, Theorem 3.3** | `block3_second_eig_le_trace`, `lemma_irred_block_4_1`, `lemma_irred_block_3_2`, `lemma_irred_lambda4_strict`, `lemma_kkt_licq`, `lemma_kkt_alpha_zero_beta_pos`, `graph5_exhaustive_classification` (kernel `by decide` over all $2^{10}=1024$ graphs), `graph5_complement_duality`, `graph5_exact_census` (252 admissible = 180 leaf + 12 $C_5$ + 60 House), `lemma_leaf_interlacing_bound`, `det4_P5_submatrix_pos`, `det3_C5_submatrix_pos` |
| `Sniep5SharpBound/PentagramConvexity.lean` | **Lemma 4.1, Lemma 4.2, Proof of Theorem 1.1** | `gtFun_zero`, `gtFun_bounds`, `lemma_pentagram_norm`, `lemma_pentagram_cos_sq`, `lemma_pentagram_det_recursion`, `lemma_pentagram_sign_lock`, `hDeriv1_pos`, `hDeriv2_pos`, `lemma_convex_h_ratio_exact`, `lemma_convex_schur_ineq`, `lemma_convex_hessian_pd`, `lemma_simplex_vertex_max`, `lemma_trig_algebraic_factorization`, `lemma_cos_ineq_iff_Qpoly_le_zero`, `theorem_main_sniep5_closure` |
| `Sniep5SharpBound/EndToEndBridges.lean` | **Section 2 ($S=0$ limit), Lemma 3.2, Theorem 3.3, Section 4 bridges & rigidity** | `A_eps_trace_and_shift`, `lemma_S0_spector_limit_closure`, `lemma_kkt_licq_full_5x5`, `lemma_kkt_M_eigenaction_and_commute`, `lemma_kkt_alpha_zero_comp2_impossible`, `lemma_kkt_alpha_zero_comp3_impossible`, `lemma_kkt_M_irreducible_of_alpha_pos`, `lemma_bipartite_weyl_bound`, `graph5_proper_connected_subgraph_of_C5_is_P5` (kernel `by decide`), `lemma_P5_kernel_dim_le_1`, `lemma_P5_contradicts_two_orth_nullvecs`, `lemma_C5_kernel_zero_of_04`, `lemma_C5_contradicts_three_orth_nullvecs`, `lemma_C5_forces_mu2_mu3_pos`, `lemma_pentagram_from_kkt_eigenvectors`, `lemma_pentagram_winding_angle_sum_2pi`, `gtFun_strictMono_t`, `gtFun_strictAnti_x`, `theorem_equality_rigidity_diagonal` |
| `Sniep5SharpBound.lean` | Root re-export | Re-exports all five library modules |
| `Audit.lean` | Axiom audit | Runs `#print axioms` on all 65 flagship theorems |
| `lake_build.log` | Verification log | Verbatim `lake clean && lake build` and `lake env lean Audit.lean` output |

## Transparent Scope Boundary

Because this formalization is intentionally standalone in pure Lean 4 core (zero Mathlib) over an arbitrary `OrderedField K`, the boundary between **directly machine-checked proofs** and **classical real-analytic interfaces** is stated explicitly:

- **100% Machine-Checked in Lean 4 Kernel**:
  - Every algebraic, spectral, determinant, discriminant, and inequality step in Proposition 2.1 (including the exact $5 \times 5$ characteristic polynomial identity of $A^*(S)$, exact eigenvalue ordering, and the strict improvement $81 Q((4+S)/9, S) = (1-2S)(55+33S+2S^2) > 0$ over Jin–Ke–Sui 2026), plus the Section 2 $S=0$ continuity reduction $A_\varepsilon \to Q(t, 0) \le 0$ (`A_eps_trace_and_shift`, `lemma_S0_spector_limit_closure`).
  - Full $5 \times 5$ LICQ (`lemma_kkt_licq_full_5x5`), exact eigenaction/nonvanishing/commutativity of $M$ (`lemma_kkt_M_eigenaction_and_commute`), elimination of $\alpha = 0$ components of size $2$ and $3$, and direct algebraic irreducibility of $M$ when $\alpha > 0$ (`lemma_kkt_M_irreducible_of_alpha_pos`).
  - Bipartite Weyl bound (`lemma_bipartite_weyl_bound`), **full kernel-verified (`by decide`) classification of all $2^{10} = 1024$ labeled 5-vertex graphs** (`graph5_exhaustive_classification`) and of all proper connected spanning subgraphs of $\overline{C_5}$ as $P_5$ (`graph5_proper_connected_subgraph_of_C5_is_P5`), Cauchy-interlacing leaf elimination arithmetic, and exact back-substitution rank-nullity proofs eliminating $P_5$ (`lemma_P5_contradicts_two_orth_nullvecs`) and forcing $\mu_2, \mu_3 > 0$ on $C_5$ (`lemma_C5_forces_mu2_mu3_pos`).
  - Direct derivation of the self-polar pentagram vectors $p_k$ from KKT eigenvectors (`lemma_pentagram_from_kkt_eigenvectors`), norm/cosine/determinant recursion, winding-number angle-sum lock $\sum \varphi_k = 2\pi$ (`lemma_pentagram_winding_angle_sum_2pi`), strict monotonicity of $g_t(x)$ (`gtFun_strictMono_t`, `gtFun_strictAnti_x`), exact Schur-complement Hessian positive-definiteness (`lemma_convex_hessian_pd`), simplex maximum principle & diagonal equality rigidity $d = S e_k$ (`theorem_equality_rigidity_diagonal`), trigonometric-algebraic factorization, and Theorem 1.1 closure (`theorem_main_sniep5_closure`).
- **Classical Real-Analytic Interfaces Taken as Hypotheses Where Applicable**:
  - Real spectral theorem / Perron–Frobenius / Cauchy interlacing / Weyl inequality / KKT existence on compact $\mathcal{S}_5$, and the real-analytic derivative/monotonicity identities for $\arccos$, $\cos(3\theta) = 4\cos^3\theta - 3\cos\theta$, and $\cos(2\theta) = 2\cos^2\theta - 1$ connecting the Hessian positive-definiteness (`lemma_convex_hessian_pd`) to strict convexity of $\Phi_t$ (`lemma_simplex_vertex_max`) and the cosine inequality (`lemma_cos_ineq_iff_Qpoly_le_zero`).
