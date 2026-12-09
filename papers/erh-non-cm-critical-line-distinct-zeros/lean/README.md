# Lean 4 Formalization: Breaking the CM-Core Critical-Line Ceiling and Sharp Distinct-Zero Proportions

Standalone **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) of the algebraic, group-theoretic, linear-algebraic, spectral/rank–trace, Cauchy-root, variational-inequality, and exact rational-certificate core of:

> **Breaking the CM-Core Critical-Line Ceiling and Sharp Distinct-Zero Proportions for Non-CM Dedekind Zeta Functions and $\mathrm{GL}_2$ $L$-Functions**  
> Ximing Wang

## Build & Axiom Audit

Requires Lean 4.33.1 (see `lean-toolchain`):

```bash
lake clean && lake build
lake env lean Audit.lean
```

- **Build status:** 0 errors, 0 warnings (`11 jobs`, 8 library modules + `ERHCriticalLine.lean` + `Audit.lean`, 3,337 lines, 152 theorems/lemmas).
- **Axiom audit (`Audit.lean`):** All 52 headline theorems depend strictly on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) or are completely axiom-free.

## Paper-to-Lean 1-to-1 Theorem Map

| Manuscript Result | Lean Module | Key Theorems |
|---|---|---|
| **Theorem 1.1(a)–(b)** (Exact CM-core ceiling $\alpha_{\mathrm{CM}}(K) = [K:K_{\mathrm{cm}}]^{-1} \le 1/2$, equality iff $[K:K_{\mathrm{cm}}]=2$) | `ERHCriticalLine/CMCeilingAndGalois.lean` | `FinGroup.center_quotient_iff_Nc_le`, `FinGroup.ind_Nc_fixed_iff_HNc_invariant`, `FinGroup.cm_core_ceiling_le_half`, `FinGroup.cm_core_ceiling_eq_half_iff`, `d4_Nc_order_and_index`, `s3_Nc_order_and_index` |
| **Proposition 2.1(a)–(c)** (Galois-equivariance $h(B_{g,g'}) = B_{hg, c h c g'}$, forced off-diagonal entries, $N_c$-coset collapse) | `ERHCriticalLine/CMCeilingAndGalois.lean` | `GaloisAction.galois_equivariance_B`, `GaloisAction.forced_offdiag_nonzero`, `GaloisAction.diagonal_B_implies_c_central`, `GaloisAction.coupling_graph_contains_Nc_cosets` |
| **Lemma 3.1 & Bridge (II)** (Schwarz reflection for complex $\xi$, exact $2\operatorname{Re}\mathcal{V}_* = F$, root-number cancellation $\varepsilon_f \bar\varepsilon_f = 1$) | `ERHCriticalLine/LevinsonBridges.lean` | `StarCommRing.lambda_star_schwarz_reflection`, `StarCommRing.levinson_conrey_two_re_identity`, `StarCommRing.bridge2_root_number_cancel` |
| **Lemma 3.2 (Bridge III)** (Exact local diagonal cancellation $F_p(v_1,u_2;v_1,v_2) = F_p(u_1,v_2;v_1,v_2) = 1$, $k=1$ match, $\sigma_{\min} > 23/64$) | `ERHCriticalLine/LevinsonBridges.lean` | `StarCommRing.local_diag_cancel_u1_eq_v1`, `StarCommRing.local_diag_cancel_u2_eq_v2`, `StarCommRing.local_diag_k1_match`, `local_diag_convergence_abscissa` |
| **Theorem 1.2(a), Bridge (IV) & Table 2** (Admissible $\nu < 25/128, 1/4$, odd Chebyshev $Q(x)+Q(1-x)=1, Q(0)=1, Q(1)=0$, exact $\sum_{n=1}^{22} a_n = 1/2$) | `ERHCriticalLine/LevinsonBridges.lean` | `bridge4_mollifier_lengths`, `cheb_Q_symmetry`, `cheb_Q_zero_and_one`, `table2_cheb_certificates_exact_half` |
| **Corollary 1.3(a)–(c)** (Breaking the $50\%$ CM-core ceiling: $D_4 > 53.502\%$, $S_3 > 38.003\%$, $D_p > 1/p$) | `ERHCriticalLine/LevinsonBridges.lean` | `cor13_strictly_breaks_cm_ceiling`, `cor13_D4_breaks_50_percent`, `cor13_S3_breaks_third_ceiling`, `cor13_dihedral_p_breaks_ceiling` |
| **Lemma 4.1** (Generalized two-parameter rank–trace inequality for $0 < c_1 \le c_2$, equality witness, Cauchy–Schwarz recovery) | `ERHCriticalLine/RankTraceAndDistinctZeros.lean` | `two_parameter_rank_trace_ineq`, `two_parameter_rank_trace_equality`, `rank_trace_recovers_cauchy_schwarz` |
| **Lemma 4.2** (Cauchy-root prime-power control on $\mathrm{GL}_3, \mathrm{GL}_4$ and exponent bounds for $k \ge 2$) | `ERHCriticalLine/CauchyRootControl.lean` | `cauchy_root_bound_gl3`, `cauchy_root_bound_gl4`, `prime_power_exponent_bound`, `hypothesis_H_exponent_bound`, `gl234_prime_power_exponents` |
| **Proposition 4.3(c), Theorem 1.4 & Corollary 1.5** ($m$-multiplicity split, off-line pair margin $m^2+1 > 0$, exact rational alternating-series brackets for $R_{1/m}^*$, $\mathrm{GL}_1$–$\mathrm{GL}_4$ and non-CM Dedekind distinct-zero proportions) | `ERHCriticalLine/RankTraceAndDistinctZeros.lean`, `ERHCriticalLine/WindowConstantCert.lean` | `coeff_offline_pair_strict_margin`, `gl_m_distinct_zero_proportion_core`, `gl_m_distinct_zero_strict_asymptotic_bound`, `taylor_terms_strictly_decreasing`, `prop43c_R_star_certified_brackets`, `theorem14_certified_gl1234_bounds`, `cor15_certified_non_cm_dedekind_distinct` |
| **Theorem 1.6(a)–(c)** (Exact sharpness, Sylvester–Levinson threshold $\kappa_{\mathrm{thresh}} \in (0.076623, 0.076624)$, GRC $> 0.653\%$, degree-weighted product Weil Cauchy–Schwarz optimality, conditional $\alpha=2$ jump) | `ERHCriticalLine/SharpnessAndThreshold.lean`, `ERHCriticalLine/WindowConstantCert.lean` | `theorem16a_exact_sharpness`, `theorem16b_sylvester_levinson_bound`, `theorem16b_certified_threshold_and_grc_crossing`, `theorem16c_cauchy_schwarz_product_weil`, `theorem16c_degree_weights_attain_equality`, `theorem16c_certified_alpha2_jump` |
| **Section 6 Benchmarks ($K_1, K_{23}$)** (Binary-theta coefficients for $f_0$ and $f_{23}$, Dedekind splitting mod $p$, Hecke multiplicativity) | `ERHCriticalLine/Benchmarks.lean` | `f0_fourier_expansion_exact`, `f0_matches_dedekind_splitting`, `f23_fourier_expansion_exact`, `f23_matches_dedekind_splitting`, `f23_hecke_multiplicativity_checks` |

## Scope Boundary & Erratum Note

- **Lean-verified core:** All finite-group/Galois representation identities, Galois-equivariance coupling obstructions, non-self-dual Schwarz reflection and Levinson–Conrey algebraic identities, local diagonal Euler-factor cancellation, odd Chebyshev polynomial symmetry and exact Table 2 coefficient sums, generalized two-parameter spectral rank–trace inequalities, $\mathrm{GL}_3$/$\mathrm{GL}_4$ Cauchy-root and prime-power exponent inequalities, exact sharpness, Sylvester–Levinson threshold algebra, product Weil Cauchy–Schwarz optimality, exact rational alternating-series brackets for $R_{1/m}^*$ ($m=1,2,3,4$) and all derived numerical proportions, and explicit binary-theta / Dedekind splitting identities for $f_0$ and $f_{23}$.
- **Analytic / automorphic bridges (proved in `paper.tex` and verified numerically in `../verification.py`):** Stirling's formula, Littlewood's lemma, the approximate functional equation, Blomer–Harcos / Blomer–Milićević shifted convolution bounds, Rankin–Selberg / Kim $\Lambda^2\pi$ functoriality, Montgomery–Vaughan's Hilbert inequality, Weil's explicit formula, Wirtinger–Poincaré strict convexity for $R_\lambda(\psi)$, and the 150-digit transcendental `Decimal` evaluation of $c(P_{12}, Q, R, \nu/2)$ in Theorem 1.2(b)–(c).
- **Erratum caught by Lean:** In Section 6.1 of `paper.tex`, the inline display for $f_0(z)$ prints $+ 2q^{41}$; exact lattice-point counting and Dedekind splitting at $p = 41$ ($\#\{x^4 \equiv 2 \pmod{41}\} - \#\{x^2 \equiv 2 \pmod{41}\} = 0 - 2 = -2$) show that the exact coefficient is $a_{f_0}(41) = -2$ (verified in `f0_fourier_expansion_exact` and `f0_matches_dedekind_splitting`).
