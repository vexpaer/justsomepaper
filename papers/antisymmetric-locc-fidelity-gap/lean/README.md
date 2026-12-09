# Lean 4 Formalization: Single-Copy Fidelity Gap Between SEP and $\overline{\mathrm{LOCC}}$

Standalone, zero-dependency **Lean 4.33.1** formalization of the main theorems, corollaries, and lemmas in:

> Ximing Wang, *"A Single-Copy Fidelity Gap Between Separable Operations and the Closure of LOCC"* (`../paper.tex`, December 2026).

No Mathlib or external packages are used. All algebraic, spectral-cone, barrier-concavity, PPT-sector, and expected-entropy inequalities are proved from first principles over an abstract `OrderedField K` (instantiated by exact rationals `RatBasic.lean` and satisfied by $\mathbb{R}$), with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Build and Verification

```bash
lake clean && lake build
lake env lean Audit.lean
```

Full build and axiom-audit output is recorded in [`lake_build.log`](lake_build.log). Every audited theorem depends only on standard Lean kernel axioms (`[propext, Quot.sound]`, or no axioms at all).

## Module Layout and 1-to-1 Paper Mapping

| Paper Result | Lean Module | Key Verified Theorems |
|---|---|---|
| Foundations & exact ordered-field arithmetic | `AntisymLoccFidelityGap/RatBasic.lean` | `OrderedField`, `fmin`, `le_of_sq_le_sq`, `ofNat_le_ofNat`, etc. (140 lemmas) |
| **Theorem 1** (`t:gap`), eqs. (1)–(3) & **Corollary 1** (`d = 3` Chitambar–Duan benchmark) | `AntisymLoccFidelityGap/LoccFidelityGap.lean` | `etaParam_bounds`, `c0Sq_and_L_bounds`, `fidelityGap_pos`, `chitambar_duan_benchmark`, `barrier_second_deriv_nonpos`, `spectral_boundary_mass_le_quarter`, `trace_boundary_mass_eq_quarter`, `good_node_mass_ge_half`, `concurrence_implies_ratio_bounds`, `witness_contraction_quadratic`, `theorem1_fidelity_upper_bound`, `theorem1_heralded_upper_bound` |
| **Theorem 2** (`t:sep`), eq. (4): SEP vs. 1-way & 2-way LOCC | `AntisymLoccFidelityGap/SingleCopySepLocc.lean` | `concOfRatio_bounds`, `det_am_gm_two_plane`, `sep_upper_bound`, `sep_achievability`, `one_way_locc_exact`, `two_way_locc_strict_advantage`, `two_way_attains_sep_at_dm1`, `sep_boundary_cases` |
| **Theorem 3** (`t:ppt`), eq. (5): Multi-copy & heterogeneous PPT distillation + **Corollary 2** (`c:two`), eq. (6): Two-copy exact PPT ceiling | `AntisymLoccFidelityGap/MultiCopyPpt.lean` | `TProd_pos`, `TProd_gt_one`, `AProd_bounds`, `AProd_pos_ge3`, `sector_allTrue_eval`, `HSector_eq_HMinus_mul_HNorm`, `sector_dominance_all`, `ppt_negativity_ceiling`, `ppt_saturation_necessity_iff`, `ppt_saturation_achievable`, `ppt_uniform_approx`, `two_copy_converse_third_bound`, `two_copy_tail_achievable` |
| **Theorem 4** (`t:avg`) & **Lemma 5** (`l:entropy`): Optimal expected entanglement entropy via adjacent-rank PPT distillation | `AntisymLoccFidelityGap/OptimalExpectedEntropy.lean` | `affineUpper_eval_theta`, `wsum_le_affine`, `theorem4_expected_entropy_converse`, `lemma5_two_level_range`, `lemma5_hessian_positive`, `single_factor_TA_gt_one`, `T0_mul_A0_gt_one_and_K0_gt`, `theorem4_adjacent_rank_cpp_achievable` |
| Umbrella import & axiom audit | `AntisymLoccFidelityGap.lean`, `Audit.lean` | Re-exports all modules; `#print axioms` on all 44 domain theorems |

## Transparent Scope Boundary

- **Mechanically verified in Lean 4**:
  - The complete algebraic, convex-analytic, and rational-witness chains behind **Theorems 1–4**, **Corollaries 1–2**, and **Lemma 5**, including:
    - The explicit single-copy fidelity gap $\delta(d, c) = \frac{1}{24}(1-\eta(d,c))^2 L(d,c)^2 > 0$, the exact $d = 3$ Chitambar–Duan benchmark $\delta(3, 1/\sqrt{2}) = 27/4915200 = 9/1638400$, barrier concavity $f''(u) \le 0$, spectral/trace stopping-time mass budget ($1 - p_{\mathrm{spec}} - p_{\mathrm{tr}} \ge 1/2$), comparison-boundary quadratic witness contraction, and heralded/deterministic fidelity summation (Theorem 1 & Corollary 1).
    - The exact single-copy SEP optimal probability $p_{\mathrm{SEP}}(\alpha_d \to \psi_c) = \frac{1}{c(d-1)}$ (converse + diagonal achievability), exact one-way LOCC value $\frac{1}{d-1}$, strict two-way LOCC advantage over one-way LOCC, sharpness at $s = r = d - 1$, and boundary regimes $c = 1$ and $c \le 1/(d-1)$ (Theorem 2).
    - All $2^n$ Werner-twirled PPT sector dominance inequalities (`sector_dominance_all`), the multi-copy/heterogeneous PPT negativity ceiling $\min(1, (T_0 - 1)/(m - 1))$, exact saturation threshold $K_0 = (T_0 - A_0)/(1 - A_0)$, uniform $(1 - 2/T_0)$-approximation at integer $r = \lfloor T_0 \rfloor$, and the exact two-copy third branch $4d / ((d - 1)((d + 1)m - 2d))$ with tight tail achievability (Theorem 3 & Corollary 2).
    - The piecewise-linear expected-entropy upper bound on the upper concave envelope of $E_{\mathrm{Sch}}$, the two-level Hessian positivity for $E(x) = \log x$ (`lemma5_hessian_positive`), the strict multi-factor inequality $T_0 A_0 > 1 \implies K_0 > T_0 + 1$, and the exact two-outcome adjacent-rank PPT construction matching the upper bound over every $2^n$ sector (Theorem 4 & Lemma 5).
- **Analytic / operator-theoretic interface (outside pure-core Lean 4)**:
  - Finite-dimensional Hilbert-space operator reductions that produce the scalar/vector inequalities consumed by the Lean theorems — specifically: the $U \otimes U$ Werner twirling of multi-copy antisymmetric states into the $2^n$ binary sectors, the two-dimensional Schmidt-plane reduction of separable Kraus operators, the binary-tree splitting of finite-round LOCC instruments and $\overline{\mathrm{LOCC}}$ weak-closure passage, and the real logarithm derivative $E'(t) = 1/t$, $E''(t) = -1/t^2$ (entered cleanly via its exact concavity/chord hypotheses in `OptimalExpectedEntropy.lean`).
