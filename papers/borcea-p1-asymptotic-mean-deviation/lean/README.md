# Lean 4 Formalization — `borcea-p1-asymptotic-mean-deviation`

Zero-dependency **Lean 4.33.1** formalization (no Mathlib, no external packages, **276 theorems**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**) of the algebraic, geometric, second-moment, and rational regime core of *"An Explicit Asymptotic Resolution of Borcea's $p = 1$ Mean Deviation Conjecture"*.

## Scope Boundary (Transparent Accounting)

- **Machine-checked in Lean 4.33.1 (this directory)**:
  1. `BorceaP1/RatBasic.lean` — Abstract `OrderedField K`, exact rational field `Q`, finite sums `fsum`, and Cauchy–Schwarz (`fsum_cauchy_schwarz`).
  2. `BorceaP1/ComplexBasic.lean` — Finite products `fprod`, Bernoulli's inequality, general $m$-variable AM–GM (`am_gm_fprod`), `OrderedFieldWithSqrt K`, exact square-root lower bound `1 + u/2 - u²/8 ≤ √(1 + u)` (`sqrt_lower_bound`), complex arithmetic `Cx K`, triangle inequality, and the unconditional $L^1 \le L^2 \le L^\infty$ deviation hierarchy (`mean_dev_le_quad_var`, `mean_dev_le_max_dev`).
  3. `BorceaP1/BasicGeometry.lean` — Malamud–Pereira doubly-stochastic $L^1$ majorization (`malamud_pereira_L1_majorization`), normalized counterexample configuration `NormConfig K m`, Lemma 2.1(a) (`|b| ≤ 1`), Lemma 2.1(c) (`|μ - a| ≤ 2 r₁`), Lemma 2.1(d) (`s ≥ (r₁ + 1)⁻²`, `s ≤ (r₁ + 2)/r₁²`, Theorem 29 `α ≥ 0` / `α > 0`, Theorem 16b `1 - s ≤ 2 r₁ α / (1 - r₁)`, `v = s - |μ|² ≥ 0`), and Lemma 2.1(e) AM–GM product bounds and combined algebraic (E7) inequality (`lemma21e_algebraic_E7`).
  4. `BorceaP1/Theorem52.lean` — Complete proof of Lemma 3.1 / Theorem 52 ($L^1$ imaginary second-moment bound `thm52_imag_second_moment` and lower bound on $\operatorname{Re}(c^2 \mu_2)$ `thm52_real_c2_mu2`) for all $0 < r_1 < 1$.
  5. `BorceaP1/RegimeBounds.lean` — Theorem 53 exact projected root sum (`∑ Re(c(z_j - b)) = -n(α - r₁) - r₁`), excess nonnegativity, exact rational upper bounds on $c_+(r_1) = 3/2 + r_1 / (3(1 - r_1))$ on $(0, 0.0005]$ (`≤ 1.5002`) and $(0, 0.04]$ (`≤ 1.514`), Theorem 54 exact rational case-split deductions (Cases 1a, 2, 3 and exhaustive partitions), and Regime IV basic bounds (`r₁ ≤ n`, residual sum `< n/2`).
  6. `BorceaP1/MainTheorem.lean` — Exact zero-gap 12-strip partition of `[0.0005, 40]` matching Table 1 (`twelve_strip_zero_gap_cover`), exhaustive 4-regime partition of $r_1 > 0$ (`four_regime_exhaustive_partition`), structured analytic/interval certificate interface `RegimeCertificates`, master refutation assembly (`main_theorem_no_norm_config`), and the unconditional corollary extending Borcea $p = 1$ to Borcea $p = 2$ and Sendov $p = \infty$ (`corollary_p1_implies_p2_and_sendov`).
- **Analytic & Directed-Rounding Steps Remaining in `../paper.tex` and `../verify/`**:
  - Complex-analytic integral/logarithmic estimates (Tao/Schmeisser/Blagovest Sendov contour bounds, $\ln$ Taylor remainders, and saddle-point estimates in Regimes I, III, IV) and the 12-strip C99 IEEE-754 `FE_UPWARD` interval-arithmetic certificate replay in `../verify/` are abstracted cleanly as the four fields of `RegimeCertificates` rather than asserted as global axioms.

## Build & Audit

```bash
lake clean && lake build
lake env lean Audit.lean
```

Full build and `#print axioms` output is recorded in [`lake_build.log`](lake_build.log). All 31 audited flagship theorems depend exclusively on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
