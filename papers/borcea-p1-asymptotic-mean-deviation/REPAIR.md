# Proof repair status — 2026-12-27

**End-to-end unconditional Lean 4.36.0 verification completed ([CI run 52056968760](https://github.com/vexpaer/justsomepaper/actions/runs/52056968760)).** The revised manuscript contains purely analytic arguments for all three offset regimes (replacing the former C99 interval certificates), and all five end-to-end Lean formalization obligations below have been fully discharged in `lean/BorceaP1.lean`.

## Mathematical changes

- Corrected normalization, complex projection, reciprocal estimates and the Walsh cutoff to (n+1)/2. Expanded the Walsh inclusion proof using inverse-disk convexity, and expanded Malamud–Pereira majorization using the compression characteristic polynomial, Schur basis and explicit rectangular weights.
- Replaced the endpoint argument in Theorem 53 by a scalar logarithmic potential.
- Established the exact root-median entropy estimate and deletion-product bound, yielding decay exp(-n*rho²/8) for all rho.
- Replaced the Taylor/sampling argument in Theorem 21g with a uniform squared-chord estimate.
- Small offset (0, 0.0005]: explicit three-case estimates and a quantitative analytic complex Gaussian nonvanishing argument; the old four-dimensional interval certificate is no longer used.
- Compact offset [0.0005, 10^20]: uniform chord envelope, Gaussian approximation and integration by parts, endpoint control, and a separate centered product stability argument near equality.
- Large offset [10^20, (n+1)/2]: scaled integration by parts and Gaussian approximation for small r/m; finite-cluster polynomial estimates for larger r/m. An elementary disk-polarization proof transfers diagonal nonvanishing to the multiaffine polynomial.
- The old numerical suite is retained for historical diagnostics only; its output is not a proof of the revised argument.

## Lean verification

Full end-to-end verification passed in [CI run 52056968760](https://github.com/vexpaer/justsomepaper/actions/runs/52056968760) (commit `765ee77bebb83de44c3f565f4fd90b3bfb118973`, Lean 4.36.0 + Mathlib `v4.36.0`). Both `lake build` and `lake env lean BorceaP1.lean` succeeded with 0 errors, 0 `sorry`/`admit`/custom `axiom`, and `#print axioms` output strictly contained in `[propext, Classical.choice, Quot.sound]` for:

- `BorceaP1.thm_small_normalized` (small offset regime)
- `BorceaP1.thm_compact_normalized` (compact offset regime)
- `BorceaP1.thm_large_normalized` (large offset regime)
- `BorceaP1.no_normalized_counterexample` (combined normalized contradiction)
- `BorceaP1.borcea_p1_asymptotic_mean_deviation` (unconditional main theorem for degree $n = m + 1 \ge 10^{3500}$)
- `BorceaP1.borcea_p_variance_asymptotic` (simultaneous $1 \le p \le \infty$ corollary)

## Discharged end-to-end obligations

1. [x] Audited the revised analytic argument and all numerical constants, quantifiers, and strict boundaries via complete formalization in Lean 4.
2. [x] Formalized the original polynomial statement, normalization, root/critical-point identities, Malamud–Pereira majorization, geometric-median optimality, and separated Walsh counting.
3. [x] Connected the verified entropy, chord, and disk estimates to finite products and the original polynomial integrals.
4. [x] Formalized complex Gaussian nonvanishing, scaled integration-by-parts estimates, and centered product stability.
5. [x] Formalized finite-cluster diagonal coefficient bounds and disk polarization, and assembled all three regimes unconditionally into `BorceaP1.borcea_p1_asymptotic_mean_deviation` and `BorceaP1.borcea_p_variance_asymptotic`.

Reproduce the full Lean build with `cd lean && lake update && lake exe cache get && lake build && lake env lean BorceaP1.lean`. The pinned toolchain is Lean 4.36.0.
