# Proof repair status — 2026-12-08

**Analytic proof candidate; independent audit and end-to-end Lean formalization pending.** The revised manuscript now contains analytic arguments for all three offset regimes. It does not rely on the former C99 interval certificates. This status is not a claim that the main theorem is Lean-verified.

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

The latest independently observed successful full build of the partial core is commit `acd8b27d823571fab286a10e21d3ae40174b5ffc`, [CI run 48066786951](https://github.com/vexpaer/justsomepaper/actions/runs/48066786951). This verifies the complex squared-chord identity, two/three-power disk gap and uniform chord envelope in addition to the scalar and entropy core. Printed theorem dependencies are only propext, Classical.choice and Quot.sound. The new root-deviation lemma also has clean printed dependencies in run 48092279568 (the full build at that revision failed elsewhere). Subsequent bridge additions include finite complex products, actual polynomial derivative evaluation, inverse-disk averaging and Walsh disk inclusion, compression-weight majorization, and an exact BorceaTarget proposition definition. Their corrected builds must be checked separately; a proposition definition is not a proof.

## Remaining end-to-end obligations

1. Independently audit the revised analytic argument and its numerical constants, including all quantifiers and strict boundaries.
2. Formalize the original polynomial statement, normalization, root/critical-point identities and majorization, geometric-median optimality, and separated Walsh counting.
3. Connect the verified entropy, chord and disk estimates to finite products and the original polynomial integrals.
4. Formalize complex Gaussian nonvanishing (contour rotation, reflection, sine pairing, real moments), scaled integration-by-parts estimates and centered product stability.
5. Formalize finite-cluster diagonal coefficient bounds and disk polarization, then assemble all three regimes into the actual Borcea theorem without unproved premises, sorry or custom axioms.

Reproduce the partial Lean build with `cd lean && lake update && lake exe cache get && lake build`. The pinned toolchain is Lean 4.36.0. No full-theorem badge, release or verified rating upgrade should be made until the obligations above are discharged.
