# Proof repair status — 2026-12-08

**Research in progress; the main asymptotic theorem is not established by this draft.** No end-to-end Lean verification or independently checked continuum certificate is claimed.

## Repaired
- Theorem 53: replace the incorrect endpoint-maximum argument by the scalar potential g(u)=log(u)-(u²-1)/2 and its two monotonicity regions. This gives an exact three-region estimate; comparison of constants and the series estimate establish the stated scalar bound.
- Correct the complex projection to Re(conj(c/|c|) a), handle a=b directly by majorization, and use Jensen rather than an invalid Cauchy–Schwarz step for the lower bound on s.
- In the large-offset section, the stated bound implies r*s <= 1+2/r, not r²*s <= 1+2/r. This fixes the algebra, but does not by itself recover Theorem 27.
- Three-dimensional certifiers return failure on remaining boxes; the wrapper checks actual completion output; target-domain Python smoke-test failures propagate.
- Lean source: scalar potential, endpoint estimates, three-region bound (with explicit triangle hypotheses), and large-offset scaling. No proof placeholders or added axioms are used in this source. Build status is pending; this is a partial formalization.

## Outstanding obligations (blockers to main theorem)
1. Prove the large-offset regime uniformly for r in [40,n/2], including r proportional to n; sampled quadrature and a few degrees cannot establish uniform bounds. Audit all dependencies on the erroneous r²*s scaling.
2. Prove the variance-sharpened AM–GM hypotheses from actual root/critical-point geometry. The distance variance bound is not implied simply by the centroid offset. Supply the missing auxiliary lemmas (including Theorems 8, 15, 16, 19, 30, 36, 37, 49) with precise hypotheses and proofs.
3. Theorem 21g requires uniform control as t approaches 0 or 1 and r approaches 0; the current O(r³) argument and discrete samples do not supply it. The Gaussian approximation, integration-by-parts constants and other continuum estimates need rigorous bounds.
4. Audit interval code against exact real arithmetic, especially transcendental enclosures, initialization at nonrepresentable decimal endpoints, midpoint rounding and integral weights. Prefer MPFR directed rounding or exact rational Taylor enclosures and independently checked certificates. Successful diagnostics are not a proof.
5. Verify the polynomial-to-scalar reduction and formalize all remaining analytic and certificate bridges before stating a Lean theorem for Borcea itself.

## Lean
`cd lean && lake update && lake exe cache get && lake build`
The pinned toolchain is Lean 4.36.0. The module only targets scalar lemmas; compiling it would not establish the main theorem.
