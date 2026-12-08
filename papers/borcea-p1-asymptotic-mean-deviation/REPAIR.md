# Proof repair status — 2026-12-08

**Research in progress; the main asymptotic theorem is not established by this draft.** No end-to-end Lean verification or independently checked continuum certificate is claimed.

## Repaired
- Theorem 53: replace the incorrect endpoint-maximum argument by the scalar potential g(u)=log(u)-(u²-1)/2 and its two monotonicity regions. This gives an exact three-region estimate; comparison of constants and the series estimate establish the stated scalar bound.
- Correct the complex projection to Re(conj(c/|c|) a), handle a=b directly by majorization, and use Jensen rather than an invalid Cauchy–Schwarz step for the lower bound on s.
- In the large-offset section, the stated bound implies r*s <= 1+2/r, not r²*s <= 1+2/r. This fixes the algebra, but does not by itself recover Theorem 27.
- Three-dimensional certifiers return failure on remaining boxes; the wrapper checks actual completion output; target-domain Python smoke-test failures propagate.
- Lean scalar potential, endpoint estimates, three-region bound and corrected large-offset scaling: CI passed at f989ba91b59afb0ce6e645a327c315b7276825c2 (run 48059955364), with only propext, Classical.choice and Quot.sound for the printed principal theorems. Additional exact-constant, interpolation and reciprocal-radius lemmas are on the development branch; their build is pending.
- Theorem 21g: replace the nonuniform Taylor/sampling argument with squared-norm interpolation and a quantitative logarithmic tangent bound, valid for every t in [0,1] and r in (0,0.0005].
- Theorem 8: derive a stronger decay exp(-n*rho^2/8) from root geometric-median directional optimality and entropy bounds on the product excluding any single root. This avoids assuming critical-point distance variance follows from a centroid offset.
- Geometric feasibility: give pointwise and averaged reciprocal bounds, and treat r=1 separately from the bound with denominator 1-r.

## Outstanding obligations (blockers to main theorem)
1. Prove the large-offset regime uniformly for r in [40,n/2], including r proportional to n; sampled quadrature and a few degrees cannot establish uniform bounds. Audit all dependencies on the erroneous r²*s scaling.
2. Theorem 8 has a new analytic proof; independently formalize its root-median and product bridges. Supply remaining missing auxiliary lemmas (including Theorems 15, 16c/16g, 19, 30, 36, 37, 49) with precise hypotheses and proofs.
3. Theorem 21g now has a uniform analytic proof. The Gaussian approximation, integration-by-parts constants and other continuum estimates in Theorem 54 still need rigorous bounds and Lean bridges.
4. Audit interval code against exact real arithmetic, especially transcendental enclosures, initialization at nonrepresentable decimal endpoints, midpoint rounding and integral weights. Prefer MPFR directed rounding or exact rational Taylor enclosures and independently checked certificates. Successful diagnostics are not a proof.
5. Verify the polynomial-to-scalar reduction and formalize all remaining analytic and certificate bridges before stating a Lean theorem for Borcea itself.

## Lean
`cd lean && lake update && lake exe cache get && lake build`
The pinned toolchain is Lean 4.36.0. The module only targets scalar lemmas; compiling it would not establish the main theorem. The first scalar build is verified; later additions must be checked separately.
