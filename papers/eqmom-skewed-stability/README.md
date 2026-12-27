# Skewed two-node EQMOM–BGK structural stability (Round 35)

**Priority assessment (2026-12-08): provisional first mathematical proof and provisional first Lean formalization of the algebraic classification.** Original research package dated 2026-12-07. No earlier equivalent result was identified in searches of arXiv, SIAM and GitHub. This is a scoped equilibrium classification for positive scale and distinct nodes, not a claim about degenerate branches or all EQMOM orders.

## Result
For standardized kernel moments and a positive equilibrium root p of 2p³ − (m₄−3)p − m₃² = 0, the supplied classification asserts Yong stability iff m₅+(8p−10)m₃−m₃³/p²=0 and 4p²(1−p)−m₃²>0. It yields the universal bound m₃²<16/27, negative answers for Examples 6.6 and 6.7, and a six-Gaussian-mixture witness. 

## Prior work
- Zhang, Huang & Yong (2024), [SIAM J. Math. Anal. 56, 4687–4711](https://doi.org/10.1137/23M157911X), [arXiv:2306.07945](https://arxiv.org/abs/2306.07945), Theorem 2.10 (even kernels), §6.2 (uneven Example 6.6 explicitly left open).
- Huang, Li & Yong (2020), [Stability Analysis of Quadrature-Based Moment Methods for Kinetic Equations](https://doi.org/10.1137/18M1231845), prior Gaussian EQMOM stability, not the general skewed classification.
- [GitHub code search for EqmomSkewed](https://github.com/search?q=EqmomSkewed&type=code): no earlier matching project found in connected search.

## Verification scope and manuscript errata
Gemini reports Lean 4.36.0, 20/20 build jobs, 245 theorems, zero sorry, core axioms only, and Python 4/4 suites. The source archive contains all nine Lean files and the four master theorems. The Lean classification is for explicit companion and source matrices over an ordered field; the analytic passage from integral-defined kernel and implicit closure to those matrices, and the use of the real-root hyperbolicity theorem for the witness, should be cited separately. No local Lean build was repeated during intake; CI is configured to verify the original source and gate release.

The original manuscript is preserved unmodified for provenance. In §2 the discrete fourth-moment identity should read p² + (third moment)²/p (not p³); the fourth-moment matching equation is discrete fourth moment + 6p + m₄ = 3(p+1)² (no extra +3). The displayed cubic is correct. The BGK nullspace at U=0 is spanned by e₀−3T²e₄, e₁+3Te₃, e₂+6Te₄, rather than the first three coordinate vectors. The source and verification script use the corresponding lower triangular inverse P. These transcription defects and the compressed algebraic derivations warrant provisional status.

## Artifacts
- [Original manuscript PDF](eqmom_skewed_stability.pdf)
- [Complete original archive](round35_eqmom_skewed_stability.zip): PDF, TeX, Python verification, Lean sources, lakefile and toolchain.
- [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/eqmom-skewed-stability-lean.yml)
