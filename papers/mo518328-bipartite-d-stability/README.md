# MathOverflow 518328 — D-stability in a structured bipartite sign pattern

**Audit status (2026-12-14):** mathematics 🟡 provisional first-located, scoped result; Lean 🟡 partial first-located formalization.

## Mathematical results

The project addresses the questions in [MathOverflow 518328](https://mathoverflow.net/questions/518328/d-stability-for-a-structured-bipartite-sign-pattern-is-this-characterised).

1. **Signature-pattern counterexamples (Q1).** Two exact rational 4×4 P-matrices give separate failures: an entrywise nonnegative P-matrix that is not positive stable, and a bipartite-sign-pattern P-matrix that is positive stable but not D-stable under a specified positive diagonal scaling.
2. **Weighted Lyapunov diagonal stability (Q3).** A positive diagonal Lyapunov multiplier is a sufficient condition for D-stability; the supplied 2×2 witness shows it is strictly sharper than requiring the unweighted symmetric part to be positive definite. This standard sufficient-condition framework is not claimed as new.
3. **The $Y=I_2$ subfamily (Q2/Q4).** An exact 38-monomial expansion gives a scoped all-positive-diagonal Routh–Hurwitz certificate whenever the stated P-matrix inequalities hold.
4. **Strict separation inside the exact MO incidence family (Q4).** For $Y=P_4=\begin{pmatrix}0&1\\1&1\end{pmatrix}$, $\rho=19/20$, and the stated positive diagonal weights, the exact rational matrix $B_{sep}$ is a P-matrix and D-stable but not Lyapunov diagonally stable. Its 15 principal minors are positive (minimum $249/200000$); the quartic Routh–Hurwitz determinant $\Delta_3(DB_{sep})$ has 38 strictly positive rational coefficients (minimum $351/160000$); a rank-two rational PSD dual certificate has $\operatorname{diag}(B_{sep}X)<0$ and rules out every positive diagonal Lyapunov multiplier.

The all-$D$ D-stability conclusion for $B_{sep}$ follows from the exact polynomial certificate and the quartic Routh–Hurwitz criterion. The independent verifier checks the polynomial and every rational coefficient exactly.

## Priority assessment

- **Proof: 🟡 provisional first-located.** The MathOverflow post already gives a different 5×5 positive-stable/non-D-stable example and cites the classical literature. General D-stability versus diagonal stability separation is prior. The provisional new claim is the explicit rational 4×4 D-stable/non-LDS witness inside the exact incidence family and the scoped $Y=I_2$ identity. Targeted exact-matrix, literature, and GitHub searches found no matching prior witness in this family.
- **Lean: 🟡 partial first-located.** The supplied Lean project formalizes substantial algebraic certificates, but does not prove the complete D-stability statements end to end. See [FORMALIZATION_AUDIT.md](FORMALIZATION_AUDIT.md).
- No claim is made to characterize D-stability for arbitrary incidence matrices or all matrices similar via a signature matrix to nonnegative matrices.

## Formalization and reproducibility

The supplied Lean 4.36.0 bundle has seven source files and 1,559 lines. Its supplied README reports a 16/16 Lake build, zero `sorry`, zero `native_decide`, and only standard core axioms. The exact-rational verifier passes all four test suites.

```bash
python3 -m pip install sympy
python3 verify_mo518328.py
unzip -q original_submission_bundle.zip -d original-source
cd original-source && lake build
```

The original submitted bundle is preserved verbatim as `original_submission_bundle.zip`. Its embedded README and submitted manuscript overstate the Lean coverage; the corrected manuscript source and this repository's audit supersede those claims.

## Files

- [Corrected manuscript source](paper.tex)
- [Exact-rational verifier](verify_mo518328.py)
- [Original submitted Lean/source bundle](original_submission_bundle.zip)
- [Formalization coverage audit](FORMALIZATION_AUDIT.md)
- [Priority audit](PRIORITY.md)
- [CI workflow](../../.github/workflows/mo518328-bipartite-d-stability-lean.yml)
- [CI-gated release](https://github.com/vexpaer/justsomepaper/releases/tag/mo518328-bipartite-d-stability-v1.0.0)


## Unreleased continuation: complete-incidence sharp size boundary (2026-12-31)
[Manuscript](complete-incidence-p0-boundary/). For complete incidence, exact principal-minor test; D-stability iff P₀ and nonsingular when either side is singleton. Positive-stable P-matrices fail D-stability for every pair of sizes ≥2, with rational 4×4 witness and explicit larger-size extension. 3,553 exact supporting assertions, no new Lean or release. Parent provisional P/62 (16/17/10/12/4/3).
