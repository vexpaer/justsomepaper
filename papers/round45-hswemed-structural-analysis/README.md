# Round45 — HSWEMED odd-order defectivity and the A₂ symmetrizer

**Mathematical priority:** 🟡 provisional first, narrowly scoped to a density-contrast-dependent defectivity criterion for the regularized HSWEMED transport matrix.

**Lean priority:** 🟡 provisional first for the formalized algebraic components. The supplied Lean 4.36.0 build report says 18/18 jobs passed; this repository adds an independent CI replay.

## Accepted result scope

The source paper already gives the regularized HSWEMED transport matrix and its characteristic-polynomial factorization. For odd moment order N, the matrix A₂ has a nonzero alternating null vector. The new kernel argument shows that, under

\[
gh\ne0,\quad \alpha_1\ne0,\quad \beta\ne0,\quad
\frac{2}{3}\alpha_1u_m+gh\delta_q\sigma_N\ne0,
\]

the eigenspace of \(\widetilde A_{ED}\) at \(\lambda=u_m\) has dimension at most one. Combining this with the source paper's characteristic-polynomial factorization gives algebraic multiplicity at least two, hence a defective eigenvalue.

The justified conclusion is **a nontrivial Jordan block of size at least two**. The supplied report's stronger wording “an exact 2×2 Jordan block” is not established: the algebraic multiplicity is only bounded below, not shown to equal two.

The second accepted result is the explicit positive diagonal symmetrizer

\[
D_2=\operatorname{diag}\!\left(\frac{(j+1)(j+2)}{2j+3}\right)_{j=0}^{N-1},
\qquad D_2A_2=(D_2A_2)^T,
\]

together with invertibility of A₂ for even N when \(\alpha_1\ne0\).

## Prior work

- Parvin, Samaey and Koellermeier, [arXiv:2505.22278v3](https://arxiv.org/abs/2505.22278v3), already identifies the odd-order repeated characteristic speed and describes the corresponding HSWEMED system as weakly hyperbolic. Its Appendix C derives dissipative energy balances only for SWEMED0 and SWEMED1. The paper explicitly leaves additional concentration moments as future work.
- Verbiest and Koellermeier, [arXiv:2302.07952](https://arxiv.org/abs/2302.07952), use the same tridiagonal A₂ block in an axisymmetric shallow-water moment model. Their Remark 3.5 records algebraic multiplicity two for odd order and leaves the general geometric-multiplicity question open. That is a different model; it does not establish the density-contrast defectivity result for HSWEMED.
- The explicit diagonal scaling is a standard Jacobi-matrix symmetrization mechanism. No earlier identical formula for this HSWEMED indexing was located; its priority claim is therefore narrow and provisional.

## Scope exclusions: Theorems 3 and 4

The supplied report's concentration-moment and energy claims are retained as exploratory material, not accepted as completed results.

- **Theorem 3:** the Lean code proves algebraic properties of a candidate tridiagonal concentration block and a separately defined cubic discriminant. It does not derive a complete concentration-moment PDE/Galerkin system from the source model, prove that the cubic is the characteristic polynomial of that full system, or connect the odd-order kernel result to the stated pressure regularization. The reported critical value \(\delta_{\mathrm{crit}}\approx0.5014537\) is numerical, not a formally isolated unique root.
- **Theorem 4:** the Lean theorem proves nonnegativity of its defined energy expression and nonpositivity of two defined dissipation terms. It does not prove the PDE energy balance or the claimed all-order Legendre integral identity. The supplied energy omits the \(g h_b^2/2\) term present in the source paper's \(g(h+h_b)^2/2\) potential energy. It should not be described as a general-N energy-balance theorem.
- **Constant-density branch of Theorem 1:** the Lean main theorem proves that the pure concentration vector is an eigenvector; it does not formalize the existence of the claimed second independent eigenvector.

## Lean coverage

The archive contains eight Lean source files and 2,321 source lines (excluding lakefile.lean). A direct declaration count finds 153 explicit theorem/lemma declarations; the supplied README's count of 167 is not reproduced by that count. The source reports Lean 4.36.0, lake build 18/18, no sorry, native_decide, or custom axioms. The CI workflow replays the build, checks forbidden markers, audits the four exported theorem statements with #print axioms, and runs the Python verifier.

Formalization coverage is narrower than the four theorem headings:
- Theorem 1 formalizes the alternating null vector, the kernel-uniqueness argument, and the pure-concentration eigenvector. It does not formalize the source characteristic-polynomial factorization or an exact Jordan decomposition.
- Theorem 2 formalizes the positive weights, bilinear symmetrization, and even-order injectivity.
- Theorem 3 formalizes the candidate block's symmetrization/injectivity and the polynomial discriminant inequalities, not the full model derivation.
- Theorem 4 formalizes the stated algebraic inequalities, not the PDE energy balance.

## Artifacts

- [Original technical report](round45_hswemed_moments.pdf) — retained verbatim; read this scope audit before relying on its four-theorem headline.
- [Lean 4.36.0 source bundle](Round45_HSWEMED_Moments_Lean.zip)
- [Python symbolic/numerical verifier](verify_hswemed_moments.py)
- [Detailed priority and scope audit](PRIORITY_AUDIT.md)
- [Release notes](RELEASE_NOTES.md)

The repository entry is a provisional, scoped intake. It does not claim that all four headings in the supplied report are fully proved or fully formalized.
