# Round 74 — priority and scope audit

## Decision

- **GitHub destination:** papers/round74-odd-extended-gramian-obstruction/ (paper entry, not formalizations/).
- **Mathematical priority:** 🟡 provisional for the strengthened statements only.
- **Lean priority:** 🟡 partial extension only; not the first formalization of the original closure.
- **Release:** provisional round74-odd-extended-gramian-obstruction-v1.0.0, gated on repository CI.

## Prior art

| Claim | Prior evidence | Consequence |
|---|---|---|
| Odd Extended Gramian closure can be non-hyperbolic | Habscheid, RWTH Aachen M.Sc. thesis (March 2026), §2.4.2 and Appendix A, gives an \(M=3\) bimodal counterexample with a non-real conjugate pair. | Broad “first refutation” claim is false. |
| \(M=3\) centered equilibrium | DeepMind OddClosures.lean proves \(P_4=z^4\) and non-diagonalizability of the equilibrium flux Jacobian. | Not a new \(M=3\) equilibrium result. |
| \(M=5\) centered equilibrium | DeepMind OddClosures.lean proves \(P_6=(z^2-1)(z^4-3)\) and failure of weak hyperbolicity. | Not a new \(M=5\) equilibrium result. |
| General centered-equilibrium characteristic polynomial | DeepMind OddClosures.lean proves the all-order factorization involving \(\mathrm{He}_{n+1}+\frac{n(n+1)}2\mathrm{He}_{n-1}\). | The polynomial identity itself is prior. |
| Uniform non-splitting for every \(n\ge3\) | No matching all-order root-obstruction theorem located in the searched literature/repositories. The prior Lean identity supplies the polynomial formula, but not this Newton-identity conclusion. | 🟡 Provisional new mathematical corollary. |
| Full shifted-Maxwellian Schur-complement formula | No matching formula located. The corrected expression is derived directly from the closure relation. | 🟡 Provisional new result, with parameter restriction stated exactly. |
| \(M=3\) skewness family | Habscheid and DeepMind already provide isolated \(M=3\) counterexamples; the DeepMind witness lies at \(u=(1,0,1,1)\). | 🟡 The all-\(s\) family and parameter dichotomy are the candidate extension. |

## Correction to the submitted draft

The submitted draft claimed \(\sigma_{n-1,n}=0\) and a \(\chi\)-independent negative Schur complement on the entire Maxwellian orbit. This is false for shifted Maxwellians. For \(M=3\), \(\rho=v=\theta=1\), \(\chi=1/2\), Eq. (78) gives \(u_4^{\mathrm{clos}}=6\), \(p_2(c)=c^2-2c\), and \(\sigma_{2,2}^{\mathrm{clos}}=u_4-2u_3=-2\), not the claimed \(-1\).

The corrected formula is
\[
\sigma_{n,n}^{\mathrm{clos}}
=\rho n!\theta^{n-1}\left[-\frac{n-1}{2}\theta+
\left(n\chi-\frac{n+1}{2}\right)v^2\right].
\]
It is negative on the full Maxwellian orbit for \(\chi\le(n+1)/(2n)\), including the unique gauge-invariant parameter \(\chi_*=(n+1)/(2n)\). For \(v=0\), it is negative for every \(\chi\). The manuscript and Python verifier have been corrected accordingly. The Drive source folder is preserved unchanged as the submitted original.

## Lean audit

Gemini reported Lean 4.36.0, pure Init, lake build 16/16, zero sorry, zero native_decide, and no custom axioms. The supplied package's source inspection shows it formalizes algebraic cores but not the full mathematical bridge: ptilde and the centered Schur-complement expression are defined from the derived formulas rather than derived from the YOT closure; the \(M=3\) Jacobian coefficients are hard-coded rather than obtained by formal differentiation; the generic-\(\chi\) \(s_0(\chi)\) existence argument and a concrete real-number instance are absent. The pre-existing DeepMind development is the first formalization of the original closure and its \(M=3/M=5\) counterexamples. This submission is not eligible for a Lean-only formalizations/ entry.

## Reproducibility

CI runs lake build, the four-suite SymPy verifier, and LaTeX compilation. The release is a prerelease because priority for the strengthened all-order/orbit statements remains provisional.
