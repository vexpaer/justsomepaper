# Round 74 — YOT odd Extended Gramian obstruction

**Status:** mathematics 🟡 provisional first for the strengthened all-order/orbit statements; Lean 🟡 partial algebraic extension. This is the Yilmaz–Oblapenko–Torrilhon Extended Gramian closure, not the Morin–McDonald closure studied in [odd-moment-hyperbolicity](../odd-moment-hyperbolicity/).

## Results in scope

1. At the centered Gaussian equilibrium, the nontrivial characteristic-polynomial factor
   \[
   \widetilde p_{n+1}=\mathrm{He}_{n+1}+\frac{n(n+1)}2\mathrm{He}_{n-1}
   \]
   does not split over a linearly ordered field for every \(n\ge3\) (\(M=2n-1\ge5\)). The \(M=3\) equilibrium polynomial is \(z^4\); its non-diagonalizability is prior Lean work.
2. For a Maxwellian \((\rho,v,\theta)\), the corrected Schur-complement formula is
   \[
   \sigma_{n,n}^{\mathrm{clos}}
   =\rho n!\theta^{n-1}\left[-\frac{n-1}{2}\theta+
   \left(n\chi-\frac{n+1}{2}\right)v^2\right].
   \]
   It is negative on the full orbit for \(\chi\le(n+1)/(2n)\), in particular at the unique gauge-invariant parameter \(\chi_*=(n+1)/(2n)\). At \(v=0\), it is negative for every \(\chi\).
3. For \(M=3\), the family \(u(s)=(1,0,1,s)\) has the stated exact discriminant/non-real-spectrum criteria.
4. The Hermite root comparison gives a conditional explanation of the source paper's reported equilibrium root pattern; it does not establish what the authors' numerical implementation did.

## Prior art and priority scope

- Jan Ole Habscheid's March 2026 RWTH Aachen thesis, Section 2.4.2 and Appendix A, already gives an \(M=3\) bimodal counterexample to hyperbolicity of the original odd Extended Gramian closure: [thesis PDF](https://publications.rwth-aachen.de/record/1035026/files/1035026.pdf).
- Google DeepMind's public [formal-papers-2024 Lean file](https://github.com/google-deepmind/formal-papers-2024/blob/6af5c481513fba8bee15b96472b1d1a729a26fbb/arxiv/2407.05894/Papers/arxiv_2407_05894/OddClosures.lean), committed 2026-12-05, already formalizes the original closure, the \(M=3\) equilibrium polynomial/non-diagonalizability, the \(M=5\) equilibrium non-real spectrum, and the all-order equilibrium characteristic-polynomial formula.
- Therefore this project does **not** claim the first odd-order counterexample, the first \(M=3/M=5\) equilibrium refutation, or the first Lean formalization. Its provisional priority claim is restricted to the uniform \(n\ge3\) non-splitting corollary, the corrected shifted-Maxwellian Schur-complement formula, and the full \(M=3\) skewness-family extension.

## Formalization scope

The supplied Lean 4.36.0 package is Init-only, seven modules and 2,279 lines. Gemini reported lake build 16/16, zero sorry, zero native_decide, and no custom axioms; CI replays the build. The Lean files formalize the algebraic coefficient/Newton obstruction, Hermite identities, cubic algebra, and the sign of the centered Schur-complement expression. They do not yet formalize the derivation of the general closure polynomial from the Gramian matrix formula, the actual flux-Jacobian differentiation, the corrected shifted-orbit formula, the continuity argument producing \(s_0(\chi)\), or a concrete \(\mathbb R\) instance for the custom ordered-field class. The Lean artifact is therefore partial and is not a first formalization of the original closure.

## Verification

- verify_odd_gramian.py: four symbolic verification suites; the corrected shifted-orbit formula is checked for \(n=2,\ldots,6\), including the counterexample \(M=3,\rho=v=\theta=1,\chi=1/2\).
- The corrected LaTeX source compiles to a five-page PDF in CI.
- The original Drive folder is archived unchanged; the repository manuscript is the corrected version after the priority and shifted-orbit audit.

The release PDF is attached to [the provisional GitHub release](https://github.com/vexpaer/justsomepaper/releases/tag/round74-odd-extended-gramian-obstruction-v1.0.0) after CI succeeds.
