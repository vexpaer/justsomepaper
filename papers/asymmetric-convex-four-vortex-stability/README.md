# Round 70 — Asymmetric convex four-vortex stability

**Author:** Ximing Wang  
**Source folder:** [Round70_Asymmetric_Convex_Four_Vortex](https://drive.google.com/drive/folders/1reLL0YUW4IRyyoBrUX24QIRoCUhGjR4M)

## Result

For the asymmetric convex relative-equilibrium family of the planar four-vortex problem with circulations
\[
\Gamma=(1,1,m,m),\qquad -1<m<0,
\]
the manuscript gives an explicit parameterization, an exact factorization of the full \(8\times8\) rotating-frame characteristic polynomial, a five-regime classification of the nontrivial spectrum, and a positive-real-part root for every parameter value. Its main new claim is universal spectral and linear instability of this asymmetric convex family.

The characteristic polynomial is presented as
\[
\det(\lambda I_8-B)
=\lambda^2(\lambda^2+\omega^2)
\bigl(\lambda^4+p_1(w)\lambda^2+p_0(w)\bigr),
\quad w=t^2+t^{-2}>3.
\]
The quartic discriminant changes sign once, with a bracket
\(3.7321<w_{\rm crit}<3.7322\).

## Priority audit

**Mathematics: 🟡 provisional first.** Hampton–Roberts–Santoprete (2014), §6 and Theorem 6.10, already classify the asymmetric branch and its convexity for \(m<0\). Their count is four labelled configurations, or eight after reflection; the equal-strength label swaps generate the four copies. The new scope here is the stability matrix reduction and spectral/instability classification.

Related prior work:
- [Hampton, Roberts & Santoprete (2014), J. Nonlinear Sci. 24, 39–92, arXiv:1208.4204](https://arxiv.org/abs/1208.4204): existence and classification of the asymmetric convex branch; no stability classification of that branch.
- [Roberts (2013), SIAM J. Appl. Dyn. Syst. 12, 1114–1134, arXiv:1301.6194](https://arxiv.org/abs/1301.6194): general stability framework; detailed four-vortex applications are the symmetric rhombus and isosceles-trapezoid families.
- [Hu, Portaluri & Xing (2019), arXiv:1905.05297](https://arxiv.org/abs/1905.05297): general Morse-index/spectral criteria and symmetric examples; no equivalent analysis of this asymmetric convex branch was located.
- [Ohsawa (2024), arXiv:2406.12144](https://arxiv.org/abs/2406.12144): nonlinear stability results for rhombus relative equilibria, not this asymmetric branch.

The repository's existing [symmetric four-vortex kite project](../roberts-kite-four-vortex-stability/) treats \(\Gamma=(1,1,1,m)\), a different family. Targeted literature and GitHub searches found no earlier equivalent stability classification for the \((1,1,m,m)\) asymmetric convex branch.

**Lean: 🟡 provisional first formalization, scoped to the supplied algebraic core.** GitHub searches found no equivalent Lean development. The supplied archive has 20 modules under the AsymmetricConvexVortex directory, a root aggregator, Lean 4.36.0, and no external Lake packages. The source contains no sorry, admit, or custom axiom declarations; the audit file invokes the Lean axiom printer for the principal results. The supplied report says the build passed; repository CI replays the build and audit.

Formalization scope limits:
1. The project uses its own abstract OrderedField and HasSqrt typeclasses. It does not instantiate them for Lean's concrete real numbers.
2. The characteristic-polynomial factorization and the quartic real/imaginary-part witness are proved separately. The package does not state the final unstable root as an eigenvalue of the \(8\times8\) matrix over \(\mathbb C\).
3. Strict monotonicity and rational sign certificates bracket the unique \(w_{\rm crit}\), but the existence of a real zero via completeness/IVT is not formalized.
4. The parameter map \(m(t)\) is not formally proved onto \((-1,0)\). In ordinary calculus, writing \(x=t^2\), one has
\[
\frac{dm}{dx}=-\frac{2(x^2-1)}{(x^2-x+1)^2}<0,
\]
with endpoint limits \(0\) and \(-1\), so the claimed range follows.
5. The passage from one labelled representative to its permutation/reflection copies is not formalized as a matrix-similarity theorem; HRS's classification supplies the symmetry count.

## Verification

- Python verifier: 4/4 tests pass in the supplied run.
- The Python script includes one vacuous assertion ending in the literal condition "or True"; that assertion contributes no evidence. The numerical characteristic-polynomial checks and exact rational sign certificates are separate checks, not a proof of the universal statement.
- The supplied manuscript is a PDF; no TeX source was included.
- The manuscript also states nonlinear instability; the supplied Lean package does not formalize the unstable-manifold implication from a positive-real-part eigenvalue to nonlinear instability.
- CI builds the supplied Lean project, runs the axiom audit, and executes the Python verifier.

## Files

- paper.pdf — supplied three-page manuscript.
- verify_asymmetric_convex.py — supplied independent numerical/exact-rational verifier.
- lean/round70_asymmetric_convex_lean.zip — supplied Lean project archive.
