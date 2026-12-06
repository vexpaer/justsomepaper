# CKO 2024 — Symmetric logarithmic spiral vortex sheets

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Priority:** mathematics 🟡 provisional first proof · Lean 🟡 provisional first formalization  
**Repository section:** papers/ (the proof and Lean formalization are both claimed first; therefore there is one paper entry, not a duplicate formalizations/ entry).

## Result

This package studies the almost-everywhere non-collinearity conjecture stated immediately after Eq. (1.11) in:

Tomasz Cieślak, Piotr Kokocki, and Wojciech S. Ożański, “Linear Instability of Symmetric Logarithmic Spiral Vortex Sheets,” *Journal of Mathematical Fluid Mechanics* **26** (2024), Article 21.

- [Original arXiv paper](https://arxiv.org/abs/2305.08764)
- [Journal DOI](https://doi.org/10.1007/s00021-023-00847-y)

The original paper's Eq. (1.11) is the geometric non-collinearity condition. The authors conjecture immediately afterward that it holds for almost all admissible parameters. Their paper proves the condition in a restricted asymptotic regime (large spiral parameter and frequency near the critical value).

For \(M\geq 3\), \(a>0\), and logarithmic frequency \(\alpha\), define
\[
F_M(a,\alpha)=\operatorname{Im}\!\left(
\overline{b_0(a)-b^-(a,\alpha)}\,
(b_0(a)-b^+(a,\alpha))
\right).
\]
The new manuscript establishes:

1. **Known spectral criterion, formalized.** If \(F_M(a,\alpha)\ne 0\), the \(2\times2\) matrix in CKO (2024), Eq. (1.17), has an eigenvalue with positive real part. This recovers the original paper's criterion and is not counted as a new mathematical result.
2. **Explicit high-frequency bound.** For every \(M\geq3\), \(a>0\), and \(\alpha\geq\alpha_0(a,M)\),
   \[
   F_M(a,\alpha)<-\frac{\alpha}{2}<0,
   \]
   where
   \[
   \alpha_0(a,M)=1+\frac1a+
   \left(1+\frac1a\right)\left(1+\frac{M(1+a^2)}{6a}\right)
   +\frac{2M^2(1+a^2)^2}{a^4}.
   \]
3. **Finite exceptional set.** For every fixed \(M\geq3\) and \(a>0\), the set
   \[
   \{\alpha\geq0:F_M(a,\alpha)=0\}
   \]
   is finite, hence has one-dimensional Lebesgue measure zero.
4. **Sharpness.** For every \(M\geq3\), there exist \(a>0\) and an admissible \(\alpha_*>1/(2a)\) with \(F_M(a,\alpha_*)=0\). Thus non-collinearity is not universal.

The fixed-\(a\) finite-zero theorem is stronger than an almost-everywhere-in-\(\alpha\) statement. The explicit formula is jointly continuous on the parameter domain (including its finite extension at \(\alpha=1/(2a)\) for \(M\geq3\)); the corresponding two-parameter almost-everywhere statement follows by measurability and Fubini. The current Lean main theorem formalizes the fixed-\(a\) finiteness result; it does not separately formalize the Fubini step.

## Proof and verification

- proof-bundle.zip contains the complete English manuscript source, the pure Lean 4.36.0 project, and the independent Python verifier.
- The Lean project contains 6,287 lines across seven source files and 283 theorem/lemma declarations, as reported by the supplied package.
- The Lean source has no sorry, admit, or custom axiom declarations; the supplied package reports only the standard Lean axioms propext, Classical.choice, and Quot.sound.
- The Python verifier was run during review: 720 spectral-instability parameter tuples and 210 high-frequency-bound parameter points passed, together with the numerical zero-bracketing and critical-frequency checks. These numerical tests are supplementary; the universal claims are supported by the Lean development.
- The CI workflow builds the supplied Lean project, prints the axiom dependencies of the four main theorems, rejects unfinished/custom axioms, and runs the Python verifier.

**Physical scope:** the algebraic matrix implication is formalized for the displayed matrix parameters. Its interpretation as a physical Alexander spiral solution still inherits the compatibility relation on \(a,\mu,g\) in the original CKO paper.

## Priority

Both mathematical and Lean priority are **provisional**. Targeted literature, arXiv, and GitHub searches on 2026-12-04 found no earlier equivalent proof of the three new results and no earlier public Lean implementation. See [PRIORITY.md](PRIORITY.md) for the search scope and prior-work distinctions.

## Files

- [Manuscript PDF](manuscript.pdf)
- [Complete proof bundle: LaTeX, Lean 4.36.0, and Python](proof-bundle.zip)
- [Lean CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/cko2024-spiral-vortex-sheets-lean.yml)
- [Versioned release](https://github.com/vexpaer/justsomepaper/releases/tag/cko2024-spiral-vortex-sheets-v1.0.0)
