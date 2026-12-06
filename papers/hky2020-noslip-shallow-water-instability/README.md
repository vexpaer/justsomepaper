# HKY no-slip bottom-at-rest instability

[Current manuscript source](manuscript.tex) · [PDF](paper.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

[Manuscript PDF](paper.pdf) · [Complete source bundle](original.zip) · [Priority review](PRIORITY.md) · [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/hky2020-noslip-shallow-water-instability.yml) · [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/hky2020-noslip-shallow-water-instability-v1.0.0)

## Main results

This project supplies an all-order proof for the no-slip, bottom-at-rest equilibrium instability problem studied by Huang, Koellermeier and Yong (HKY). The original paper gives numerical unstable examples for N=1,2 and says the general proof for N≥3 is beyond its scope.

Let \(S_2=\sum_{j=1}^N\alpha_j^2/(2j+1)\), \(c_{\mathrm{eff}}^2=gh+3S_2\), and \(\mathrm{Fr}_{\mathrm{eff}}=|u_m|/c_{\mathrm{eff}}\).

1. **HSWME and β-HSWME:** at bottom-at-rest equilibria with \(\alpha_1=0\), instability at every \(\xi\ne0\) occurs exactly when \(\mathrm{Fr}^2=u_m^2/(gh)>1\). For \(\mathrm{Fr}^2\le1\), every eigenvalue has nonpositive real part.
2. **General SWLME:** at every bottom-at-rest equilibrium and every N≥1, instability at every nonzero wavenumber occurs exactly when \(1/2<\mathrm{Fr}_{\mathrm{eff}}<1\). Outside this interval, every eigenvalue has nonpositive real part.
3. **Quadratic equilibrium:** for \(u(\zeta)=6u_m(\zeta-\zeta^2)\), N≥2, the exact SWLME window is
   \[
   \boxed{\frac5{17}<\mathrm{Fr}^2<\frac52}.
   \]
   The upper endpoint is \(5/2\), not \(2/5\), by direct substitution into the general SWLME criterion.
4. **Simultaneous instability:** for every N≥2, all three models are unstable at every \(\xi\ne0\) whenever \(1<\mathrm{Fr}^2<5/2\). For N=1, all three models coincide and the exact threshold is \(\mathrm{Fr}^2>1/3\).

The proof reduces the \((N+2)\times(N+2)\) Fourier relaxation pencil to N−1 neutral modes and one complex cubic. A denominator-cleared Hermite sum-of-squares identity proves the stable side; an explicit one-dimensional intermediate-value argument proves existence of a growing root on the unstable side. The manuscript also derives an \(O(N^{-4})\) asymptotic growth rate.

## Lean and numerical verification

The supplied original.zip preserves the complete Lean 4.36.0 project, LaTeX source, and Python verifier. The Lean project has no Mathlib or other Lake packages; it contains 5,265 Lean lines and 248 theorem/lemma declarations. A source audit finds no sorry, admit, explicit axiom declaration, or native_decide. The supplied package README reports a clean lake build (12/12 jobs); the repository CI repeats the build and audits the main theorem axioms.

The Lean theorem statements are generic over a custom CompleteOrderedField R interface. The bundle does not provide a concrete instance for Lean's real-number type, so the formal artifact verifies the abstract complete-ordered-field theorem rather than a separate concrete Real instantiation.

The Python verifier imports NumPy and checks the original N=1,2 benchmarks, the Hermite identity, thresholds, eigenvector residuals, and large-N asymptotics. It passed when run during preparation.

### Reproduce

~~~bash
unzip original.zip -d extracted
cd extracted/lean_hky2020
lake build
cd ../..
python3 -m pip install numpy
python3 extracted/verify_hky2020.py
~~~

## Prior work

Huang, Koellermeier and Yong, *Mathematical Methods in the Applied Sciences* **45** (2022), no. **10**, 6459–6480, [DOI 10.1002/mma.8180](https://doi.org/10.1002/mma.8180), [arXiv:2011.08571](https://arxiv.org/abs/2011.08571). The arXiv v1 text explicitly leaves the general N≥3 proof open. Targeted literature and public-code searches on 2026-12-06 found no equivalent all-order proof or Lean formalization. The existing [2D-GHSWME arbitrary-order hyperbolicity project](../ghswme-global-hyperbolicity/) studies a distinct transport-hyperbolicity question. See [PRIORITY.md](PRIORITY.md). Both priority assessments are provisional, not claims of peer review or certified worldwide precedence.

## Files

- paper.pdf — seven-page manuscript.
- original.zip — full source bundle, including LaTeX, four Lean modules, root import, Lake configuration, and verify_hky2020.py.
