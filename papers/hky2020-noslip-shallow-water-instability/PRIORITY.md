# Priority review — HKY no-slip bottom-at-rest instability

**Date:** 2026-12-06  
**Mathematical priority:** 🟡 provisional first all-order proof  
**Lean priority:** 🟡 provisional first formalization

## Prior problem

Qian Huang, Julian Koellermeier and Wen-An Yong, “Equilibrium Stability Analysis of Hyperbolic Shallow Water Moment Equations,” *Mathematical Methods in the Applied Sciences* 45(10) (2022), 6459–6480, [DOI](https://doi.org/10.1002/mma.8180), [arXiv:2011.08571](https://arxiv.org/abs/2011.08571).

The original arXiv v1 no-slip bottom-at-rest discussion gives numerical unstable examples for N=1,2. It then says that for N≥3 the quadratic equilibrium \(u(\zeta)=6u_m(\zeta-\zeta^2)\) is likely unstable, but a general proof is beyond the authors' reach. The arXiv HTML labels that discussion §3.4; the supplied summary calls it §3.3. The mathematical target is the same.

## New contributions

- General-N determinant-free reduction of the Fourier relaxation pencil to neutral modes plus one complex cubic.
- Sharp root-location dichotomy for the cubic, using a denominator-cleared Hermite sum-of-squares identity and an explicit IVT construction.
- Exact HSWME/β-HSWME threshold \(\mathrm{Fr}^2>1\) at bottom-at-rest equilibria with \(\alpha_1=0\).
- Exact SWLME criterion \(1/2<\mathrm{Fr}_{\mathrm{eff}}<1\) for arbitrary bottom-at-rest equilibria.
- Exact quadratic SWLME interval \(5/17<\mathrm{Fr}^2<5/2\), with simultaneous instability in all three models for \(1<\mathrm{Fr}^2<5/2\), all N≥2.

The quadratic upper endpoint is \(5/2\). It follows from \(\mathrm{Fr}_{\mathrm{eff}}^2=\mathrm{Fr}^2/(1+3\mathrm{Fr}^2/5)\); the alternative \(2/5\) in one supplied summary is a transcription error.

## Search evidence

Targeted searches on 2026-12-06 covered the original arXiv abstract/full text, publisher DOI page, scholarly-index results for the exact title and no-slip N≥3 problem, and public GitHub code searches for matSWLME, hswme_beta_exact_dichotomy, huang_koellermeier_yong_open_problem_resolved, and 2011.08571 Lean. The existing vexpaer/justsomepaper papers and formalizations indexes were also inspected.

No equivalent all-order proof or Lean formalization was found in these searches. The existing [2D-GHSWME hyperbolicity project](../ghswme-global-hyperbolicity/) concerns hyperbolicity of a two-dimensional transport Jacobian, not the no-slip equilibrium spectrum.

## Formalization scope

The Lean sources contain no sorry, admit, explicit axiom declaration or native_decide; the package reports Lean 4.36.0 lake build success. The theorem statements are generic over the custom CompleteOrderedField R interface. No concrete Lean Real instance is included, so this is an abstract complete-ordered-field development. CI and the axiom audit are separate from mathematical-priority evidence.

The Python verifier was executed successfully during preparation; numerical checks are not used as a substitute for the all-order proof.

## Conclusion

- **Proof:** 🟡 provisional first proof of the all-order N≥3 instability claim, together with stronger exact criteria.
- **Lean:** 🟡 provisional first formalization of this spectral classification.
- **Confidence:** The original source documents the N≥3 gap; targeted literature and code searches found no equivalent result. This is a provisional priority assessment, not certification of worldwide precedence, peer review, or external recognition.
