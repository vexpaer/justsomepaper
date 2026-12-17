# Complete global lower-mode polynomial classification (Round 86)

**Ximing Wang, with AI assistance.** December 17, 2026. Provisional research manuscript and scoped Lean artifact.

## Priority and scope

The new contribution is the global sign classification of the explicit polynomial P(n,l) introduced in [Round 85](../montaldi-tokieda-general-lower-modes/), including the ten exact thresholds (3, 4, 6, 8, 10, 14, 20, 30, 52, 141), the asymptotic strip width 10, and 223 finite supercritical pairs. The D3 cubic-coefficient identity is also extended to the full line n=3l. Public searches did not identify an equivalent global result or Lean artifact; both first-publication assessments are provisional.

- [Montaldi and Tokieda (2012/2013), §3.3, Fig. 3.3](https://arxiv.org/abs/1210.5662) explicitly leaves the lower-mode bifurcation directions and the (8,2) D4 case unresolved. Their Hessian and critical values are prior work.
- [Boatto (2008)](https://doi.org/10.3934/dcdsb.2008.10.349) addresses curvature and ring stability.
- [Havelock vortex rings](https://github.com/speagleg/havelock-vortex-rings) and [vortex stability papers](https://github.com/speagleg/vortex-stability-papers) address the primary stability boundary and Conjecture 13, not the claimed global polynomial sign partition.

## Required qualification

The raw manuscript is preserved unmodified. Its Eq. (2) omits the n=4l exception explicitly present in Round 85. At D4 resonance one must use both independent reflection coefficients from Round 85 (Theorem 2(b)), not infer both from P alone. At (8,2), the quoted 33/2 is alpha, not either reflection coefficient. The physical interpretation depends on the prior Hamiltonian reduction and separate D4 analysis, and remains provisional. The domain n>2l also includes odd primary modes; previously known primary-mode results are not claimed as first proofs.

Lean defines P, integer numerator/denominator signs and the cubic-square expression directly. It proves the algebraic partition and non-vanishing, not the derivation from the real vortex Hamiltonian, the full normal form, or bifurcation geometry. No end-to-end physical Lean claim is made.

## Reproduction

Gemini reports Lean 4.36.0, 14/14 build, 52 theorems, zero sorry/admit/custom axioms. Compilation accepted as reported; CI independently checks the supplied archive. The Python script was run independently and passed all four checks (7,252 enumerated pairs). 

```sh
tar -xzf round86_mt_complete_lean.tar.gz
lake build
python3 verify_mt_complete.py
```
