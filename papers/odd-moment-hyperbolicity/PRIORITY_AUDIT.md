## Independent priority and verification audit (2026-12-07)

**Provisional original result; provisional first formalization of the encoded algebraic theorems.** The supplied Gemini report records Lean 4.36.0, 18/18 build jobs and zero sorry. This is not an independent end-to-end verification of the physical flux Jacobian.

- [Bandopadhyay, arXiv:2606.26032v2](https://arxiv.org/html/2606.26032v2), Introduction and §XI leave global hyperbolicity of this family beyond M=3 open. §VIII and Appendix B provide numerical equilibrium evidence; §V proves the M=5 macroscopic-only obstruction. The M=5 dichotomy and all-order extensions are provisional priority claims.
- [Habscheid (2026)](https://publications.rwth-aachen.de/record/1035026) proves gauge invariance and equilibrium preservation for the MM endpoint; no priority claim for that endpoint's covariance.
- Manuscript Eq. (3) gives an incorrect general-order arithmetic mean relative to source Eqs. (37)–(40): the source has A_n = sum_{k=1}^{n-1} 2k/[n(n-1)] * R_k/R_{k-1}. They coincide at n=3. The all-order equilibrium identity requires an explicit bridge from the actual closure; Python checks finitely many orders. Original PDF/TeX retained for provenance. Broad priority claims are restricted to the MM/Bandopadhyay family.
- MainTheorems.lean proves polynomial root existence and algebraic identities over abstract ordered fields. The moment-to-Jacobian derivation, real-field instantiation and complete closure identification are not encoded.
- GitHub searches OddMoment and MorinMcDonaldM5 found no matching prior formalization. Priority remains provisional.
