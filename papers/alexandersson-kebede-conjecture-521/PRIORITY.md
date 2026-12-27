# Priority and prior work

## Original source
Alexandersson and Getachew Kebede (2023), AJC 86(3), 387–413, §5.2, p. 411: [journal version](https://ajc.maths.uq.edu.au/pdf/86/ajc_v86_p387.pdf#page=25), [arXiv:2105.08455](https://arxiv.org/abs/2105.08455).

## Prior result — not first
[MathDB problem 350721](https://mathdb.com/p/350721/signed-cycle-type-restriction-polynomiality-conjecture) and [MathDB 2611.00054v1](https://mathdb.com/pdf/2611.00054v1), dated 2026-11-07, already give a refutation at k=3 for every n≥8 and a Lean certificate at (9,3). Therefore neither the first refutation nor the first finite Lean counterexample is claimed here.

## Scoped provisional novelty (2026-12-05)
The new manuscript gives an explicit exact five-element fiber and coefficient −1 for every k≥3 and n≥2k+2, and characterizes the support of the single-cycle polynomial by admissible R/E/N words, proving its count (3^(n−2)+1)/2 ([A124302](https://oeis.org/A124302)). The elementary below-2k positivity observation is not claimed as a separate priority result. The searches on MathDB, arXiv, indexed GitHub code, and the repository found no earlier equivalent generalization or complete general Lean formalization. Both scoped mathematical and Lean priority are provisional. The OEIS entry itself was already known; the new contribution is the connection to the support and its proof.

The supplied Lean archive reports 12/12 build jobs and zero sorry, with only standard foundational axioms. Independent repository CI is pending until it actually passes. The named minimal-counterexample theorem certifies the (8,3) instance, not the separate exhaustive lower-order minimality statement; that latter statement is checked by the Python verifier. The original archive is retained unchanged; its prior-art omission is corrected by this note and the project README.

Dec 25: [canonical partition bijection and refined support enumeration](SUPPORT-REFINEMENT.md), independent verification of all 1,001 OEIS b-file rows and exact index A124302(n−1). Direct corollary of the existing support theorem; known partition and closed formulas credited; no new formula or Lean priority claim, no OEIS posting.
