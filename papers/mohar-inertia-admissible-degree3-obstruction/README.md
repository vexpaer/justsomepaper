# Negative-degree-three admissible Boolean polynomial obstruction

Ximing Wang, South China University of Technology. December 25, 2026.

For Elphick–Kumar–Pragada–Spier's admissible Boolean polynomials, if all negative coefficients have degree at most three, then there are at most nine variables. The proof uses an exact layer-sum identity, integer nonnegative coefficient masses, the coefficient of the full monomial in a Boolean square identity, and three elementary cases. Restriction by setting variables to one excludes all larger dimensions. This is a scoped obstruction only: cases q=8,9 are open here, and the full polynomial-growth question for graph inertia is not resolved.

- [Paper (PDF)](paper.pdf) · [TeX](paper.tex)
- [Exact verifier](verify.py) · [Priority audit](PRIORITY.md)
- Verification: complete written mathematical proof and independent integer-only replay; Lean not yet formalized.
- No separate release or Zenodo record.

Prior work: arXiv:2609.06319v1, Section 4 (September 2026), reports a (32,12)-admissible witness giving exponent 8/3; Eriksson, AIRR v1 ARR-2026-28S3JEY7CG9T0TQX (Dec 9), already establishes the full continuous symmetrized LP dual law. The novelty under review is the additional Boolean integrality exclusion at q=10, not the LP law or a new inertia exponent.
