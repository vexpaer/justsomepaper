# Branch-resolved parity rigidity for four-qubit rank-five projectors

Ximing Wang · South China University of Technology · 2026-12-30

- [Paper](paper.pdf) · [TeX](paper.tex) · [Exact rational verification](verify.py) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).
- Improved universal aligned inequality: A1 ≤ 856/25 + (32/25)√A4 + (18/25)A4 via exact projector-row energy subtraction.
- Ordered local magnetizations separate the star branch (m1 ≤ m3 + m4) from the double branch. The star branch satisfies A1 ≤ 27 + (7/4)A4. In every putative Bell-saturating ensemble its weight is <3/16, double-branch weight >13/16; conditional mean maximum local magnetization on the double branch >18/5.
- More than 1/26 of the entire ensemble must be simultaneously double-branch and nonclassical at every individual site. Total weight outside the union of single-site-classical projectors >9/196 (previous >1/22).
- The unrestricted four-copy rank-five endpoint remains open, [PC-91399 / proposal #13865](https://github.com/OpenRSI-Foundation/physics-commons/issues/13865). No new Lean verification or release. Parent provisional O/91 unchanged.

Run `python3 verify.py`; the prior parity-box certificate remains at [parity-conditioned-one-body-rigidity](../parity-conditioned-one-body-rigidity/verify.py). All computations are exact rational and the new bound is analytic except the explicit finite polytope vertex check.
