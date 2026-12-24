# Independent proof and quantitative natural-density bounds for OEIS A382837

**Ximing Wang**, South China University of Technology. [PDF](paper.pdf) · [TeX](paper.tex) · [corrected priority](PRIORITY.md).

The qualitative positive natural-density theorem was already proved and Lean-verified by tharunekam on December 4, 2026 ([PR 93](https://github.com/tharunekam/math-work/pull/93)). This manuscript gives an independent isolated-prime coupling using Ford's divisor-window estimate, explicitly formulates the joint shifted-pattern densities in arithmetic progressions and certified rational enclosures, and strengthens the quantitative bounds. The density is greater than 6.36% and less than 27.3818%; odd bounds apply to actual densities. This does not determine the exact value, prove the empirical estimate 0.08, or re-claim the prior even-gap or qualitative density solutions. No new Lean.

Run `python verify.py`, `python upper.py`, `python upper_independent.py`, `python upper_split.py 250`, and `python upper_split_independent.py 250`. The two conditional certificates use forward vs backward parity recursions and exact polynomial coefficients vs upward-rounded bin probabilities. No OEIS or duplicate Left to Solve submission.
