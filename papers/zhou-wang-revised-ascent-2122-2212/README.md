# Zhou–Wang revised ascent sequences: 2122 ~ 2212

**Author:** Ximing Wang.

**Scope:** Provisional first proof of the second equivalence in Conjecture 7.2 of R. D. P. Zhou and C. Wang (AJC 95(2), 2026, 335–363), and the stronger family 2^s 1 2^r ~ 2^r 1 2^s for positive s,r. Not a resolution of the other three equivalences in Conjecture 7.2.

The explicit composition of per-letter block reversal involutions preserves length, maximum and all letter multiplicities, with an explicit two-sided inverse. This provides an affirmative example for the general question (2), not a classification of all patterns.

## Priority and verification

- Original problem: https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p335.pdf#page=27
- Background: https://arxiv.org/abs/2505.05171
- 2026-12-05 literature and GitHub searches found no earlier proof or matching Lean formalization; both priority judgments are provisional.
- Gemini reports a clean Lean 4.36.0 build (12/12 jobs, 0 warnings, 0 sorry, only propext, Classical.choice, Quot.sound), 4 principal source modules, no Mathlib. Actual Basic.lean and Main.lean signatures were inspected: the formal result is a length- and multiplicity-preserving two-sided bijection for the original definitions. Independent repository CI is separate.
- The manuscript's optional remark on pairwise commutation is based on finite tests; it is not needed by the main theorem. No claim of a faithful group action is made here (e.g. m=1 gives a trivial action).
- Original manuscript, ZIP, and Python verifier are preserved unchanged.

## Reproduce

```sh
unzip revised_ascent_2122_2212_lean4.zip -d lean
cd lean
lake build
cd ..
python3 verify_zhou_wang.py
```
