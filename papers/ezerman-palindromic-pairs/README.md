# Disproof of Ezerman–Meyer–Solé (2015) Conjecture 4

**Author:** Ximing Wang.

Provisional first complete mathematical disproof and first Lean formalization; see [priority review](PRIORITY.md).

The pair (700077, 88000000858) has neither factor palindromic, satisfies reversal multiplication and has a units-digit carry. The manuscript proves infinite families and arbitrary-base block-lifting theorems under the stated seed hypotheses. The 17-digit example is minimal within the specified two-block family only.

## Artifacts

- [Manuscript](manuscript.pdf) · [TeX](manuscript.tex)
- [Complete Lean 4.36.0 project](PalindromicPairs_Lean4_v4.36.0.zip)
- [Independent Python check](verify.py)
- [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/ezerman-palindromic-pairs-lean.yml)

Unzip the project, enter PalindromicPairs, run `lake build` and `lake env lean PalindromicPairs/Verification.lean`. Run `python3 verify.py` for numerical checks. Gemini reports 14/14 build jobs, zero sorry/admit/custom axioms; CI provides independent verification.

Original conjecture: [JIS 15.3.5](https://cs.uwaterloo.ca/journals/JIS/VOL18/Ezerman/eze3.pdf), [arXiv:1210.7593](https://arxiv.org/abs/1210.7593).
