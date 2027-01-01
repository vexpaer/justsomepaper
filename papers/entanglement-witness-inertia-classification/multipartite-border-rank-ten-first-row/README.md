# Complete first positive-inertia row at multipartite border rank ten

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

For finite tensor formats of dimension N≥80, let p denote the number of factors of dimension ≥2. Among Hermitian forms nonnegative on all complex tensors of border rank ≤10, with exactly 80 positive eigenvalues, all negative multiplicities from zero to the following sharp maxima occur:

| Nontrivial physical factors | Maximum negative multiplicity |
| --- | ---: |
| ≤5 | 0 |
| 6 | 16 |
| ≥7 | 48 |

If N<80 the row cannot occur. The previous minimum result establishes that fewer than 80 positives cannot coexist with a negative eigenvalue. The new proof closes every 81-face ideal with at least eight occupied categories (18 residual tuples), and the seven-category compatible product determines the exact format-dependent maximum. The methods are partial jets, exact finite modular link certificates, and two incidence contradictions.

Reproduce: `python3 verify.py` (Python 3 and C++20 `g++`; no external numerical libraries). See [verify.log](verify.log) and [SHA256SUMS](SHA256SUMS). Independent review and Lean formalization remain outstanding. Parent project provisional O/92, not a second O record.
