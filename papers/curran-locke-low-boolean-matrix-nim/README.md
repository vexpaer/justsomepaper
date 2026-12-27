# Curran–Locke–Low (2023) Conjecture 1 — Boolean Matrix Nim

**Priority:** Provisional first complete mathematical proof and provisional first equivalent Lean formalization (search December 10, 2026; no earlier equivalent result found). Original paper: [INTEGERS 23, #G4, p. 4](https://math.colgate.edu/~integers/xg4/xg4.pdf), [DOI](https://doi.org/10.5281/zenodo.8174520). The original verifies even orders through 10 only. Search: [Scholar](https://scholar.google.com/scholar?q=%22A+Variant+of+Nim+Played+on+Boolean+Matrices%22), [arXiv](https://arxiv.org/search/?query=Boolean+Matrix+Nim&searchtype=all), [GitHub theorem](https://github.com/search?q=curran_locke_low_conjecture_1&type=code).

For all even n ≥ 2, Gr(U_n)=0. The stronger theorem establishes that induced submatrices whose row and column index sets are separately closed under the adjacent-pair involution are P-positions. A legal deletion can always be answered by deleting its partner; strong induction on total line count proves the result.

## Artifacts

- [Paper PDF](paper.pdf), [TeX](paper.tex).
- [Complete original source package](103_Curran_Locke_Low_Boolean_Matrix_Nim.zip): includes the complete Lean 4.36.0 project, paper, Python verifier and JSON certificate.
- Main theorem: `BooleanMatrixNim.curran_locke_low_conjecture_1` in `lean_project/BooleanMatrixNim/MainTheorem.lean` inside the archive; models nonzero row/column deletion, recursive mex, and the P-position equivalence.
- Supplied build report: 12/12, zero sorry, zero native_decide, zero warnings; standard axioms only (propext, Classical.choice, Quot.sound). Not independently compiled at intake.
- Independent Python run: 3/3 passed, including 340 paired submatrices and 100 adversarial simulations.
- CI independently builds the supplied package and publishes the release after successful verification.

Original supplied manuscript and archive preserved. Priority is provisional, not a claim of exhaustive literature coverage.
