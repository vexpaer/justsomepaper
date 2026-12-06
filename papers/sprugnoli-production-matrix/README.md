# Production Matrix Characterization of Sprugnoli Arrays: Resolution of Barry's Conjecture

**Author:** Ximing Wang.

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)
**Date:** November 29, 2026

This directory contains the manuscript and Lean 4 formalization addressing Conjecture 38 of Paul Barry, *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*, *The Electronic Journal of Combinatorics* **33**(4) (2026), #P4.29 ([article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p29), [PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf/), [DOI](https://doi.org/10.37236/15613), [arXiv:2605.16633](https://arxiv.org/abs/2605.16633)). The source paper was submitted 2026-05-17, accepted 2026-10-17, and published 2026-11-06.

## Priority and scope

**Provisional priority** is claimed for the affirmative resolution of Conjecture 38 (sufficiency of the two-striped production-matrix form together with the evenness of \(A(x)+B(x)\)), the exact first odd-degree obstruction formula, the characteristic-free necessity statement and complete characterization over an arbitrary integral domain (including characteristic 2), the division-free constructive inversion that recovers a generalized Sprugnoli triple from any two-striped production matrix over a commutative ring, the automatic integrality corollary over \(\mathbb{Z}\), and the corresponding Lean 4 formalization of these results. No earlier equivalent public proof or Lean formalization of these statements was identified in the searches documented for this work; this is not a certification of global priority.

The following mathematical results are **not** claimed as new:

- Barry's definition of Sprugnoli arrays and the Sprugnoli group, and the two-striped production-matrix form of Equation (10).
- The necessity of the evenness condition \(A(x)+B(x)\) over a field of characteristic 0, proved as Proposition 35 in Barry's paper.
- Example 37 and the related integer sequence [OEIS A055879](https://oeis.org/A055879). The Lean theorem `barry_example_37_sprugnoli` is a constructive verification of this already-published example against the general theorems; the example itself is not claimed as a first result.

These prior results are credited to Paul Barry, *A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*, *The Electronic Journal of Combinatorics* **33**(4) (2026), #P4.29, [article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p29), [DOI](https://doi.org/10.37236/15613), [arXiv:2605.16633](https://arxiv.org/abs/2605.16633). Two later preprints by the same author, [arXiv:2608.01497](https://arxiv.org/abs/2608.01497) and [arXiv:2611.05673](https://arxiv.org/abs/2611.05673), were checked in the same search and were not found to contain a proof of the sufficiency of Conjecture 38.

## Main results

1. **Resolution of Conjecture 38** (`conjecture_38`): every lower-triangular matrix over an integral domain with nonzero diagonal and a two-striped production matrix \(P(Z,A,B)\) such that \(A(x)+B(x)\) is even is a Sprugnoli array \((g,f_1,f_2)\).
2. **Division-free constructive inversion** (`uSeries_master_eq`, `f1Series_eq`, `uSeries_eq_E2`, `gSeries_eq`, `genSprugnoli_of_twoStriped`, `genSprugnoli_hasProduction`): over any commutative ring, a two-striped production matrix determines a unique generalized Sprugnoli triple \((g,f_1,u)\) by explicit division-free functional equations.
3. **First-obstruction formula** (`first_odd_obstruction`, `uSeries_even_of_parity`): if \(r_0\) is minimal with \(a_{2r_0+1}+b_{2r_0+1}\ne 0\), then the first odd coefficient of \(u\) is \([x^{2r_0+3}]u=(a_0 b_0)^{r_0+1}(a_{2r_0+1}+b_{2r_0+1})\).
4. **Characteristic-free characterization** (`sprugnoli_parity_necessity`, `sprugnoli_iff_twoStriped_even`): necessity of evenness and the complete if-and-only-if statement over any integral domain, including characteristic 2.
5. **Integrality and Example 37** (`integer_sprugnoli_of_twoStriped`, `barry_example_37_sprugnoli`): automatic integrality over \(\mathbb{Z}\), together with a constructive check of Barry's Example 37.

Supporting uniqueness and diagonal lemmas include `matrix_eq_of_production`, `diag_even`, and `diag_odd`.

## Contents

- `sprugnoli_production_matrix.pdf` — Original compiled manuscript from the supplied archive.
- `sprugnoli_production_matrix.tex` — Original LaTeX source from the supplied archive.
- `SprugnoliProductionMatrix.lean` — Original Lean 4 source (1,354 lines; 16 named main theorems; no `sorry`, `admit`, or `native_decide`).
- `lean-toolchain` — `leanprover/lean4:v4.33.1`.
- `original/sprugnoli-production-matrix-lean.zip` — Byte-preserved original uploaded archive.

The CI run uploads the generated axiom report as the workflow artifact `sprugnoli-production-matrix-lean-axioms`.

## Reproduction

The repository workflow builds the module against the pinned Mathlib snapshot used by the collection and audits the 16 named theorems. The allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. See [Sprugnoli production matrix Lean CI](../../.github/workflows/sprugnoli-production-matrix-lean.yml).

The release [sprugnoli-production-matrix-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sprugnoli-production-matrix-v1.0.0) is intended to contain the PDF, TeX source, and a Lean source/toolchain ZIP.
