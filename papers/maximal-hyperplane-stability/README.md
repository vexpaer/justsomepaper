# Sharp Stability for Maximal Hyperplane Covers of the Hypercube

**Author:** Ximing Wang  
**Date:** November 2026

This directory contains the manuscript and Lean 4 formalization addressing Question 12 of:

Shagnik Das, Valjakas Djaljapayan, Yen-chi Roger Lin, and Wei-Hsuan Yu, *Stability for Hyperplane Covers*, Electronic Journal of Combinatorics **33(4)** (2026), #P4.37.

- [EJC article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p37)
- [Published PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p37/pdf/)
- [DOI](https://doi.org/10.37236/12528)
- [arXiv:2306.07574](https://arxiv.org/abs/2306.07574)

## Main results

The manuscript gives an affirmative resolution of Question 12: for every \(n\ge 2\), every maximal affine hyperplane
\[
h=\{x\in\mathbb R^n:\sum_{i=1}^n c_i x_i=1\}
\]
satisfies
\[
w(h)=1\qquad\text{or}\qquad w(h)\le 1-\frac1{n-1}.
\]
The bound is sharp for every \(n\ge3\), with sharpness examples already present in the source paper.

The manuscript also proves the unconditional estimate
\[
w(h)\le 1-\frac{3}{2n}
\]
for \(n\ge3\) whenever at least three coefficients are non-integral. This theorem does not assume maximality or an upper bound on the coefficients. Further cases cover maximal integer hyperplanes with coefficient sum at most zero and maximal hyperplanes with a coefficient greater than one.

## Contents

- `lakefile.toml` — pinned Mathlib project configuration.
- `lean-toolchain` — `leanprover/lean4:v4.33.1`.
- PDF, TeX, Lean source, original ZIP, and Release v1.0.0 are pending successful source-archive transfer. The GitHub Actions job currently cannot download the supplied Drive file because Google Drive reports that the file is not publicly accessible to the runner.

## Reproduction

From this directory:

```bash
lake update
lake exe cache get
lake build
```

The GitHub Actions workflow is configured to retrieve the original archive, restore the manuscript and Lean source, build the Lean library, and audit the principal declarations. The first run is currently blocked at the archive-download step: the supplied Drive link is not accessible to the GitHub Actions runner. No successful Lean build or release is claimed yet.

## Formalization scope

The principal declaration is `HyperplaneCoverStability.question12_maximal_hyperplane_stability`. Supporting declarations include:

- `weight_le_of_ge_three_nonint` — the three-non-integral-coefficient bound;
- `maximal_ge_three_nonint` — the structural restriction on non-integral coefficients under maximality;
- `weight_le_of_int_sum_le_zero` — the maximal integer-coefficient case;
- `weight_le_of_exists_gt_one` — the case with a coefficient greater than one.

The original paper's Clifton–Huang LYM-weight framework, the weight-one characterization and general \(1/n\) stability result of Das et al., and the sharpness examples are prior results and are credited in the manuscript. Das et al. also remarked that some special cases of Question 12 could be handled by an argument whose details were omitted; the present manuscript supplies a complete public proof of the full question.

The supplied archive's README reports zero `sorry`, zero `admit`, and the standard Lean axioms. These remain submitter-reported until the repository CI can retrieve and build the source. Priority statements remain provisional and should be assessed against the cited prior work; a GitHub release or Lean build alone does not certify novelty or peer review.
