# Sharp Stability for Maximal Hyperplane Covers of the Hypercube

**Author:** Ximing Wang.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24648754.svg)](https://doi.org/10.5281/zenodo.24648754)

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)  
**Date:** November 2026

This directory contains the manuscript and Lean 4 formalization addressing Question 12 of Shagnik Das, Valjakas Djaljapayan, Yen-chi Roger Lin, and Wei-Hsuan Yu, *Stability for Hyperplane Covers*, Electronic Journal of Combinatorics **33(4)** (2026), #P4.37 ([article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p37), [PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p37/pdf/), [DOI](https://doi.org/10.37236/12528), [arXiv:2306.07574](https://arxiv.org/abs/2306.07574)).

## Priority and scope

**Provisional priority** is claimed for the complete resolution of Question 12 for all \(n\ge 2\): if an affine hyperplane \(h=\{x:\sum c_i x_i=1\}\) intersects the hypercube \(Q_n\) maximally, then either \(w(h)=1\) or \(w(h)\le 1-1/(n-1)\). The corresponding Lean 4 formalization is also claimed with **Provisional** priority. A stronger unconditional bound \(w(h)\le 1-3/(2n)\) for \(n\ge 3\) whenever at least three coefficients are non-integral is likewise claimed with provisional priority. No earlier equivalent public proof or Lean formalization was identified in the searches documented for this work; this is not a certification of global priority.

The following mathematical results are **not** claimed as new: the Clifton–Huang LYM-weight bound \(w(h)\le 1\); Das et al., Theorem 3, which characterizes the case \(w(h)=1\) and proves that \(w(h)<1\) implies \(w(h)\le 1-1/n\); and the sharpness examples in the source paper that attain the bound \(1-1/(n-1)\). Das et al. also remarked that some special cases of Question 12 (a coefficient greater than 1, or a positive non-integral coefficient) could be handled by an argument whose details were omitted; the present manuscript supplies a complete public proof of the full question, including those cases.

Questions 13–16 in Section 5 of the source paper remain outside the scope of this work and are not claimed to be solved.

## Main results

1. **Question 12** (`question12_maximal_hyperplane_stability`): for every \(n\ge 2\) and every maximal affine hyperplane, either \(w(h)=1\) or \(w(h)\le 1-1/(n-1)\). The bound is sharp for every \(n\ge 3\), with sharpness examples already present in the source paper.
2. **Universal non-integral stability** (`weight_le_of_ge_three_nonint`, `maximal_ge_three_nonint`): if \(n\ge 3\) and at least three coefficients are non-integral, then \(w(h)\le 1-3/(2n)\) without a maximality hypothesis; maximality further implies that a non-integral hyperplane has at least three non-integral coefficients.
3. **Integral stability** (`weight_le_of_int_sum_le_zero`): if \(n\ge 3\) and a maximal integer hyperplane has coefficients at most 1 and sum at most 0, then \(w(h)\le 1-1/(n-1)\).
4. **Coefficient greater than one** (`weight_le_of_exists_gt_one`): if \(n\ge 3\), the hyperplane is maximal, \(w(h)<1\), and some coefficient exceeds 1, then \(w(h)\le 1-1/(n-1)\).

## Contents

- `maximal_hyperplane_stability.pdf` — Original compiled manuscript from the supplied archive.
- `maximal_hyperplane_stability.tex` — Original LaTeX source from the supplied archive.
- `HyperplaneCoverStability.lean` — Original Lean 4 source (3,208 lines; 55 lemmas and theorems).
- `lean-toolchain` — `leanprover/lean4:v4.33.1`.
- `lakefile.toml` — optional standalone Mathlib project pin.
- `original/maximal-hyperplane-stability-lean.zip` — Byte-preserved original uploaded archive.

The CI run uploads the generated axiom report as the workflow artifact `maximal-hyperplane-stability-lean-axioms`.

## Reproduction

The repository workflow builds the module against the pinned Mathlib snapshot used by the collection and audits the principal theorems listed above. The allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. See [Maximal hyperplane stability Lean CI](../../.github/workflows/maximal-hyperplane-stability-lean.yml).

The release [maximal-hyperplane-stability-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/maximal-hyperplane-stability-v1.0.0) is intended to contain the PDF, TeX source, and a Lean source/toolchain ZIP.

## Citation

Wang, Ximing (2026). *Sharp Stability for Maximal Hyperplane Covers of the Hypercube* (Version 1.0.0) [Preprint]. Zenodo. [10.5281/zenodo.24648754](https://doi.org/10.5281/zenodo.24648754) ([record 24648754](https://zenodo.org/records/24648754)). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.
