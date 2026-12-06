# Chromatic-Choosable Graphs That Are Not Weakly Enumeratively Chromatic-Choosable for Every Chromatic Number

**Author:** Ximing Wang.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24670768.svg)](https://doi.org/10.5281/zenodo.24670768)

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)
**Date:** November 2026

This directory contains the manuscript and Lean 4 formalization addressing Question 9 of Sarah Allred and Jeffrey A. Mudrock, *Enumerative Chromatic Choosability*, Electronic Journal of Combinatorics **33(4)** (2026), #P4.6 ([article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p6), [PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p6/pdf/), [DOI](https://doi.org/10.37236/14176), [arXiv:2505.05662](https://arxiv.org/abs/2505.05662)). In the official published version, the source paper's Theorem 13 and Theorem 30 correspond to the preprint's Lemma 13 and Proposition 29.

## Priority and scope

**Provisional priority** is claimed for the complete affirmative resolution of Question 9 for every integer \(k\ge 2\), and in particular for all \(k\ge 4\): there exists a chromatic-choosable graph \(G\) with \(\chi(G)=k\) that is not weakly enumeratively chromatic-choosable. Provisional priority is also claimed for the exact list-coloring count \(P(G_k,L_k)=k!-2(k-2)!\) on the complete multipartite graphs \(G_k=K_{3,3,2,\dots,2}\) for all \(k\ge 3\), and for the corresponding Lean 4 formalization of this complete resolution (including the exact \(G_k\) count). No earlier equivalent public proof or Lean formalization of these statements was identified in the searches documented for this work; this is not a certification of global priority.

The following mathematical results are **not** claimed as new:

- The \(k=2\) existence result via \(\Theta(2,2,4)\), due to Thomassen (2009) and recorded as Theorem 13 in Allred–Mudrock (2026).
- The \(k=3\) existence result via \(K_{2,2,4}\), Theorem 30 in Allred–Mudrock (2026).
- The choosability theorem \(\chi_\ell(K_{3,3,2,\dots,2})=k\) of Gravier and Maffray (1998). A self-contained proof of that choosability statement is included, but the conclusion itself is prior.
- Standard tools of Erdős–Rubin–Taylor (1979/1980) and Kierstead (2000).

Conjecture 6, Question 2, and Question 8 in the source paper remain outside the scope of this work and are not claimed to be solved. A later preprint of Allred, Brown, Dickinson, Fritz, McCain, Mudrock, Smith, Taylor, and Whatley, *Enumerative Chromatic Choosability of Complete Multipartite Graphs with Small Partite Sets*, [arXiv:2611.28340](https://arxiv.org/abs/2611.28340) (2026-11-20), studies related questions about graphs such as \(K_{2*m}\) and does not resolve Question 9 for \(k\ge 4\) or give the exact \(G_k\) count.

## Main results

1. **Question 9** (`question9_all_k`): for every integer \(k\ge 2\), there exists a finite simple graph \(G\) such that \(\chi(G)=\chi_\ell(G)=k\) and \(P_\ell(G,k)<P(G,k)\).
2. **Exact deficit for \(k\ge 3\)** (`listColorCount_G332_L332`, `not_isWeaklyECC_G332`): for \(G_k=K_{3,3,2,\dots,2}\) (two parts of size 3 and \(k-2\) parts of size 2, on \(2k+2\) vertices), \(\chi(G_k)=\chi_\ell(G_k)=k\), \(P(G_k,k)=k!\), and an explicit \((k+1)\)-color \(k\)-assignment \(L_k\) satisfies \(P(G_k,L_k)=k!-2(k-2)!<k!\). For \(k=3\) the construction uses \(K_{3,3,2}\), not the source paper's \(K_{2,2,4}\).
3. **Base case \(k=2\)** (`chromaticChoosable_theta224`, `not_isWeaklyECC_theta224`): \(\Theta(2,2,4)\) is chromatic-choosable and not weakly enumeratively chromatic-choosable, following Thomassen (2009) and Allred–Mudrock (2026). This case is formalized here but is not claimed as a new mathematical result.

## Contents

- `enumerative_chromatic_choosability.pdf` — Original compiled manuscript from the supplied archive (7 pages).
- `enumerative_chromatic_choosability.tex` — Original LaTeX source from the supplied archive.
- `EnumerativeChromaticChoosability.lean` — Original Lean 4 source (3,882 lines; 18 principal lemmas and theorems in namespace `EnumerativeChromaticChoosability`).
- `lean-toolchain` — `leanprover/lean4:v4.33.1`.
- `lakefile.toml` — optional standalone Mathlib project pin.
- `original/enumerative-chromatic-choosability-lean.zip` — Byte-preserved original uploaded archive.

The CI run uploads the generated axiom report as the workflow artifact `enumerative-chromatic-choosability-lean-axioms`.

## Reproduction

The repository workflow builds the module against the pinned Mathlib snapshot used by the collection and audits the principal theorems listed above. The allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. See [Enumerative chromatic choosability Lean CI](../../.github/workflows/enumerative-chromatic-choosability-lean.yml).

The release [enumerative-chromatic-choosability-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/enumerative-chromatic-choosability-v1.0.0) is intended to contain the PDF, TeX source, and a Lean source/toolchain ZIP.

## Citation

Wang, Ximing (2026). *Chromatic-Choosable Graphs That Are Not Weakly Enumeratively Chromatic-Choosable for Every Chromatic Number* (Version 1.0.0) [Preprint]. Zenodo. [10.5281/zenodo.24670768](https://doi.org/10.5281/zenodo.24670768). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata. The [concept DOI](https://doi.org/10.5281/zenodo.24670767) resolves to the latest archived version.
