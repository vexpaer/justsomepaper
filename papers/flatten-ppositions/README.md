# Exact Enumeration and Asymptotic Density of P-Positions in Hida's Game of Flatten

**Author:** Ximing Wang.

This directory contains the manuscript and Lean 4 formalization for the first family of open questions in Section 4 of Takanori Hida, *The Game of Flatten*, *INTEGERS* 26 (2026), #G6 ([original paper](https://math.colgate.edu/~integers/aag6/aag6.pdf), [DOI](https://doi.org/10.5281/zenodo.24474225)).

## Priority and scope

**Provisional priority** is claimed only for the results beyond Hida's paper that answer the first family of questions in Section 4 (Q1a–Q1e): exact enumeration of P-positions among all partitions and among partitions with exactly/at most (k) parts; for every fixed (k\ge 3), the fixed-(k) asymptotic density
[
L_k=(1-kc_k)^{k-1}=c_{k+1}^{k-1};
]
the bounds
[
(k+2)^{-(k-1)}<L_k<(k+1)^{-(k-1)}
]
and hence (L_k\to0) as (k\to\infty); and the global P-position density (O(1/n)\to0) among all partitions of (n). The corresponding Lean 4 formalizations of these new results are also claimed with **Provisional** priority. No earlier equivalent public proof or Lean formalization was identified in the searches documented for this work; this is not a certification of global priority.

The following mathematical results are **not** claimed as new: Hida's Theorem 1, which characterizes P-positions by (s(\lambda)/|\lambda|>c_k), and Hida's Corollary 2, which gives the two-part limit (1-2e^{-1}) (the (k=2) case). Both are credited to Takanori Hida, *The Game of Flatten*, *INTEGERS* 26 (2026), #G6, [PDF](https://math.colgate.edu/~integers/aag6/aag6.pdf), [DOI](https://doi.org/10.5281/zenodo.24474225). This project gives a self-contained Lean formalization of Hida's Theorem 1 and Corollary 2 as part of the end-to-end formalization; the formalization work is included, but the mathematical statements themselves are not claimed as first results.

This paper addresses only the first family of open problems in Section 4. The representation-theoretic questions and the three restricted variants discussed there remain outside the scope of this work and are not claimed to be solved.

## Main results

1. **Threshold recurrence and game characterization** (`cThresh_rec`, `cThresh_bounds`, `cThresh_irrational`, `validMove_wf`, `flatten_isPPos_iff`): formalizes the game from Hida's Definition 1 and proves the threshold characterization.
2. **Exact enumeration** (`card_partsEq_minPart_ge`, `card_ppos_partsEq`, `card_ppos_partsLe`, `card_ppos_partsAll`): exact counts for exactly (k) parts, at most (k) parts, and all partitions.
3. **Bounded-part-count asymptotics** (`partsLe_card_bounds`, `partsLe_asymptotic`): elementary two-sided estimates and the fixed-(k) asymptotic for (p_{\le k}(n)).
4. **Fixed-(k) limits and decay** (`prob_partsEq_tendsto`, `prob_partsLe_tendsto`, `limit_k_bounds`, `limit_k_tendsto_zero`): both exactly-(k) and at-most-(k) probabilities converge to (L_k=c_{k+1}^{k-1}); the (k=2) value is credited to Hida.
5. **Global density** (`partsAll_card_ge_triples`, `prob_partsAll_tendsto_zero`): a triple-injection lower bound proves the global P-position density is (O(1/n)) and tends to zero.

## Contents

- `flatten_ppositions.pdf` — Original compiled manuscript from the supplied archive.
- `flatten_ppositions.tex` — Original LaTeX source from the supplied archive.
- `FlattenGame.lean` — Original Lean 4 source (2,543 lines; 17 named main theorems).
- `lean-toolchain` — `leanprover/lean4:v4.33.1`.
- `original/flatten-ppositions-lean.zip` — Byte-preserved original uploaded archive.
The CI run uploads the generated axiom report as the workflow artifact `flatten-ppositions-lean-axioms`.

## Exact count data

[Counts for n = 1–200](flatten_counts.txt) and [independent verifier](verify_flatten_counts.py) use rational alternating-series bounds for every threshold floor and integer partition counting. Direct enumeration of Hida's legal moves agrees for all 7,337 partitions of n = 1–24. The data are reproducibility materials, not an OEIS submission or a claim of a new sequence identifier.

## Reproduction

The repository workflow builds the module against the pinned Mathlib snapshot used by the collection and audits all 17 named theorems. The allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. See [Flatten P-positions Lean CI](../../.github/workflows/flatten-ppositions-lean.yml).

The release [flatten-ppositions-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/flatten-ppositions-v1.0.0) is intended to contain the PDF, TeX source, and a Lean source/toolchain ZIP.
