# Alexandersson–Kebede cycle-restricted sums and single-cycle support

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Scoped advance; mathematical priority and general Lean priority provisional.** The original conjecture was already refuted in [MathDB 2611.00054v1](https://mathdb.com/pdf/2611.00054v1) (2026-11-07). See [PRIORITY.md](PRIORITY.md).

## New results
- For all k ≥ 3 and n ≥ 2k+2, an explicit coefficient of the normalized signed polynomial is −1, from an exact five-permutation fiber.
- For all n ≥ 2, the single-cycle support is characterized by admissible R/E/N words; its cardinality is (3^(n−2)+1)/2, confirming the original authors' A124302 observation.
- [A124302 exact index and support refinement](SUPPORT-REFINEMENT.md): cycle length n corresponds to A124302(n−1), by an explicit bijection to partitions of n−1 elements into at most three blocks. Joint interior R/E/N counts are binomial products; independent 409,113 actual cycles, 41 multivariate DP rows, and all 1,001 live b-file rows checked. This corollary is not separately Lean-formalized or an OEIS submission.

## Reproducibility
[Original full source archive](alexandersson_conjecture_521.zip) includes the PDF, TeX, Python verifier, and all four Lean modules plus project configuration. Extract it and run `lake build` in the extracted project (Lean 4.36.0), then `python3 verify.py`. The supplied build report is 12/12 jobs and 0 sorry; repository CI is separately recorded. The minimal-counterexample named theorem verifies the instance (8,3); lower-order minimality is checked separately computationally.

Source archive MD5: `e330db835cf313c3e455744d7a9c363c`.
