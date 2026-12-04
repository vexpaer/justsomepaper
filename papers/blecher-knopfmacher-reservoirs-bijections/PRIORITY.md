# Priority — Blecher–Knopfmacher Reservoir Bijections

**Review date:** 2026-12-04. Mathematical and Lean priority are assessed separately.

| Object | Verdict | Scope |
| --- | --- | --- |
| Remark 2.2 proof | 🟡 Provisional first | Explicit bijection between deterministic first-element-pivot Quicksort comparisons over \(S_n\) and reservoirs over \(S_{n+1}\), including span-to-wall refinement |
| Remark 3.1 proof | 🟡 Provisional first | Explicit bijection between modified-permutation unit water cells with a side bit and wet columns, including height-to-column refinement |
| Lean formalization | 🟡 Provisional first | Both bijections and both refined statistic laws |

## Mathematical priority

Blecher–Knopfmacher, *Reservoirs in Permutations*, *Discrete Mathematics Letters* 18 (2026), 28–33, explicitly leaves the two statements open in Remarks 2.2 and 3.1. Focused searches of the exact problem statements, DOI, OEIS records, arXiv and public code repositories found no earlier equivalent explicit bijections.

The November 2026 paper by Aurora Hiveley and Doron Zeilberger, *Counting Reservoirs in Permutations*, studies full weight-enumerators and higher moments. It does not supply either direct bijection and is related prior work, not an equivalent solution.

**Verdict:** 🟡 provisional first mathematical proof for both remarks as of 2026-12-04; this is a focused priority assessment, not a worldwide novelty certification.

## Lean priority

The supplied standalone Lean 4.36.0 ZIP has zero Mathlib dependencies. It exports:

- \`ReservoirsBijections.theorem_remark_2_2\`
- \`ReservoirsBijections.psiBijection_span_eq_wall\`
- \`ReservoirsBijections.theorem_remark_3_1\`
- \`ReservoirsBijections.phiBijection_height_eq_col\`
- \`ReservoirsBijections.quicksortCmp_eq_qsPairCount\`

The supplied report records 12/12 successful Lake jobs. The source was inspected for incomplete declarations and the Python checker was run successfully. Per the intake rule, the Gemini build report is accepted without separate local Lean compilation; repository CI has been added for replay.

Targeted public GitHub searches for \`ReservoirsBijections\`, \`theorem_remark_2_2\`, \`LeftResWall\`, \`ModifiedWaterCell\` and \`Blecher Knopfmacher reservoirs\` returned no equivalent Lean implementation.

**Verdict:** 🟡 provisional first public Lean formalization of the two bijections and refined laws.

## Scope and attribution

- Quicksort means deterministic first-element pivot, comparisons counted over all permutations.
- The second result concerns the modified permutation formed by prepending \(n+1\), with a left/right side bit.
- Blecher and Knopfmacher receive credit for reservoir definitions, formulas, OEIS connections and the original open questions.
- The Hiveley–Zeilberger 2026 work is credited as related weight-enumerator research.
- The source's \(n=3\) width/capacity example is corrected to \(W(4)=20\), \(a(3)=10\).

## Evidence

- [Blecher–Knopfmacher, Remark 2.2](https://doi.org/10.47443/dml.2026.111#page=3)
- [Blecher–Knopfmacher, Remark 3.1](https://doi.org/10.47443/dml.2026.111#page=4)
- [OEIS A288964 — total Quicksort comparisons](https://oeis.org/A288964)
- [OEIS A321853 — total water capacity](https://oeis.org/A321853)
- [Hiveley–Zeilberger, Counting Reservoirs in Permutations](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/reservoirs.html)
- [GitHub code search: ReservoirsBijections](https://github.com/search?q=%22ReservoirsBijections%22&type=code)
- [GitHub code search: Blecher–Knopfmacher reservoirs](https://github.com/search?q=%22Blecher+Knopfmacher%22+reservoirs&type=code)
