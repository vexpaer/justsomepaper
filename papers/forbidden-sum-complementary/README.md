# Trapezoidal Wave Dynamics and Exact Stable Blocks for $m$-Term Forbidden-Sum Complementary Sequences

**Author:** Ximing Wang  
**Date:** November 28, 2026

## Main results

This work studies the unique complementary pair of strictly increasing sequences \((a_n)\) and \((b_k)\) partitioning the positive integers and satisfying
\[ b_k = \sum_{j=0}^{m-1} a_{k+j} \qquad (m \ge 3,\ k \ge 1). \]
The case \(m = 3\) is OEIS [A394576](https://oeis.org/A394576) and the case \(m = 4\) is OEIS [A394676](https://oeis.org/A394676), both introduced by Hoang Xuan Thanh in May 2026. A394676 stated two open conjectures: an envelope bound \(a_n \le \lfloor(5n-1)/4\rfloor\), and exact lengths \(L(k) = 16^{k-1}+3\) for the equality runs.

For every integer \(m \ge 3\) the paper proves:

1. **Existence, uniqueness, and an exact Echo Law.** The offset \(e(k) = b_k-(m+1)k\) is a global trapezoidal wave oscillating between \(0\) and \(M(m)=(m+1)(m-2)/2\), with explicit phase spacings and plateau lengths.
2. **Sharp universal envelope bounds.** For all \(n \ge 1\),
   \[ 0 \le \bigl\lfloor ((m+1)n-1)/m \bigr\rfloor - a_n \le \lfloor m/2 \rfloor, \]
   and the upper bound is attained infinitely often.
3. **Exact maximal stable blocks.** The \(k\)-th long run of equality (length at least \(m\)) has length \(L_m(k)=m^{2(k-1)}+m-1\) and closed-form endpoints \(S_m(k)\), \(E_m(k)\).
4. **Resolution of OEIS A394676.** Specializing to \(m=4\) proves Conjectures 1 and 2, and corrects an off-by-one starting-index typo in the OEIS comment for \(k \ge 3\). The first five stable blocks are \([1,4]\), \([22,40]\), \([358,616]\), \([5734,9832]\), and \([91750,157288]\).

Specializing to \(m=3\) also recovers Conjectures 1 and 2 of OEIS A394576; those mathematical statements are not claimed as new (see below).

## Files

- `forbidden_sum_complementary.pdf` — original manuscript PDF.
- `forbidden_sum_complementary.tex` — original LaTeX source.
- `ForbiddenSumComplementary.lean` — original Lean 4 formalization.
- `source/README.md` — README included in the original source archive.
- `original/forbidden-sum-complementary-lean.zip` — byte-for-byte original uploaded ZIP.

## Verification

The Lean CI uses the repository's shared `.github/scripts/verify-fc-module.sh` script and the pinned Lean 4.33.1 / Mathlib environment from the Formal Conjectures project. It builds the module and audits the named main theorems for unexpected axioms.

The workflow is `.github/workflows/forbidden-sum-complementary-lean.yml`. Its build and axiom-audit artifact is available from the corresponding GitHub Actions run.

## Prior work and priority

The mathematical analysis of the \(m=3\) case (OEIS A394576) already appeared on [EulerSolve Problem 1017](https://eulersolve.org/problem/1017/). A Lean formalization of A394576 Conjecture 1 was previously given by Dev D. Goyal in [dvgyl/oeis-proofs](https://github.com/dvgyl/oeis-proofs) (commit [2ba1361](https://github.com/dvgyl/oeis-proofs/commit/2ba1361b4424fa42c7e531dac98afc5ad7b80499), 2026-10-24). Those results are not claimed as new. Thanh's OEIS entries and the Zenodo computational script ([doi:10.5281/zenodo.22674326](https://doi.org/10.5281/zenodo.22674326)) are also prior records of the problem and of an algorithm, not of the general theorems proved here.

The paper's priority claim concerns the unified theory for all \(m \ge 3\) (existence and uniqueness, the Echo Law, the sharp envelope bounds, and the exact stable-block formulas) and the complete resolution of OEIS A394676 Conjectures 1 and 2, together with their Lean 4 formalizations. Priority claims remain provisional and subject to the scope of the cited literature and subsequent independent verification.

- Hoang Xuan Thanh, OEIS [A394576](https://oeis.org/A394576) and [A394676](https://oeis.org/A394676), May--September 2026.
- Hoang Xuan Thanh, *Algorithm for OEIS A394576, A394676 and Generalized Forbidden Sums*, Zenodo, September 2026, [doi:10.5281/zenodo.22674326](https://doi.org/10.5281/zenodo.22674326).
- EulerSolve, [Problem 1017 — Complementary Sequences](https://eulersolve.org/problem/1017/).
- Dev D. Goyal, Lean formalization of OEIS A394576, [dvgyl/oeis-proofs](https://github.com/dvgyl/oeis-proofs), 2026-10-24.
- C. Kimberling, Complementary equations, *Journal of Integer Sequences* 10 (2007), Article 07.1.4.
- J. Lambek and L. Moser, Inverse and complementary sequences of natural numbers, *Amer. Math. Monthly* 61 (1954), 454--458.

## December 24: A394576 gap-word Lean supplement

The known mathematical third conjecture of [A394576](https://oeis.org/A394576), proved earlier in [EulerSolve Problem 1017, §7](https://eulersolve.org/problem/1017/), now has a dedicated exact indexed Lean theorem `ForbiddenSumComplementary.a394576_gap_structure` and a length/sum theorem `ForbiddenSumComplementary.a394576_gap_count`. The [audit](A394576-GAP-AUDIT.md) credits the prior mathematical proof and Sardesai's related Lean wave/equality interval results; no mathematical- or Lean-priority claim is made. The original module and the two new Lean files compiled locally under the exact historical Lean 4.33.1 / Mathlib pin 0df444a360eaa60ab8c11dca51a86af692955474, with standard axioms only, no warnings or sorry. The independent [greedy replay](verify_gap.py) verified 398,568 gap positions. This is an exact formalization supplement, not a new external OEIS submission or an assertion that the platform has accepted the result.

## December 24: A394676 long-run scope and chronology

The [long-run audit](A394676-LONG-RUN-AUDIT.md) supplies the explicit exhaustiveness deduction from the original Lean zero-set and maximality lemmas, records the unchanged November 28 source blob and credits Sardesai's December 14 independent proof. The [greedy replay](verify_long_runs.py) checks 2,800,000 indices and 46 complete long runs. No new compiled Lean declaration or OEIS acceptance is claimed.

## Exact A394676 data extension (December 25, 2026)

The [row data](a394676_data.txt) provide 10,000 terms at the original one-based indices (the public [OEIS b-file](https://oeis.org/A394676/b394676.txt) contains 80 terms). The [verifier](verify_a394676_data.py) independently computes the terms by forbidden-sum rejection and by binary rank selection on the sorted complementary sums. All 10,000 terms agree across the two algorithms and all 80 published terms match. The exact complementary partition through 12,499, the envelope, and the four complete long runs in this prefix are checked. Run `python verify_a394676_data.py b394676.txt` with the original public b-file. This is reproducibility data for the existing sequence, not a new sequence or submission; original OEIS authorship and Sardesai's independent proof are credited above. The pending OEIS revision is not duplicated.


## Defect-frequency and logarithmic-density supplement (December 25)

[Exact deduction](DEFECT-DISTRIBUTION.md) and [independent verifier](VERIFY-DEFECT-DISTRIBUTION.py): for all m≥3 the aligned wave blocks yield exact prefix defect counts without generating the full prefix, a finite polygonal accumulation set of ordinary frequencies, and explicit logarithmic densities. For A394676 equality indices the lower/upper natural densities are 5/24 and 31/48, while the logarithmic density is log(768/7)/(8 log 4); A394576 equality indices have 8/15, 4/5 and 2/3. Across m=3–12, 2,000,000 independent greedy terms, 7,016 exact prefix histograms and 570 huge phase-endpoint controls pass ([log](density-audit.log)). This is a consequence of the earlier proved wave, with EulerSolve and Sardesai credited; no separately compiled Lean theorem, exclusive priority, new OEIS number or external submission. Existing pending revision remains untouched.
