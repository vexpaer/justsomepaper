OEIS A395454 & A395452: Resolution and Lean 4 Formalization of Alexandersson's Conjecture
Author: Ximing Wang
Target Entries: OEIS A395454 (Peter Luschny, Apr 23, 2026; Conjecture by Per W. Alexandersson, Jun 27, 2026) and OEIS A395452
Overview
This package proves and completely formalizes in Lean 4 a corrected, one-based interpretation of Per W. Alexandersson's differential-recurrence conjecture in OEIS A395454, via a unified $\lambda$-parametric two-step differential recurrence for binomial-transformed second-order Eulerian polynomials:


$$P_n^{(\lambda)}(t) = \bigl((n-1) + (n+\lambda)t\bigr) P_{n-1}^{(\lambda)}(t) + (t - t^2)\frac{d}{dt} P_{n-1}^{(\lambda)}(t) - 2\lambda(n-1)t, P_{n-2}^{(\lambda)}(t) \qquad (n \ge 2).$$


* $\lambda = -1$ establishes the corrected recurrence in OEIS A395454 (with 1-based row indexing $Q(n) = P_{n-1}^{(-1)}(t)$).
* $\lambda = +1$ yields the companion differential recurrence for OEIS A395452.
* $\lambda = 0$ recovers the classical one-step recurrence for reversed second-order Eulerian polynomials (OEIS A201637).
Verified Theorems (395454.lean)
All nine main theorems compile cleanly with Lean v4.33.1 + Mathlib (0 errors, 0 warnings, 0 sorry) and depend strictly on [propext, Classical.choice, Quot.sound]:


* OEIS395454.A_rev_succ — 1-step differential recurrence for reversed second-order Eulerian polynomials.
* OEIS395454.P_param_recurrence — Master $\lambda$-parametric 2-step differential recurrence.
* OEIS395454.alexandersson_conjecture_A395454 — Corrected 1-based interpretation of Alexandersson's conjecture in OEIS A395454.
* OEIS395454.recurrence_A395452 — Companion 2-step differential recurrence for OEIS A395452.
* OEIS395454.T_A395454_recurrence — Positive-coefficient 4-term recurrence for $T(n,k)$.
* OEIS395454.T_A395454_nonneg — Nonnegativity $T(n,k) \ge 0$ for all $n, k \ge 0$.
* OEIS395454.T_A395454_col1 — $T(n,1) = n!$ for all $n \ge 2$.
* OEIS395454.T_A395454_subdiag — $T(n,n-1) = 2$ for all $n \ge 2$.
* OEIS395454.rowSum_A395454_eq_A053871 — Row sums equal OEIS A053871.
Files Included
* 395454.lean — Complete Lean 4 formalization (678 lines).
* oeis_a395454_paper.tex — Publication-grade LaTeX source.
* oeis_a395454_paper.pdf — Compiled PDF paper.
* README.md — This file.

## Indexing and independent verification (December 22, 2026)

The current [OEIS entry](https://oeis.org/A395454) gives its b-file rows numbered from zero, whereas the conjectured formula is valid with one-based row labels. With zero-based row polynomials, $P_0=1$, $P_1=0$, $P_2=2t$; substituting $n=2$ into the printed formula gives zero. [Left to Solve PR #40998](https://github.com/lefttosolve2/open-math-agents/pull/40998) independently refutes that literal zero-based statement. The paper proves the corrected recurrence for $Q(n)=P_{n-1}$ when $n\ge3$; it does not prove the false zero-based formula, and the original author's intended indexing has not been independently confirmed. This is not a new counterexample or an upstream submission.

The [successful CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46109710474) on commit `670025e4e00f39c349112dcd7c012c5a868437bc` built and audited all nine named theorems using Lean 4.33.1 and pinned Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. The Lean blob `36fbec2038db62fa52798f989746d778bdfccb31` is byte-identical in that run, the v1.0.0 release, and current main. An independent exact-integer replay `audit_a395454.py` compares the [A395454 b-file](https://oeis.org/A395454/b395454.txt) (1,035 terms, rows 0–44) and [A395452 b-file](https://oeis.org/A395452/b395452.txt) (55 terms), tests 979 parametric recurrence instances and 89 boundary rows. Run `python audit_a395454.py b395454.txt b395452.txt` with the original downloaded b-files. The finite replay supports the indexing audit; the universal proof is the Lean formalization. OEIS's original conjecture remains unedited in its public entry.

## Exact A395452 companion data (December 25, 2026)

[Row-major data for rows 0–44, indices 0–1034](a395452_data.txt) and [independent two-construction verifier](verify_a395452_data.py). A395452's official data currently have only 55 terms (rows 0–9). The direct binomial transform of the second-order Eulerian triangle and the independent exact coefficient recurrence from the verified lambda=+1 theorem agree on all 1,035 values. All 55 official A395452 terms and 19 published A084262 row sums match. Row lengths, nonnegativity, diagonal 2^n, and the first nonzero column factorial values for n>=2 were also checked. Run `python verify_a395452_data.py b395452.txt b084262.txt` with the respective official OEIS b-files; the optional inputs are public reference snapshots. These are reproducibility data for the existing sequence, not a new submission, assigned number, or claim to authorship of the original sequence.
