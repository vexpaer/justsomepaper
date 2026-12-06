OEIS A395454 & A395452: Resolution and Lean 4 Formalization of Alexandersson's Conjecture
Author: Ximing Wang (Ximing Wang@gmail.com)
Target Entries: OEIS A395454 (Peter Luschny, Apr 23, 2026; Conjecture by Per W. Alexandersson, Jun 27, 2026) and OEIS A395452
Overview
This package proves and completely formalizes in Lean 4 the open differential-recurrence conjecture of Per W. Alexandersson in OEIS A395454, via a unified $\lambda$-parametric two-step differential recurrence for binomial-transformed second-order Eulerian polynomials:


$$P_n^{(\lambda)}(t) = \bigl((n-1) + (n+\lambda)t\bigr) P_{n-1}^{(\lambda)}(t) + (t - t^2)\frac{d}{dt} P_{n-1}^{(\lambda)}(t) - 2\lambda(n-1)t, P_{n-2}^{(\lambda)}(t) \qquad (n \ge 2).$$


* $\lambda = -1$ resolves Alexandersson's conjecture in OEIS A395454 (with 1-based row indexing $Q(n) = P_{n-1}^{(-1)}(t)$).
* $\lambda = +1$ yields the companion differential recurrence for OEIS A395452.
* $\lambda = 0$ recovers the classical one-step recurrence for reversed second-order Eulerian polynomials (OEIS A201637).
Verified Theorems (395454.lean)
All nine main theorems compile cleanly with Lean v4.33.1 + Mathlib (0 errors, 0 warnings, 0 sorry) and depend strictly on [propext, Classical.choice, Quot.sound]:


* OEIS395454.A_rev_succ — 1-step differential recurrence for reversed second-order Eulerian polynomials.
* OEIS395454.P_param_recurrence — Master $\lambda$-parametric 2-step differential recurrence.
* OEIS395454.alexandersson_conjecture_A395454 — Exact 1-based statement of Alexandersson's conjecture in OEIS A395454.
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