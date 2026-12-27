OEIS A376586: Complete Resolution and Lean 4 Formalization
Author: Ximing Wang (Ximing Wang@gmail.com)
Target Entry: OEIS A376586 (Mikhail Kurkov, Sep 29, 2024)
Overview
This package resolves and completely formalizes in Lean 4 all five open conjectures stated in OEIS A376586 via a unified Master Bivariate Generating Function Theorem in $\mathbb{Z}[z][[x]]$:


$$G(x,z) = \left(1 - \sum_{m=1}^{\infty} (-1)^{m-1} \left(x^{2m-1} z^{\frac{(m-1)(3m-2)}{2}} + x^{2m} z^{\frac{3m(m-1)}{2}}\right)\right)^{-1}.$$
Verified Theorems (376586.lean)
All six main theorems compile cleanly with Lean v4.33.1 + Mathlib (0 errors, 0 warnings, 0 sorry) and depend strictly on [propext, Classical.choice, Quot.sound]:


1. OEIS376586.kernelSeries_mul_GSeries — Master bivariate generating function identity $K(x,z) G(x,z) = 1$ in $\mathbb{Z}[z][[x]]$.
2. OEIS376586.T_col0_eq_fib — Conjecture 2: $T(n,0) = F_{n+1}$ (OEIS A000045).
3. OEIS376586.T_col1_eq_zero — Conjecture 3: $T(n,1) = 0$ for all $n \ge 0$.
4. OEIS376586.antidiag_sum_eq_partition_card — Conjecture 1: $\sum_{k=0}^{n} T(n-k, k) = p(n) = \mathrm{Fintype.card}(\mathrm{Nat.Partition}\ n)$ (OEIS A000041).
5. OEIS376586.columnSeries_rational — Conjecture 4: $(1 - x - x^2)^{\lfloor k/2\rfloor + 1} C_k(x) = Q_k(x) \in \mathbb{Z}[x]$ with $\deg Q_k \le k + 2\lfloor k/2\rfloor$.
6. OEIS376586.A084610_recurrence — Conjecture 5: $\sum_{j=0}^{2(\lfloor k/2\rfloor + 1)} \mathrm{A084610}(\lfloor k/2\rfloor + 1, j), T(n+j, k) = 0$ for all $n \ge k$ (OEIS A084610).
Files Included
* 376586.lean — Complete Lean 4 formalization.
* oeis_a376586_paper.tex — Publication-grade LaTeX source.
* oeis_a376586_paper.pdf — Compiled PDF paper.
* README.md — This file.

## Reproducible audit (December 22, 2026)

The December 22 verification independently translated the entry's PARI algorithm and evaluated the master generating function for rows 0–45. All 46 rows agreed. All 77 published [b-file](https://oeis.org/A376586/b376586.txt) terms, the Fibonacci and zero columns, partition antidiagonal sums, and the column rationality and recurrence for k=0–15 through n=45 passed. The [CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46109710432) successfully built and audited all six named Lean declarations with Lean 4.33.1; the source blob `c236f802af0e6134140a99f4fe270a454f965c47` is byte-identical on the release, CI commit and current branch. The finite audit is not a substitute for the universal formal proof.

Run `python audit_a376586.py b376586.txt` with the original b-file downloaded from OEIS. The shared CI checkout was `670025e4e00f39c349112dcd7c012c5a868437bc`; the build script pins Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` and allows only propext, Classical.choice and Quot.sound in the named theorem audit. No new OEIS edit was submitted during this verification.
