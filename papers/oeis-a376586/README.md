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