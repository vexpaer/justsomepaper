# Closed-Form Enumeration and Asymptotics of Lucky Spots in Parking Functions

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Target Open Problems:** Conjecture 13 and Question 15 of Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky Cars and Lucky Spots in Parking Functions*, *Journal of Integer Sequences*, Vol. **29** (2026), Article 26.1.1 ([JIS PDF](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.pdf), [arXiv:2412.07873](https://arxiv.org/abs/2412.07873)).

## Contents

- `lucky_spots_parking_functions.pdf`: Compiled publication-grade PDF of the full mathematical paper.
- `lucky_spots_parking_functions.tex`: Complete LaTeX source (`lualatex`, 0 errors, 0 warnings, 0 overfull boxes).
- `LuckySpotsParkingFunctions.lean`: Self-contained Lean 4 (v4.33.1 + Mathlib) formalization (3,689 lines, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Results

1. **Master Closed-Form Formula** (`luckySpotCount_master_formula`): For all $1 \le j \le n$,
   $$L(n,j) = \frac{j+1}{2j}(n+1)^{n-1} - \frac{1}{2j}\sum_{\ell=0}^{j-2} \binom{n}{\ell} j^{\ell} (n-j+1)^{n-1-\ell}.$$
2. **Resolution of Conjecture 13** (`conjecture_13_polynomial_form`, `conjecture_13_asymptotics`): For all $j \ge 2$ and $n \ge j$, $L(n,j) = \frac{j+1}{2j}(n+1)^{n-1} - f_j(n)(n-j+1)^{n-j+1}$ where $f_j \in \mathbb{Q}[n]$ has exact degree $j-2$, positive leading coefficient $r_j = \frac{1}{2j}\sum_{\ell=0}^{j-2} j^\ell/\ell!$, and $\lim_{n\to\infty} L(n,j)/(n+1)^{n-1} = \frac{j+1}{2j} - r_j e^{-j}$.
3. **Resolution of Question 15** (`question_15_dual_formula`, `question_15_penultimate_closed_form`, `question_15_asymptotics`): For all $n \ge 1$ and $0 \le k < n$,
   $$L(n,n-k) = \frac{k}{2(k+1)}(n+1)^{n-1} + \frac{1}{2(n-k)}\sum_{r=0}^{k+1} \binom{n}{r} (n-k)^{n-r} (k+1)^{r-1},$$
   specializing at $k = 1$ (OEIS [A374533](https://oeis.org/A374533)) to $L(n,n-1) = \frac{1}{4}\bigl((n+1)^{n-1} + (5n-1)(n-1)^{n-2}\bigr)$ for all $n \ge 2$, with $\lim_{n\to\infty} L(n,n-1)/(n+1)^{n-1} = \frac{1}{4} + \frac{5}{4}e^{-2}$.
