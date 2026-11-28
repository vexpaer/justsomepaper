# Global Optimality of Shift-and-Reverse Permutations for Odd-Power Displacement Sums

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Date:** November 27, 2026  

## Overview

This archive contains the complete mathematical proof, Lean 4 formalization, and LaTeX manuscript resolving Jean-Christophe Pain's conjecture (*Maxima of Partial Sums over the Symmetric Group*, *INTEGERS* 26 (2026), #A125, `https://math.colgate.edu/~integers/aa125/aa125.pdf`, DOI `10.5281/zenodo.24472869`) for all odd exponents $q = 2r + 1 \ge 3$ and all $n \ge 1$.

### Main Results
1. **Universal Odd-Power Optimality (`odd_power_perm_max_eq`)**: For every $n \ge 1$ and every odd $q = 2r + 1 \ge 3$, $\max_{\sigma \in S_n} \sum_{k=1}^n (k - \sigma(k))^q$ is attained by a shift-and-reverse permutation $\sigma_{n,s}$ with $1 \le s \le \lfloor n/3 \rfloor$ (for $n \ge 3$).
2. **Symmetric LP-Duality Certificate (`F_le_G_of_local_max`)**: Explicit closed-form dual potentials $(u, v)$ with $v(j) = u(n + 1 - j)$ proved via elementary convexity on $\mathbb{Q}$.
3. **Exact Cubic Formula & Non-Asymptotic Sandwich (`cube_perm_max_exact`, `cube_asymptotic_sandwich`)**: For $q = 3$ and every $n \ge 1$, with $s = \lfloor (n+1)/4 \rfloor$,
   $$F_{3,n}^{\max} = s(n - s - 1)(n - s)(n - s + 1), \qquad 27n^4 - 120n^2 \le 256 F_{3,n}^{\max} \le 27n^4.$$
4. **Closed Form for $q = 5$ (`G_fifth_closed_form`)**:
   $$3\,G_{5,n}(s) = s(n - s - 1)(n - s)(n - s + 1)(3n^2 - 6ns + 13s^2 - 7).$$

## Files Included
- `odd_power_perm_max_paper.pdf` — Compiled paper (A4, LuaLaTeX).
- `odd_power_perm_max_paper.tex` — Complete LaTeX source.
- `OddPowerPermMax.lean` — Lean 4 / Mathlib formalization (966 lines, 0 errors, 0 warnings, 0 `sorry`; all 10 exported theorems depend only on `[propext, Classical.choice, Quot.sound]`).
- `README.md` — This file.
