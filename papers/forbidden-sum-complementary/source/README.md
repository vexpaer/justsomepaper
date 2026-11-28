# Trapezoidal Wave Dynamics and Exact Stable Blocks for $m$-Term Forbidden-Sum Complementary Sequences

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Target Open Problems:** OEIS [A394676](https://oeis.org/A394676) Conjectures 1–2 (Hoang Xuan Thanh, May 2026) and the complete universal theory for all $m \ge 3$ (unifying [A394576](https://oeis.org/A394576) at $m = 3$, [A394676](https://oeis.org/A394676) at $m = 4$, and all $m \ge 5$).

## Contents

- `forbidden_sum_complementary.pdf`: Compiled publication-grade PDF of the full mathematical paper.
- `forbidden_sum_complementary.tex`: Complete LaTeX source (`lualatex`, 0 errors, 0 warnings, 0 overfull boxes).
- `ForbiddenSumComplementary.lean`: Self-contained Lean 4 (v4.33.1 + Mathlib) formalization (1,460 lines, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Results

1. **Existence, Uniqueness & Global Wave Characterization** (`forbidden_sum_pair_exists`, `forbidden_sum_pair_unique`, `echo_law`): For every $m \ge 3$, the unique complementary pair $(a_n, b_k)$ with $b_k = \sum_{j=0}^{m-1} a_{k+j}$ is determined by the explicit trapezoidal wave $e^*(m,k)$ oscillating between $0$ and $M(m) = \frac{(m+1)(m-2)}{2}$ with phase spacings $\Delta_t(m) = \frac{m^{t+1} + (-1)^t}{m+1}$ and plateau lengths $m^{2j+1}$ (at $0$) and $m^{2j+2}$ (at $M$).
2. **Sharp Universal Envelope Bounds** (`universal_envelope_bounds`): For all $m \ge 3$ and $n \ge 1$, $0 \le \lfloor ((m+1)n - 1)/m \rfloor - a_n \le \lfloor m/2 \rfloor$, with $\lfloor m/2 \rfloor$ attained infinitely often.
3. **Exact Maximal Stable Blocks** (`stable_blocks_exact`, `stable_block_length`, `stable_block_endpoints_closed_form`): For all $m \ge 3$ and $k \ge 1$, the $k$-th maximal stable block $[S_m(k), E_m(k)]$ has exact length $m^{2(k-1)} + m - 1$ and closed-form endpoints.
4. **Complete Resolution of OEIS A394676 ($m = 4$)** (`a394676_complete_resolution`): Resolves Conjectures 1 and 2 of A394676 ($0 \le \lfloor(5n-1)/4\rfloor - a_n \le 2$, $L_4(k) = 16^{k-1} + 3$, $S_4(k) = (7 \cdot 16^{k-1} - 2)/5$, $E_4(k) = (12 \cdot 16^{k-1} + 8)/5$) and corrects the off-by-1 starting-index typo for $k \ge 3$ in the OEIS comment (`[358, 616]`, `[5734, 9832]`, `[91750, 157288]`).
5. **Formal Verification of OEIS A394576 ($m = 3$)** (`a394576_conjectures_1_2`): Formally verifies Conjectures 1 and 2 of A394576 (citing EulerSolve Problem 1017 for the prior $m = 3$ proof).
