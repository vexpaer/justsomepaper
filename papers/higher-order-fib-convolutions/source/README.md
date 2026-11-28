# Walk Parities on Polyomino-Tiled Boards and Discriminant-Scaled Self-Convolutions of Higher-Order Fibonacci Numbers

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Date:** November 28, 2026  

## Overview

This archive contains the English paper (PDF and LaTeX source) and complete Lean 4 formalization resolving two open problems from Section 7 (Bullets 3 and 4) of Antonín Slavík, *Walks in Tiled Rectangles and Self-Convolutions of Higher-Order Fibonacci Numbers*, *Journal of Integer Sequences* **29** (2026) (`https://cs.uwaterloo.ca/journals/JIS/VOL29/Slavik/slavik4.pdf`):

1. **Universal Parity-Difference Formula & Explicit Bijection (All $m \ge 2$):**
   - $e_{2k+1}^{(m)} = o_{2k+1}^{(m)}$ (`odd_length_even_eq_odd`),
   - Explicit parity-reversing bijection on tiled boards (`parity_diff_bijection`),
   - Universal formula $e_{2k}^{(m)} - o_{2k}^{(m)} = \sum_{j=0}^{k} t_{k-j}^{(\lfloor m/2 \rfloor)} t_{2j}^{(m)}$ (`even_sub_odd_formula`), yielding Slavík's Tribonacci conjecture at $m = 3$ (`tribonacci_even_sub_odd`).
2. **Explicit Discriminant Bézout Identity & Exact Minimal Denominator (All $m \ge 2$):**
   - Explicit integer Bézout identity $U_m(x) Q_m(x) + V_m(x) Q_m'(x) = -|\Delta_m|$ in $\mathbb{Z}[x]$ (`bezout_identity_Q`), where $|\Delta_m|$ is OEIS [A106273](https://oeis.org/A106273) (`discMag_mul_sq`),
   - Universal discriminant-scaled self-convolution identity (`self_convolution_discriminant_identity`),
   - Odd-order $2^{m-2}$ divisibility of $|\Delta_m|$, $V_m$, and $U_m$ (`two_pow_dvd_discMag_odd`, `two_pow_dvd_V_poly_odd`, `two_pow_dvd_U_poly_odd`),
   - Exact reduced self-convolution identity (`self_convolution_minimal_denominator_identity`) and strict coprimality $\gcd(v_{m,0}^{\mathrm{red}}, D_{\min}(m)) = 1$ (`minimal_denominator_coprime`), matching Slavík's denominators $5, 22, 563, 1198$ for $m = 2, 3, 4, 5$ and predicting $205937$ for $m = 6$ and $168446$ for $m = 7$ (`slavik_denominators`).

## Contents

- `higher_order_fib_convolutions.pdf`: Compiled paper (3-pass `lualatex`, 0 errors, 0 warnings).
- `higher_order_fib_convolutions.tex`: LaTeX source.
- `HigherOrderFibConvolutions.lean`: Self-contained Lean 4 formalization (`v4.33.1` + Mathlib, 1,852 lines, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `README.md`: This file.
