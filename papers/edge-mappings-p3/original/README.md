# Sharp Extremal Bounds and Refutation of the $5n/2$ Claim for $f$-Exclusive $K_{1,2}$

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Date:** November 27, 2026

## Overview

This archive contains a complete proof and Lean 4 formalization refuting **Proposition 21** of Caro, Patkós, Tuza, and Vizer (*Edge mappings of graphs: Turán type parameters*, [arXiv:2402.01006](https://arxiv.org/abs/2402.01006), *European Journal of Combinatorics* 127(3):104140, June 2025) and establishing the sharp extremal theory for $s(n, K_{1,2})$ and $p(n, K_{1,2})$:

1. **Sharp upper bound & defect inequality (`deg_defect_and_edge_bound_P3`)**: For every $n$-vertex graph $H$ admitting a vertex-disjoint edge mapping $f : E(H) \to E(K_n)$ with no $f$-exclusive copy of $K_{1,2}$,
   $$\sum_{v \in V(H)} (d_H(v) - 4)^2 + Y_{\mathrm{non}}(H, f) \le 8(2n - |E(H)|),$$
   hence $s(n, K_{1,2}) \le p(n, K_{1,2}) \le 2n$.
2. **Unique extremal characterization (`equality_characterization_P3`)**: Equality $|E(H)| = 2n$ holds if and only if $H \cong \frac{n}{5} K_5$ (forcing $5 \mid n$).
3. **Exact values & refutation (`sP3_five_mul`, `sP3_not_five_mul`, `K6_not_avoids_P3`, `disproof_prop21`, `asymptotic_sandwich`)**:
   - $s(5k, K_{1,2}) = p(5k, K_{1,2}) = 10k$ for all $k \ge 1$;
   - $s(n, K_{1,2}) \le p(n, K_{1,2}) \le 2n - 1$ whenever $5 \nmid n$;
   - No $5$-regular graph (in particular $K_6$) avoids $f$-exclusive $K_{1,2}$, giving $s(6k, K_{1,2}) \le p(6k, K_{1,2}) \le 12k < 15k$ for all $k \ge 1$ and $\lim_{n \to \infty} s(n, K_{1,2})/n = \lim_{n \to \infty} p(n, K_{1,2})/n = 2$.

## Contents

- `EdgeMappingsP3.lean` — Zero-`sorry`, zero-warning Lean 4 formalization (914 lines). All exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- `edge_mappings_p3_paper.tex` — LaTeX source of the accompanying paper.
- `edge_mappings_p3_paper.pdf` — Compiled PDF of the paper.
- `README.md` — This overview.

## Verification

Inside the `formal-conjectures` Lean 4 / Mathlib workspace:

```bash
lake build FormalConjectures.EdgeMappingsP3
```
