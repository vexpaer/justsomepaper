# Exact Quadratic Periodicity of Langton's Ant on the $3 \times n$ Torus

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Date:** November 27, 2026

## Overview

This archive contains the complete mathematical proof and Lean 4 formalization of the unproved numerical observation recorded on [langtonsant.es](https://langtonsant.es/results.php?lang=en):

> For every integer $n \ge 2$, Langton's ant on the $3 \times n$ torus (width $3$, height $n$, starting on the all-white grid facing vertically along the variable height-$n$ axis) has:
> 1. **Exact grid-reset period** $6n + 4$ (`first_reset_3xn`), returning to the all-white grid with the ant shifted vertically by $(n - 2) \bmod n$ rows;
> 2. **Sharp global black-cell bound** $\mathrm{blackCount}(S_t) \le 8 < 3n$ for all $t \ge 0$ (and $\le 5$ for $n = 2$) (`blackCount_le_8`);
> 3. **Exact minimal full-state period**
>    $$P(n) = \begin{cases} n(3n+2) & \text{if } n \text{ is even,} \\ 2n(3n+2) & \text{if } n \text{ is odd,} \end{cases}$$
>    under both the standard (`period_3xn`) and mirror (`period_3xn_mirror`) turn conventions.

## Contents

- `LangtonTorus3xn.lean` — Complete zero-`sorry`, zero-warning Lean 4 formalization (1,200 lines). All four exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- `langton_torus_3xn_paper.tex` — LaTeX source of the accompanying paper.
- `langton_torus_3xn_paper.pdf` — Compiled PDF of the paper.
- `README.md` — This overview.

## Verification

Inside the `formal-conjectures` Lean 4 / Mathlib workspace:

```bash
lake build FormalConjectures.LangtonTorus3xn
```
