# OEIS A380179: Exact $r$-Stirling Decomposition and Proof of Kurkov's Conjecture

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Date:** November 27, 2026  
**Target Conjecture:** [OEIS A380179](https://oeis.org/A380179) (Mikhail Kurkov, Jan 14, 2025)

## Summary

To the best of our knowledge, this package provides the first explicit mathematical proof and complete Lean 4 formalization of Mikhail Kurkov's conjecture in [OEIS A380179](https://oeis.org/A380179):

> For the triangle $T(n,k) = -\binom{n+1}{k} + \sum_{i=0}^{k} \sum_{j=0}^{i+1} \frac{(i+1)^{n-i+j}(-1)^{k-i}}{j!(k-i)!}$ ($0 \le k \le n$), every entry satisfies the exact $r$-Stirling decomposition $T(n,k) = -\binom{n+1}{k} + \sum_{r=0}^{k+1} \left\{\begin{smallmatrix} n+1 \\ k+1 \end{smallmatrix}\right\}_r$, is a positive integer with $T(n,k) \ge \left\{\begin{smallmatrix} n+1 \\ k+1 \end{smallmatrix}\right\} \ge 1$ and $T(n,0) = T(n,n) = 1$, and satisfies
> $$2^n + \sum_{k=1}^{n-1} T(n-1, k) = \sum_{r=0}^{n} B_{n,r} = \mathrm{A347420}(n) \qquad (n \ge 0).$$

## Included Files

- `380179.lean`: Complete Lean 4 + Mathlib formalization (604 lines, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `oeis_a380179_paper.tex`: LaTeX source of the accompanying paper.
- `oeis_a380179_paper.pdf`: Compiled PDF paper.
- `README.md`: This file.

## Verification

In a Lean 4 + Mathlib project (e.g., `formal-conjectures`), place `380179.lean` at `FormalConjectures/OEIS/380179.lean` and run:

```bash
lake build FormalConjectures.OEIS.«380179»
```
