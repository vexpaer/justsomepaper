# OEIS A395523: Complete Resolution & Lean 4 Formalization of Jianing Song's Conjecture 2

**Author:** Ximing Wang.

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)  
**Date:** November 27, 2026  
**Target Conjecture:** [OEIS A395523](https://oeis.org/A395523) (Jianing Song, Apr 27, 2026), Conjecture 2

## Main Results

Let $F : \mathbb{Z} \to \mathbb{Z}$ be the bilateral Fibonacci sequence ([OEIS A000045](https://oeis.org/A000045)) and $a(n)$ the minimal positive eventual period of $\{F^{(m)} \bmod n\}_{m \ge 1}$.

1. **Conjecture 2 of OEIS A395523 (`conjecture2_A395523`, `conjecture2_A395523_minimal`, `conjecture2_A395523_Z`):**  
   For every divisor $d \mid 24$ and every $e \ge 1$, $p$ is an eventual period of $\{F^{(m)} \bmod (d \cdot 5^e)\}$ (both on $\mathbb{N}$ and bilaterally on $\mathbb{Z}$) if and only if $4 \cdot 5^{e-1} \mid p$. In particular, $a(d \cdot 5^e) = 4 \cdot 5^{e-1}$ with uniform preperiod $m_0 = 4$.
2. **Companion $e = 0$ Classification (`period_div_24`, `period_div_24_Z`):**  
   For every divisor $d \mid 24$, $a(d) = 1$ when $d \in \{1, 2, 4\}$ and $a(d) = 2$ when $d \in \{3, 6, 8, 12, 24\}$.

## Included Files

- `395523.lean` — Complete, self-contained Lean 4 + Mathlib formalization (`lake build` 0 errors, 0 warnings, 0 `sorry`; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
- `oeis_a395523_paper.tex` — Publication-ready English LaTeX source.
- `oeis_a395523_paper.pdf` — Compiled PDF (LuaLaTeX, 3 passes, 0 warnings/errors).
- `README.md` — This file.

## Verification

```bash
lake build FormalConjectures.OEIS.«395523»
```
