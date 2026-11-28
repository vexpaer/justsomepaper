# Unconditional Linear-Edge Perfectly Pebblable Graphs

**Author:** Ximing Wang (`vexpaer@gmail.com`)  
**Date:** November 28, 2026

## Summary

This archive contains the complete paper and machine-checked Lean 4 formalization establishing the **unconditional** existence of linear-edge perfectly pebblable graphs ($\operatorname{clear}(G) = \operatorname{stack}(G) = |V(G)| + 1$), eliminating the Almost Stacked Hypothesis (ASH) from Theorem 6.13 of Csernák and Soukup ([arXiv:2610.09650](https://arxiv.org/abs/2610.09650)) and introducing an ultra-sparse family $K_1 \vee C_k^2$ with $|V| = k+1$ and $|E| = 3k = 3(|V|-1)$ ($k \ge 5$).

## Contents

- `sparse_perfect_pebbling.pdf` — Compiled paper (LuaLaTeX).
- `sparse_perfect_pebbling.tex` — Complete LaTeX source.
- `SparsePerfectPebbling.lean` — Complete Lean 4 formalization (2,445 lines, 0 `sorry`, 0 warnings, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `README.md` — This file.

## Verification

Compiled with Lean v4.33.1 + Mathlib:

```bash
lake build FormalConjectures.SparsePerfectPebbling
```

All 10 main theorems (`allOnes_not_stackable`, `clearable_imp_stackable`, `triangle_stack_clearable`, `universal_hub_perfectly_pebblable`, `coneCycleSq_card`, `coneCycleSq_edge_card`, `coneCycleSq_perfectly_pebblable`, `blockWheel_card`, `blockWheel_edge_card`, `blockWheel_perfectly_pebblable`) pass `#print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
