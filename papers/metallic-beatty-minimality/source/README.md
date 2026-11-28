# Least First Occurrences in Metallic-Mean Beatty Arrays

**Author:** Ximing Wang (`vexpaer@gmail.com`)

## Summary

This package contains a complete mathematical proof and a zero-`sorry` Lean 4 formalization resolving **Conjecture 15** of Alex Ashburn (*On three conjectures of Kimberling concerning the array `⌊k φ^n⌋`*, [arXiv:2610.05776](https://arxiv.org/abs/2610.05776), October 2026) and its generalization to all metallic means $x_c = (c + \sqrt{c^2 + 4})/2$ ($c \ge 1$).

### Main Results
- **Disjointness of Consecutive Rows** (`consecutive_rows_disjoint`): For all $c \ge 1$ and $m \ge 1$, $R_m^{(c)} \cap R_{m+1}^{(c)} = \emptyset$.
- **Universal Conjugate Gap Lemma** (`conjugate_gap_lemma`): For $c \ge 1$ and $(a, b) \in \mathbb{Z}^2$ with $b \ne 0$ and $|a + b x_c| < 1$, we have $|a + b \bar{x}_c| \ge x_c$, and if $(a, b) \ne \pm(-c, 1)$, then $|a + b \bar{x}_c| \ge x_c + 1$.
- **Exact Row Multiplicity of Odd-Indexed $c$-Lucas Numbers** (`odd_cLucas_rowSet_iff`, `odd_cLucas_occCount`): For all $c \ge 1$ and odd $m \ge 3$, $a_c(Q_m(c)) = \lfloor (m+1)/4 \rfloor + 1$; in particular $a_c(Q_{4v-5}(c)) = v$ for all $v \ge 2$.
- **Sharp Lower Bound & Minimality** (`metallic_lower_bound`, `metallic_least_occurrence`, `ashburn_conjecture_15`): For all $c \ge 1$, $v \ge 2$, and $N \ge 1$, $a_c(N) \ge v \implies N \ge Q_{4v-5}(c)$. Specializing to $c = 1$ proves that the least $N$ occurring $v$ times in Kimberling's array $\lfloor k \varphi^n \rfloor$ (OEIS A128440 / A358359) is $L_{4v-5}$.
- **Sharp Logarithmic Upper Bound** (`occCount_log_upper_bound`): For all $c \ge 1$ and $N \ge 1$, $4 a_c(N) - 5 < \log(N + 1) / \log x_c$.

## Contents
- `metallic_beatty_minimality.pdf` — Compiled paper (LuaLaTeX).
- `metallic_beatty_minimality.tex` — LaTeX source.
- `MetallicBeattyMinimality.lean` — Complete Lean 4 formalization (Lean v4.33.1 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `README.md` — This file.
