# Complete Resolution of Duchi's $m=4$ Noncommutative AM–GM Conjecture under the Squared Frobenius Norm

**Author:** Ximing Wang  
**Status:** Provisional original research preprint (`paper.tex`, `pdflatex` 0 errors); **未形式化 (not formalized in Lean 4; no CI badge)**.  
**O.W.L. Rating (v1.3, provisional):** 🐦‍🔥 **O** (92) — see [RATING.md](RATING.md) and [PRIORITY.md](PRIORITY.md).

## Main Results

We completely resolve Duchi's norm-inside-expectation noncommutative AM–GM conjecture (COLT 2012; Israel–Krahmer–Ward *Linear Algebra Appl.* 2016; Georgiev–Gómez-Serrano–Tao–Wagner `arXiv:2511.02864v3` Sec. 28) at order $m = 4$ under the squared Frobenius (Hilbert–Schmidt) norm $\|\cdot\|_F^2$ for **all tuple lengths $n \ge 4$**, **all matrix dimensions $d \ge 1$**, and **all general (arbitrary-rank) complex positive semidefinite matrices** $A_1,\dots,A_n \in \mathbb{C}^{d \times d}$:

1. **Theorem 1.1 (All $n \ge 5$, General Complex Hermitian Matrices):** For every $n \ge 5$, every $d \ge 1$, and all complex **Hermitian** matrices $A_1,\dots,A_n \in \mathbb{C}^{d \times d}$ (positivity is completely unnecessary),
   $$(n-1)(n-2)(n-3)\sum_{a,b,c,e=1}^{n} \|A_a A_b A_c A_e\|_F^2 \;\ge\; n^3 \sum_{\substack{a,b,c,e=1 \\ \text{distinct}}}^{n} \|A_a A_b A_c A_e\|_F^2.$$
   Proved via an explicit, zero-slack, dimension-free degree-4 trace ncSOS identity across 8 $S_n$-isotypic Hermitian/skew-Hermitian blocks with explicit rational $n$-parametric Gram matrices $G_b(n) \in \mathbb{Q}(n)^{m_b \times m_b}$, certified by exact rational Sylvester minors at $n = 5$ and exact Sturm real-root isolation ($r_{\max} \approx 5.944552 < 6$) for all $n \ge 6$.

2. **Theorem 1.2 ($n = 4$, General Full-Rank Complex PSD Matrices):** For $n = 4$, every $d \ge 1$, and all complex PSD matrices $A_1,A_2,A_3,A_4 \succeq 0$, $6 S_{\mathrm{all}}(A) \ge 64 S_{\mathrm{dist}}(A)$ holds via an explicit, zero-slack, dimension-free PSD-weighted degree-4 trace ncSOS identity combining 14 degree-4 blocks (max size 4) with just 4 scalar $1 \times 1$ PSD-sandwich terms ($\frac{1}{4}, 13, \frac{21}{4}, 109$) of the form $\|A_i^{1/2} F_3(A) A_i^{1/2}\|_F^2$, with exact rational entries (max denominator $576$) certified by exact rational Sylvester minors.

3. **Theorem 1.4 (Sharp $n = 4$ Positivity Dichotomy):** At $n = 4, d = 3$, the entrywise-nonnegative real symmetric indefinite matrices $A_1 = E_{12}+E_{21}$, $A_2 = E_{13}+E_{31}$, $A_3 = E_{23}+E_{32}$, $A_4 = \sqrt{2/3}\,I_3$ yield $S_{\mathrm{all}} = 4096/27$, $S_{\mathrm{dist}} = 16$, and exact relative violation $(6 S_{\mathrm{all}} - 64 S_{\mathrm{dist}})/(64 S_{\mathrm{dist}}) = -1/9 < 0$, proving positivity is strictly necessary at $n = 4$ yet unnecessary for all $n \ge 5$.

## Independent Replay

```bash
python3 verify_all.py
```

Requires only `sympy` and `numpy` (zero external solver or data files). Independently verifies all three theorems in ~7 seconds (exact symbolic `0 == 0` trace-orbit identities, exact rational Sylvester/Sturm certification, and direct complex matrix evaluation to $\le 1.28 \times 10^{-15}$).

## Scope & Open Directions

- **Not formalized in Lean 4** (`未形式化`); no Lean CI workflow or badge is claimed.
- General Schatten $p$-norms ($p \ne 2$), operator norm at $m = 4$, and $m \ge 5$ under $\|\cdot\|_F^2$ remain open.
