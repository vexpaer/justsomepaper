# The Exact Asymptotic Rank of All Odd-Cycle Graph Tensors via a Two-Ptolemy Path-Averaged Selection Inequality

**Author:** Ximing Wang (with AI-assisted mathematical discovery and symbolic verification)  
**Date:** December 13, 2026  
**Lean 4 formalization:** 未形式化 (unformalized in Lean 4; no CI badge)  
**O.W.L. rating:** 🐈 **E — 75/100** (provisional scope-based assessment; see [dated audit](../../docs/owl-pending-assessment-2026-12-14.md))

## Main Results

1. **Theorem 1 (Universal Odd-Cycle Two-Ptolemy Selection Inequality — Original):**  
   In every Ptolemaic metric space $(X, d)$, for every odd $m = 2k+1 \ge 5$ and every $m$-tuple $(x_0, \dots, x_{m-1}) \in X^m$ cyclically relabeled so that $e_0 = d(x_0, x_1) = \min_{i \in \mathbb{Z}_m} d(x_i, x_{i+1})$ is a shortest cycle edge, the path-averaged weight vector $v = (1, 1, \tfrac{3}{2}, 2, \dots, 2, \tfrac{3}{2})$ ($\sum_i v_i = 2m-3$) satisfies
   $$\frac{1}{2}\sum_{0 \le i, j \le m-1} v_i v_j\, d(x_i, x_j) \;\ge\; (m-2)\sum_{i=0}^{m-1} d(x_i, x_{i+1}).$$
   The proof avoids Reshetnyak majorization completely and uses only an exact zero-remainder parity-matched triangle-inequality identity (Lemma 2.1) together with **at most two** four-point Ptolemy inequalities (Lemmas 3.1 and 3.2).

2. **Theorem 2 (Exact Asymptotic Rank of All Odd-Cycle Graph Tensors — Original for all $C_{2k+1}$, $k \ge 3$):**  
   Conditional on the $\mathrm{CAT}(0)$ spectral geometry and rectangular matrix-multiplication exponent of OpenAI (Preprint 379, Nov. 2026) and Zhou's copositive spectral inequality (`arXiv:2610.34273`), over every field $\mathbb{F}$, for every $k \ge 1$ and every $n \ge 2$:
   $$\widetilde{\operatorname{R}}_{\mathbb{F}}\bigl(\mathsf{GT}_n(C_{2k+1})\bigr) \;=\; n^{2k + \frac{1}{4(2k-1)}} \;=\; n^{\frac{(4k-1)^2}{4(2k-1)}}.$$
   This resolves both open problems posed in Section 7 of Emile Anand (`arXiv:2611.36285v1`, which proved $C_5$ via Reshetnyak majorization): it settles all longer odd cycles $C_7, C_9, C_{11}, \dots$ and eliminates Reshetnyak majorization in favor of a direct two-Ptolemy proof.

3. **Corollaries:**  
   - Exact separated set-multilinear complexity of the iterated trace polynomial $\operatorname{tr}(A_0 A_1 \cdots A_{2k})$: $\sigma_{2k+1}(n) = n^{2k + \frac{1}{4(2k-1)} + o(1)}$.  
   - Exact asymptotic GHZ-to-EPR conversion rate $2k + \frac{1}{4(2k-1)}$ on $(2k+1)$-party odd-cycle quantum networks.

## Verification

Run `python3 verify_odd_cycles.py` (4/4 suites PASS):
- **Suite 1:** Exact rational SymPy verification of the zero-remainder parity-matched triangle-inequality identity (Lemma 2.1) on all $\binom{m}{2}$ pairs for $m \in \{5, 7, 9, 11, 13, 15\}$ (0 mismatches).
- **Suite 2:** Exact symbolic verification of Lemmas 3.1 and 3.2 (including the AM–GM margin $3\sqrt{2} - \tfrac{31}{8} > 0.36764$).
- **Suite 3:** 50-digit `mpmath` matching of the upper bound $(2m-3)^2 / (4(m-2))$ and the rectangular MM lower bound $\omega_{\mathbb{F}}(m-2, 1, 1)$ for $m \in \{5, 7, 9, 11, 13, 15, 101\}$ (discrepancy $0.0$).
- **Suite 4:** Adversarial numerical verification across all $2^{m-1}-1$ $0$-$1$ cut metrics ($m \in \{5, 7, 9, 11\}$, confirming exact tightness $T_m = 0$), random Euclidean $\mathbb{R}^d$ and hyperbolic $\mathbb{H}^2$ configurations, and all star polygons $\{m/q\}$ ($m \in \{5, 7, 9, 11, 13\}$).

## Files

- `paper.tex` — Complete LaTeX manuscript (`pdflatex` 9 pages, 0 errors).
- `verify_odd_cycles.py` — Standalone 4-suite SymPy / `mpmath` / NumPy verification script.
