# Exact Evaluation of the CAT(0)–SPN Geometric-Median Relaxation, Sharp Odd-Order Asymptotic Rank Bounds, and a Geodesic-Hull Barrier for Problem 8.3

**Status:** Preprint (`paper.tex`, `pdflatex` 11 pp., 0 errors) · **Lean 4 formalization:** 未形式化 (unformalized; no CI badge) · **Verification:** Standalone SymPy + 50-digit `mpmath` + NumPy suite (`verify_odd_order_cat0_barrier.py`, 6/6 PASS)

## Main Results

1. **Exact Symmetrization of the Weighted Euclidean Geometric Median (Theorem 2.2):** For every $m \ge 1$ and every Euclidean triangle $(a,b,c)$ with $s=(a+b)/2$, the $(m,m,1)$-weighted Fermat–Torricelli functional satisfies $M_m(a,b,c) \le M_m(s,s,c)$ (proved analytically across all interior and vertex cases).
2. **Sharp Unconditional Odd-Order Rank Bound & Explicit Ceiling (Theorem 3.1):** Over every field $\mathbb{F}$ and every $m \ge 1$,
   $$\sigma_{2m+1}(\mathbb{F}) \le M_m^* := \max_{\theta \in [0,\pi/2]} m(2-\cos\theta)\cos(\theta - \arcsin(1/(2m))) = \max_{t \in [0,1]} \left(\sqrt{m^2-\tfrac{1}{4}}\,(1-t^2) + \frac{1+t}{2}\sqrt{t(2-t)}\right).$$
   For every $m \ge 2$, $\sigma_{2m+1}(\mathbb{F}) \le M_m^* < m + \frac{3\cdot 2^{2/3}}{16}\,m^{-1/3}$ (via an exact sum-of-squares certificate for $m \ge 3$ and 50-digit check at $m=2$), strictly sharpening Liu's explicit $m + 3/7$ (e.g., $M_2^* \approx 2.229379 < 2.428571$), with exact expansion $M_m^* = m + \frac{3\cdot 2^{2/3}}{16}\,m^{-1/3} - \frac{1}{32}\,m^{-1} + O(m^{-5/3})$.
3. **Universal Odd-Partite Quantum SLOCC GHZ-Cost (Corollary 3.2):** Over $\mathbb{F}=\mathbb{C}$, every $(2m+1)$-partite $d$-level pure quantum state $|\psi\rangle \in (\mathbb{C}^d)^{\otimes(2m+1)}$ has asymptotic SLOCC GHZ-entanglement cost $E_{\mathrm{GHZ}}^\infty(|\psi\rangle) \le M_m^* \log_2 d$.
4. **Geodesic-Hull SPN Barrier Theorem for Zhou Problem 8.3 (Theorem 4.1):** The optimal planar isosceles configuration $(A^m, B^m, C) \subset \mathbb{R}^2$ lies strictly inside Zhou's exact 3-site region $\mathcal{P}_{3,\mathbb{F}}$ ($c+2s > 2$), satisfies $J_{2m+1}-2P \succeq 0$, and satisfies $J_N - 2D_S \in \mathrm{SPN}_N \subset \mathrm{COP}_N$ on *every* finite subset $S \subset \triangle(A,B,C)$ while attaining $M_m^*$. Thus $\sigma_{2m+1}^{(3),\mathrm{CAT}}(\mathbb{F}) = M_m^*$ and $\sigma_{2m+1}^{\mathrm{CAT,SPN\text{-}hull}} \ge M_m^*$: breaking the $O(m^{-1/3})$ exponent or constant $\frac{3\cdot 2^{2/3}}{16}$ in Problem 8.3 strictly requires higher-order non-geodesic spectral constraints.

## Verification

```bash
python3 verify_odd_order_cat0_barrier.py
```
