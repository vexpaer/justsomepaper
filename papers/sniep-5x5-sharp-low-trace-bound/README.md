# The Sharp Low-Trace Spectral Bound for the $5 \times 5$ Symmetric Nonnegative Inverse Eigenvalue Problem

- **Author**: Ximing Wang (with AI-assisted proof discovery and verification)
- **Status**: Complete analytic proof + independent symbolic/numerical verification (`verify_sniep5.py`)
- **Priority**: 🟡 Provisional first (see [`PRIORITY.md`](PRIORITY.md))
- **Formalization status**: **Lean 4.33.1 end-to-end verified + CI** ([`lean/README.md`](lean/README.md), [`lean/lake_build.log`](lean/lake_build.log), [`.github/workflows/sniep-5x5-sharp-low-trace-bound-lean.yml`](../../.github/workflows/sniep-5x5-sharp-low-trace-bound-lean.yml)) — standalone zero-Mathlib package (`Sniep5SharpBound`, 7 `.lean` files, 5,338 lines, 217 `theorem`/`lemma` declarations, **65** axiom-audited flagship theorems, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `unsafe`, 0 warnings, standard axioms only; includes kernel `by decide` classification of all $2^{10}=1024$ 5-vertex graphs and all proper connected spanning subgraphs of $\overline{C_5}$, full $5\times 5$ KKT/irreducibility and $P_5$/$C_5$ back-substitution rank-nullity bridges, $S=0$ continuity limit, pentagram vector & winding-number lock, and diagonal equality rigidity). Classical real-analytic interfaces (Perron–Frobenius, Weyl/Cauchy interlacing, KKT existence, $\arccos$ monotonicity) remain transparently parameterized and proved in `paper.tex`.
- **O.W.L. Rating (v1.3, provisional)**: 🐦‍🔥 **O** (93 — see [`RATING.md`](RATING.md))

## Main Result

For every $5 \times 5$ real symmetric entrywise nonnegative matrix $A$ with ordered eigenvalues $\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 \ge \lambda_5$ and trace $S = \operatorname{tr}(A) \in [0, \tfrac{1}{2}\lambda_1)$ ($\lambda_1 > 0$),
$$4(\lambda_1 - S)\lambda_3^2 + 2\lambda_1(\lambda_1 - 2S)\lambda_3 - \lambda_1^2(\lambda_1 - S) \le 0,$$
equivalently
$$\lambda_3 \le t^*(S/\lambda_1)\,\lambda_1, \qquad t^*(s) = \frac{2s - 1 + \sqrt{8s^2 - 12s + 5}}{4(1 - s)}.$$

The bound is **100% sharp for every $s \in [0, \frac{1}{2})$**, attained by the explicit 1-loop mirror-symmetric weighted $C_5$ matrix $A^*(s)$ with diagonal $(s, 0, 0, 0, 0)$, edges $a = \sqrt{\frac{1 - s(1+2t^*(s))}{4}}$ on $(0,1),(0,4)$, $b = \sqrt{t^*(s)(t^*(s) + 1/2)}$ on $(1,2),(3,4)$, and $c = \frac{1}{2}$ on $(2,3)$, whose exact spectrum is
$$\bigl(1,\; t^*(s),\; t^*(s),\; s - \tfrac{1}{2} - t^*(s),\; -\tfrac{1}{2} - t^*(s)\bigr).$$

This strictly improves the recent linear bound $\lambda_3 < \frac{4\lambda_1 + S}{9}$ of Jin, Ke, and Sui ([arXiv:2608.19435](https://arxiv.org/abs/2608.19435), Aug 2026) to exact sharpness on the entire low-trace interval $[0, \frac{1}{2}\lambda_1)$, unifying Spector's trace-zero theorem ($s = 0$, $t^*(0) = \frac{\sqrt{5}-1}{4}$) and the Loewy–Spector boundary ($s = \frac{1}{2}$, $t^*(\frac{1}{2}) = \frac{1}{2}$).

| Trace $s$ ($\lambda_1 = 1$) | Exact bound $t^*(s)$ | Jin–Ke–Sui (2026) $(4+s)/9$ | Strict improvement |
| ---: | ---: | ---: | ---: |
| 0.00 | 0.3090170 | 0.4444444 | 0.1354275 |
| 0.10 | 0.3249621 | 0.4555556 | 0.1305935 |
| 0.25 | 0.3603796 | 0.4722222 | 0.1118426 |
| 0.40 | 0.4235641 | 0.4888889 | 0.0653248 |
| 0.49 | 0.4902904 | 0.4988889 | 0.0085985 |

## Proof Architecture

1. **Irreducibility & Nonsmooth KKT Complementarity**: Every global maximizer $A \in \mathcal{K}_S$ ($S \in (0, \frac{1}{2})$) is irreducible with $\lambda_4 < t = \lambda_3 \le \lambda_2 < 1$. LICQ holds on $\mathcal{S}_5$, yielding a complementary commuting nonnegative matrix $M = \alpha v_1 v_1^T - \mu_2 v_2 v_2^T - \mu_3 v_3 v_3^T + \beta I_5 \ge 0$ with $M \circ A = 0$, $\alpha > 0$, and connected $G(M)$.
2. **Exact $C_5$ Support Reduction**: Bipartite graphs are eliminated by Weyl's inequality, all three leaf-bearing candidates by Cauchy interlacing, and the House graph (and proper spanning trees of $\overline{C_5}$) by Jacobi tridiagonal spectral simplicity ($\operatorname{rank}(M - \beta I_5) \ge 4$ vs. multiplicity $\ge 2$ on $E_{45}$), forcing $G(A) \cong C_5$, $G(M) = \overline{C_5}$, and $\lambda_2 = \lambda_3 = t$.
3. **Self-Polar Pentagram Identity & Strict Joint Convexity**: Rescaling the $E_t$ Gram vectors by $\sqrt{\alpha}\,v_1(k)$ yields $p_k \in \mathbb{R}^2$ with $\langle p_k, p_{k+1} \rangle = 1$ and $\|p_k\|^2 = \frac{1-d_k}{t-d_k}$, forcing $\sum_{k=0}^4 \arccos\sqrt{g_t(d_k)g_t(d_{k+1})} = 2\pi$ ($g_t(x) = \frac{t-x}{1-x}$). A 4-line Schur-complement calculation proves strict joint convexity of $(x,y) \mapsto \arccos\sqrt{g_t(x)g_t(y)}$ on $[0, t)^2$, forcing $d$ to a simplex vertex $(S, 0, 0, 0, 0)$.

## Files & Reproducibility

- [`paper.tex`](paper.tex) — Complete self-contained LaTeX manuscript.
- [`verify_sniep5.py`](verify_sniep5.py) — Standalone SymPy/NumPy/SciPy verification script (graph classification, exact characteristic polynomial, trigonometric factorization, Schur-complement identity, Hessian eigenvalues, simplex maximum, and unconstrained 15-variable optimization stress test).
- [`PRIORITY.md`](PRIORITY.md) — Documented multi-channel priority and prior-art audit.
- [`RATING.md`](RATING.md) — O.W.L. v1.3 self-assessment.

Run independent verification:
```bash
python3 verify_sniep5.py
```
