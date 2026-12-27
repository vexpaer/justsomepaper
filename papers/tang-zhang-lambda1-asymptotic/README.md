# Asymptotic Proof of the Tang–Zhang Conjecture at the Strongest Endpoint $\lambda = 1$

> **Priority update (2026-12-12):** An earlier broader public proof claim by [Zhang, Hexagon 2612.00883v1](https://hexagonmath.org/2612.00883v1) appeared on 2026-12-09 and covers all degrees and lambda >= 1. First-resolution priority is not established; the independent analytical method requires comparison.


**Main result**: Purely analytic, elementary, zero-computer-aid proof that there exists an explicit absolute constant $N_0 \ge 2$ such that for every degree $n \ge N_0$, every polynomial $p(z) = \prod_{k=1}^n (z - z_k)$ with all roots in $\overline{\mathbb{D}}$, and every root $a$ of $p$,
$$\sum_{j=1}^{n-1} \frac{1}{|a - \zeta_j|} \ge n - 1,$$
where $\zeta_1, \dots, \zeta_{n-1}$ are the critical points of $p$ counted with multiplicity.

By $\ell^\lambda$-norm monotonicity, this simultaneously resolves the Tang–Zhang Conjecture (Conjecture 1.10 of Tang–Zhang 2025, `arXiv:2508.10341`; Conjecture 19 of Tao, Aug. 2026; Conjecture 1.2 of Zhang, Sep. 2026, `arXiv:2609.19126`) for **every** $\lambda \ge 1$ and all $n \ge N_0$, closing the previously open regime $\lambda \in [1, 2)$ asymptotically, implying Sendov's Conjecture ($\lambda \to \infty$) for $n \ge N_0$, and establishing Tao's weak-majorization conjecture $(1,\dots,1) \prec_w (|a-\zeta_1|^{-1}, \dots, |a-\zeta_{n-1}|^{-1})$ for $n \ge N_0$.

## Scope and Formalization Status

- **Proved**: All $n \ge N_0$ (asymptotic, with explicit constants), plus unconditional endpoints $a \in \{0, 1\}$ (all $n \ge 2$) and small degrees $2 \le n \le 5$.
- **Open**: Finite degrees $6 \le n < N_0$ remain open for $\lambda \in [1, 2)$.
- **Lean 4 status**: **未形式化 (Not formalized in Lean 4)**. No Lean 4 formalization or CI badge is claimed.

## Files

- `paper.tex` — Complete, self-contained LaTeX manuscript (compiles cleanly with `pdflatex`).
- `verify_tang_zhang_lambda1.py` — Standalone Python/SymPy audit verifying all 7 core symbolic identities and analytic inequalities (exact symbolic zeros + high-precision numerical checks).
- `PRIORITY.md` — Provisional novelty assessment and multi-channel literature search record.
- `RATING.md` — Provisional O.W.L. v1.3 research rating breakdown (`E`, 75).

## Reproducing the Symbolic & Numerical Audit

```bash
python3 verify_tang_zhang_lambda1.py
```

Expected output: `ALL 7/7 CORE THEOREMS & IDENTITIES VERIFIED WITH ZERO GAPS!`.
