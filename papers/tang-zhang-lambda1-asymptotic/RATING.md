# O.W.L. Research Rating (v1.3 — Provisional)

- **Project**: `papers/tang-zhang-lambda1-asymptotic`
- **Grade**: 🐦‍🔥 **O** (**Outstanding**)
- **Total**: **94** (provisional internal assessment under `RATING_POLICY.md` v1.3)
- **Assessment Date**: 2026-12-11
- **Formalization Status**: 未形式化 (Not formalized in Lean 4; 100% purely analytic proof + Python/SymPy audit `verify_tang_zhang_lambda1.py` 7/7 PASS)

## Dimension Breakdown

| Dimension | Score | Reference Weight | Rationale |
| --- | ---: | ---: | --- |
| Difficulty | 24 | 25 | Closes the sharpest $\ell^1$ endpoint ($\lambda = 1$) of the Tang–Zhang hierarchy asymptotically for all $n \ge N_0$ without computer interval arithmetic, overcoming the severe complex-phase cancellation and near-boundary ($a \to 1^-$) obstructions where quadratic ($\lambda = 2$) and Sendov ($\lambda = \infty$) methods fail. |
| Originality | 24 | 25 | Introduces five original analytic mechanisms: Theorem O (exact complex IBP identity cancelling MDOI boundary terms identically), 1-line Theorem I / Theorem I-Beta-Exp, Theorem P+ (universal phase-independent $S_{\mathrm{big}}$ excision), Theorem Q (universal-phase exact antiderivative identity + exact $\delta$-cancellation + exact monotonicity of $R(x)e^{-x}$ on $[-0.86, 1]$), and the 3-term positive quadratic closing the near-positive cone. |
| Importance | 19 | 20 | Resolves asymptotically Conjecture 1.10 of Tang–Zhang (2025) / Conjecture 19 of Tao (2026) / Conjecture 1.2 of Zhang (2026) at its strongest endpoint $\lambda = 1$, simultaneously proving the entire open interval $\lambda \in [1, 2)$ for $n \ge N_0$, implying Sendov's Conjecture asymptotically, and establishing Tao's weak-majorization conjecture for $n \ge N_0$. |
| Reach | 14 | 15 | Connects complex polynomial geometry, critical-point distribution (Sendov/Schoenberg/Tang–Zhang), majorization theory, and exact complex integration-by-parts identities. |
| History & Attention | 8 | 10 | Direct culmination of the 68-year Sendov Conjecture (1958) program, highlighted by Terence Tao (Aug. 2026) and Teng Zhang (Sep. 2026) as the flagship remaining open endpoint after the resolution of $\lambda = 2$. |
| Method Innovation | 5 | 5 | Purely elementary, zero-computer-aid proof architecture centered on exact algebraic antiderivatives and phase-universal excision. |
| **Total** | **94** | **100** | **Passes O-gate provisionally** |

## Gate Checks

- **A-gate**: Pass.
- **E-gate**: Pass.
- **O-gate**: Passes provisionally — resolves an internationally recognized flagship open problem in polynomial geometry (the strongest endpoint $\lambda = 1$ of the Tang–Zhang Conjecture, highlighted by Tao 2026 and Zhang 2026) for all sufficiently large degrees $n \ge N_0$ via a purely analytic, zero-computer-aid proof. Calibrated directly against Tao (2022, Acta Math., asymptotic Sendov) and `papers/borcea-p1-asymptotic-mean-deviation` (O / 95, asymptotic Borcea $p=1$ with Lean formalization).
