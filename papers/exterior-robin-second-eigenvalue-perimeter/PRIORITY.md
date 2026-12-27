# Priority and Prior Work Assessment

## Target Problem

- **Krejčiřík–Lotoreichik Conjecture 1.2(b)** ([*Calc. Var. Partial Differ. Equ.* **63** (2024), Art. 223](https://arxiv.org/abs/2307.14286)): fixed-perimeter isoperimetric maximization of the second exterior Robin eigenvalue $\lambda_2^\alpha(\Omega^{\mathrm{c}}) \le \lambda_2^\alpha(B_R^{\mathrm{c}})$ for bounded planar domains $\Omega$ of perimeter $L = 2\pi R$.
- **Open Status Confirmation (Oct–Nov 2026):**
  - Krejčiřík & Lotoreichik (25 Oct 2026), *Optimization of the second Robin eigenvalue on a planar exterior domain under fixed area constraint* ([`arXiv:2610.34320`](https://arxiv.org/abs/2610.34320)) resolved Conjecture 1.2(a) (fixed area) for convex planar domains and explicitly left fixed perimeter (Conjecture 1.2(b)) and non-convex domains open.
  - Listed as `M17 Exterior Robin second eigenvalue, fixed perimeter` with status `open` in [`arXiv:2611.28827`](https://arxiv.org/pdf/2611.28827) (20 Nov 2026).

## Claimed Contribution & Scope

- **Mathematics (🟡 Provisional First):** First complete purely analytic, zero-computer-aid proof of Krejčiřík–Lotoreichik Conjecture 1.2(b) for all centrally symmetric convex planar domains and all $\alpha \in \mathbb{R}$ (strict for non-disks when $\alpha < -1/R$), together with a non-convex near-critical theorem for all centrally symmetric simply connected Lipschitz domains on $\alpha \in [\alpha_0/R, 0)$ ($\alpha_0 \approx -1.240976$) giving $\alpha_\star(\Omega^{\mathrm{c}}) \ge -2\pi/L$ without convexity.
- **Prior Work Credited:** Krejčiřík–Lotoreichik (2018, 2020) for $\lambda_1^\alpha(\Omega^{\mathrm{c}})$; Krejčiřík–Lotoreichik (2024, `arXiv:2307.14286`) for Conjecture 1.2, the isoelastic surrogate, and centrally symmetric star-shaped inclusion monotonicity; Krejčiřík–Lotoreichik (Oct. 2026, `arXiv:2610.34320`) for fixed-area convex domains via distance-varying parallel-coordinate phase; Carleman (1921) for the $H^1$ Hardy-space inequality.
- **Remaining Open Scope:** Removing central symmetry for general non-symmetric convex domains under fixed perimeter, and removing convexity at large $|\alpha|$ ($k > 9/20$).
- **Lean Formalization:** **未形式化** (Not formalized in Lean 4; no Lean priority claim).
