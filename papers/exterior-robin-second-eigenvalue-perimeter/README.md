# Isoperimetric Optimization of the Second Robin Eigenvalue on Planar Exterior Domains with Central Symmetry

**Status:** Provisional first complete purely analytic, zero-computer-aid resolution of Krejčiřík–Lotoreichik Conjecture 1.2(b) ([*Calc. Var. Partial Differ. Equ.* **63** (2024), 223](https://arxiv.org/abs/2307.14286); listed open in [Krejčiřík–Lotoreichik, Oct. 2026](https://arxiv.org/abs/2610.34320) and `arXiv:2611.28827` as Problem M17) for all centrally symmetric convex planar domains and all $\alpha \in \mathbb{R}$, plus all centrally symmetric simply connected Lipschitz domains (without convexity) in the near-critical regime $\alpha \in [\alpha_0/R, 0)$.

**Formalization status:** **未形式化** (Not formalized in Lean 4; no Lean CI badge).

## Main Results

1. **Theorem 1.1 (Fixed-perimeter optimization for centrally symmetric convex domains):** For every bounded centrally symmetric $C^2$ convex planar domain $\Omega$ of perimeter $L = 2\pi R$ and the disk $B_R$ of the same perimeter,
   $$\lambda_2^\alpha(\Omega^{\mathrm{c}}) \le \lambda_2^\alpha(B_R^{\mathrm{c}}) \qquad \forall \alpha \in \mathbb{R},$$
   with strict inequality whenever $\Omega$ is not a disk and $\alpha < -1/R$. (Non-strict inequality extends to all centrally symmetric convex domains by smooth Hausdorff approximation.)
2. **Theorem 1.2 (Non-convex near-critical regime & critical coupling):** Without any convexity assumption, for every bounded centrally symmetric simply connected Lipschitz domain $\Omega$ of perimeter $L = 2\pi R$ and every $\alpha \in [\alpha_0/R, 0)$ where $\alpha_0 := \frac{9}{20} K_1'(\frac{9}{20})/K_1(\frac{9}{20}) \approx -1.240976$,
   $$\lambda_2^\alpha(\Omega^{\mathrm{c}}) \le \lambda_2^\alpha(B_R^{\mathrm{c}})$$
   (strict for non-disks when $\alpha \in [\alpha_0/R, -1/R)$), yielding the sharp isoperimetric critical-coupling bound $\alpha_\star(\Omega^{\mathrm{c}}) \ge -2\pi/L$.

## Proof Structure (Two Overlapping Computer-Free Regimes)

- **Regime 1 ($k \in (0, \tfrac{9}{20}]$):** Exterior Riemann map $\Phi : \{|z|>1\} \to \Omega^{\mathrm{c}}$ ($\Phi(-z) = -\Phi(z)$) + **Carleman's 1921 $H^1$-inequality** ($c^2 + \sum_{n\ge 1} \frac{n^2|a_n|^2}{n+2} \le 1$) + two-line Lommel–Bessel bound $(n+2)R_n(k) \le \frac{3}{4}K_1(k)^2 / \int_1^\infty K_1(kr)^2 r\,\mathrm{d}r < 1$, certified in exact rational arithmetic via the Riccati sub-solution $L_2(x) = \frac{10x^2+3x}{10x^2+8x+1}$ for $K_0/K_1$.
- **Regime 2 ($k \ge \tfrac{2}{5}$):** Exterior parallel coordinates with distance-varying phase $\phi(s,t) = \frac{s+t\theta(s)}{1+t}$ and **second-antiderivative exponential amplitude** $A(s) = e^{\gamma\Psi(s)}$ ($\Psi' = -(\theta - s)$, $\gamma = -E_1(k)/I_0(k) < 0$). Two exact global integrations by parts yield $q(u_+) \le \frac{I_0(k)I_3(k) - E_1(k)^2}{I_0(k)} \int_0^{2\pi} A^2\psi^2\,\mathrm{d}s$, whose strict negativity for $x = 2k \ge \tfrac{4}{5}$ reduces via $E_1(k) = \tfrac{1}{2}(K_1(k)^2 - I_2(k))$, Riccati sub-solution $L_1(x) = \frac{x}{x+1/2}$, and exponential-integral convexity to a single degree-8 polynomial $P(x)$ whose Taylor shift $P(\tfrac{4}{5}+t)$ has all 9 coefficients strictly positive in $\mathbb{Q}$.

## Files

- `paper.tex` — Complete self-contained LaTeX manuscript (compiles cleanly with `pdflatex`, 11 pages, 0 errors).
- `verify_all.py` — Independent SymPy ($\mathbb{Q}$) + SciPy verification suite (4/4 suites PASS).
- `PRIORITY.md` — Priority assessment, literature search record, and scope statement.
