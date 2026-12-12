# Sharp Universal Circumradius Bounds and Positive Critical Couplings for the Exterior Robin Laplacian in Hyperbolic Space

**Status**: 🟡 Provisional first complete resolution of the Celentano–Krejčiřík–Lotoreichik Conjecture (`arXiv:2601.10280`, Jan 2026, Section 1.3 & Remark 3.11) + sharp universal circumradius ceiling in all dimensions $\mathbb{H}^d$ ($d \ge 2$).  
**Lean 4 formalization**: **未形式化 (Not formalized in Lean 4)** — 100% purely analytic proof (`hyperbolic_exterior_robin_critical.tex`, 9 pages) + independent SymPy & 50-digit `mpmath` audit (`verify_hyperbolic_robin.py`).

## Main Results

For any bounded open Lipschitz set $\Omega \subset \mathbb{H}^d$ ($d \ge 2$) with connected exterior $\Omega^{\mathrm{ext}} = \mathbb{H}^d \setminus \overline{\Omega}$, the exterior Robin Laplacian $-\Delta_\alpha^{\Omega^{\mathrm{ext}}}$ has essential spectrum $[\frac{(d-1)^2}{4}, \infty)$ and critical coupling
$$\alpha_\star(\Omega^{\mathrm{ext}}) := \sup\left\{\alpha \in \mathbb{R} : \lambda_1^\alpha(\Omega^{\mathrm{ext}}) < \frac{(d-1)^2}{4}\right\}.$$

Let $\varphi_0^{(d)}(r) = {}_2F_1(\frac{d-1}{2}, \frac{d-1}{2}; \frac{d}{2}; -\sinh^2\frac{r}{2})$ be the radial bottom-of-spectrum eigenfunction on $\mathbb{H}^d$ and $w_d(r) := -(\varphi_0^{(d)})'(r)/\varphi_0^{(d)}(r)$.

1. **Exact Closed Forms & Riccati Properties (Theorem 1.1)**:
   - $w_d : [0, \infty) \to [0, \frac{d-1}{2})$ is strictly increasing ($w_d'(r) > 0$) with $w_d(r) < \frac{d-1}{2}\tanh(r/2) < \frac{d-1}{2}$ and $w_d(r) = \frac{d-1}{2} - \frac{1}{r} + O(r^{-2})$ as $r \to \infty$.
   - In $\mathbb{H}^2$: $w_2(r) = \frac{K(\tanh^2(r/2)) - E(\tanh^2(r/2))}{2\tanh(r/2)\,K(\tanh^2(r/2))}$.
   - In $\mathbb{H}^3$: $w_3(r) = \coth r - \frac{1}{r}$; in every odd dimension $d = 2m+1$, $\varphi_0^{(d)}$ and $w_d$ are elementary via $\varphi_0^{(d+2)}(r) = -\frac{4d}{(d-1)^2\sinh r}(\varphi_0^{(d)})'(r)$.
2. **Sharp Universal Circumradius Upper Bound (Theorem 1.2)**: For every bounded Lipschitz domain $\Omega \subset \mathbb{H}^d$ with circumradius $R_{\mathrm{out}}(\Omega)$,
   $$\alpha_\star(\Omega^{\mathrm{ext}}) < w_d(R_{\mathrm{out}}(\Omega)) < \frac{d-1}{2}\tanh\!\left(\frac{R_{\mathrm{out}}(\Omega)}{2}\right) < \frac{d-1}{2},$$
   proved via the Picone identity for $\Phi(x) = \varphi_0^{(d)}(d(x, p_0))$ combined with a weighted transience trace inequality on $\Omega^{\mathrm{ext}}$.
3. **Resolution of the Celentano–Krejčiřík–Lotoreichik Conjecture & Exact Sharpness (Theorem 1.3)**: For every $R_0 > 0$ and every $\alpha < w_d(R_0)$, an elementary $C^\infty$-smooth simply-connected C-shaped Helmholtz resonator $\Omega \subset \overline{B_{R_0}}$ achieves $\lambda_1^\alpha(\Omega^{\mathrm{ext}}) < \frac{(d-1)^2}{4}$, proving
   $$\sup_{R_{\mathrm{out}}(\Omega) \le R_0} \alpha_\star(\Omega^{\mathrm{ext}}) = w_d(R_0), \qquad \sup_{\Omega} \alpha_\star(\Omega^{\mathrm{ext}}) = \frac{d-1}{2}$$
   (neither supremum is attained), and for every $\alpha < \frac{d-1}{2}$ and $N \in \mathbb{N}$ there exist smooth simply-connected domains with at least $N$ discrete eigenvalues below $\frac{(d-1)^2}{4}$.
4. **Interior Geodesic-Ball Rigidity (Theorem 1.4)**: For any bounded connected Lipschitz domain $D \subset \mathbb{H}^d$, $\lambda_1^\alpha(D) \ge \frac{(d-1)^2}{4}$ for all $\alpha \ge w_d(R_{\mathrm{out}}(D))$, with equality at $\alpha = w_d(R_{\mathrm{out}}(D))$ if and only if $D$ is a geodesic ball of radius $R_{\mathrm{out}}(D)$.

## Files
- [`hyperbolic_exterior_robin_critical.tex`](hyperbolic_exterior_robin_critical.tex) — Complete 9-page LaTeX manuscript (0 errors/warnings under `pdflatex`).
- [`verify_hyperbolic_robin.py`](verify_hyperbolic_robin.py) — Independent SymPy + 50-digit `mpmath` symbolic and numerical verification script.
