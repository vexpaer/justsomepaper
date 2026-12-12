# Sharp Dimensional Dichotomy for Negative Robin Eigenvalues on Locally Deformed Half-Spaces

**Author:** Ximing Wang  
**Status:** Provisional first complete resolution of AIM Open Problem 1.4 (V. Lotoreichik, `http://aimpl.org/shapesurface/1/`)  
**Formalization Status:** 未形式化 (Not formalized in Lean 4; purely analytic proof + independent SymPy & axisymmetric FEM verification in `verify_lotoreichik_14.py`)  
**O.W.L. Rating (v1.3):** 🐦‍🔥 **O** (Provisional, Total = 92; see [`RATING.md`](RATING.md))

## Main Result

We resolve Vladimir Lotoreichik's AIM Open Problem 1.4 (*Shape optimization with surface interactions* — The Robin Laplacian, `http://aimpl.org/shapesurface/1/`), which asks whether the attractive Robin Laplacian $H_\alpha^\Omega = -\Delta_\alpha^\Omega$ ($\alpha < 0$, $\partial_\nu u + \alpha u = 0$ on $\partial\Omega$) on a nontrivial locally perturbed half-space $\Omega \subset \mathbb{R}^d$ always has negative discrete eigenvalues strictly below the essential spectrum threshold $-\alpha^2$.

We establish a **sharp dimensional dichotomy at $d = 3$**:

1. **Essential spectrum (Proposition 1):** For every $d \ge 2$, every locally perturbed Lipschitz half-space $\Omega \subset \mathbb{R}^d$, and every $\alpha < 0$, $\sigma_{\mathrm{ess}}(H_\alpha^\Omega) = [-\alpha^2, \infty)$.
2. **Dimensions $d \in \{2, 3\}$ — Universal existence without graph assumptions (Theorem 1):** For *every* nontrivial locally perturbed Lipschitz half-space $\Omega \subset \mathbb{R}^d$ (allowing overhangs, cavities, corners, and interior or attached obstacles) and *every* $\alpha < 0$, $\inf\sigma(H_\alpha^\Omega) < -\alpha^2$, so $\sigma_{\mathrm{disc}}(H_\alpha^\Omega) \neq \emptyset$.
3. **Dimensions $d \ge 4$ — Complete disproof via Hardy coercivity (Theorem 2):** The answer is **negative** in every dimension $d \ge 4$. For any $f \in W^{1,\infty}_c(\mathbb{R}^{d-1})$ supported in $\overline{B_R'(0)}$ with $M := \|\nabla' f\|_{L^\infty(\mathbb{R}^{d-1})}$, on $\Omega_f = \{x_d > f(x')\}$:
   $$M \le \frac{1}{10} \quad\text{and}\quad \frac{2|\alpha| R M}{d - 3} \le \frac{1}{6} \quad\Longrightarrow\quad \sigma_{\mathrm{disc}}(H_\alpha^{\Omega_f}) = \emptyset.$$
   In particular, for every $d \ge 4$, every nontrivial $f \in C_c^\infty(\mathbb{R}^{d-1})$, and every $\alpha < 0$, the smooth nontrivial locally deformed half-space $\Omega_{\varepsilon f}$ has **no eigenvalues below $-\alpha^2$** for all $0 < |\varepsilon| \le \min\bigl(\frac{1}{10M}, \frac{d-3}{12|\alpha|RM}\bigr)$.
4. **Critical coupling phase transition in $d \ge 4$ (Corollary 3):** For every $d \ge 4$ and nontrivial $f \in C_c^2(\mathbb{R}^{d-1})$ (or indentation $f \in W^{1,\infty}_c$ with $\operatorname{ess\,inf} f < 0$) satisfying $M \le 1/10$, there is a strictly positive critical coupling threshold $\beta_c(d,f) \in \bigl[\frac{d-3}{12RM}, \infty\bigr)$ separating empty discrete spectrum (weak coupling) from nonempty discrete spectrum (strong coupling).

## Prior Work & Attribution

- **Exner–Minakov (2014)** (*J. Math. Phys.* 55, 122101, `arXiv:1406.7624`): proved existence of discrete eigenvalues below $-\alpha^2$ for smooth planar ($d = 2$) local deformations of a half-plane.
- **Exner–Minakov–Parnovski (2014)** (*Port. Math.* 71) and **Pankrashkin–Popoff (2015)** (*Calc. Var. PDE* 54): proved strong-coupling ($\alpha \to -\infty$) curvature asymptotics.
- **UnsolvedMath (partial triage note):** recorded a partial positive result restricted to compact graph deformations in $d \in \{2, 3\}$, leaving general non-graph perturbations and all dimensions $d \ge 4$ open.
- **Watanabe (Oct 2026)** (`arXiv:2610.30575`): studied scattering on locally perturbed impedance half-spaces in $d \ge 3$ and explicitly noted that existence/absence of eigenvalues below the essential spectrum was open.

## Files

- `lotoreichik_prob14.tex` — Complete self-contained LaTeX manuscript (compiles cleanly with `pdflatex`, 10 pages, 0 errors).
- `verify_lotoreichik_14.py` — Independent SymPy symbolic verification of all algebraic/coercivity bounds and axisymmetric $Q_1$ FEM verification across $d = 2, 3, 4, 5$.
- `RATING.md` — O.W.L. v1.3 rating assessment.
- `CITATION.cff` — Citation metadata.
