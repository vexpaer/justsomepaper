# Disproof of Laugesen's Conjecture C on Concavity of the Second Robin Eigenvalue for Convex Domains

**Author:** Ximing Wang  
**Date:** 2026-12-11  
**Target Problem:** Richard S. Laugesen, *The Robin Laplacian—Spectral conjectures, rectangular theorems*, J. Math. Phys. **60** (2019), no. 12, 121507 ([arXiv:1905.07658](https://arxiv.org/abs/1905.07658); DOI: [10.1063/1.5116253](https://doi.org/10.1063/1.5116253)), **Conjecture C** (Section II.B):  
> *For convex bounded domains $\Omega \subset \mathbb{R}^n$, the second eigenvalue $\lambda_2(\Omega; \alpha)$ is a concave function of $\alpha > 0$.*

**Lean 4 Formalization Status:** 未形式化 (Not formalized in Lean 4; no CI badge claimed).  
**Verification:** 100% purely analytic, self-contained proof in [`paper.tex`](paper.tex) (compiled cleanly with `pdflatex`), independently audited by [`verify_laugesen_conj_c.py`](verify_laugesen_conj_c.py) (SymPy exact ODE/series checks, 1D Sturm–Liouville asymptotic convergence in dimensions $n = 2, 3, 4$, and mesh-refined 2D $P_1$ finite-element verification on an explicit convex trapezoid).

## Main Results

1. **Theorem 1.1 (Convex polytope counterexamples in every dimension $n \ge 2$):** For the thin convex tapered frustum
   $$\Omega_{\varepsilon,\delta} = \bigl\{(x, y) \in (0,1) \times \mathbb{R}^{n-1} : 0 < y_j < \varepsilon(1 - \delta x) \text{ for } j = 1,\dots,n-1\bigr\}$$
   (a four-vertex convex right trapezoid when $n = 2$), the rescaled eigenvalues $\lambda_k(\Omega_{\varepsilon,\delta}; \varepsilon\tilde{\alpha})$ converge quantitatively at rate $O(\varepsilon)$ as $\varepsilon \to 0^+$ to the eigenvalues $\tilde{\lambda}_k(\delta; \tilde{\alpha})$ of a 1D weighted Sturm–Liouville operator whose second derivative at $\tilde{\alpha} = 0$ satisfies the exact dimension-universal closed-form limit
   $$\lim_{\delta \to 0^+} \frac{1}{\delta^2}\left.\frac{\partial^2 \tilde{\lambda}_2(\delta; \tilde{\alpha})}{\partial \tilde{\alpha}^2}\right|_{\tilde{\alpha}=0} = (n - 1)^2\,\frac{\pi^2 + 21}{6\pi^4} > 0.$$
   For $0 < \varepsilon \ll \delta \ll 1$, there exist $0 < \alpha_0 < \alpha_1 < \alpha_2$ with $\alpha_1 = \frac{1}{2}(\alpha_0 + \alpha_2)$ such that
   $$\lambda_2(\Omega_{\varepsilon,\delta}; \alpha_0) + \lambda_2(\Omega_{\varepsilon,\delta}; \alpha_2) > 2\,\lambda_2(\Omega_{\varepsilon,\delta}; \alpha_1),$$
   disproving Laugesen's Conjecture C in every dimension $n \ge 2$.
2. **Corollary 1.2 ($C^\infty$ strictly convex counterexamples):** By Hausdorff approximation of $\Omega_{\varepsilon,\delta}$ and continuity of Robin eigenvalues of convex domains, the same strict three-point non-concavity holds for $C^\infty$-smooth strictly convex domains in every dimension $n \ge 2$.
3. **Concrete 2D Verification:** On the convex right trapezoid with vertices $(0,0), (1,0), (1, 0.02), (0, 0.10)$ ($\varepsilon = 0.10, \delta = 0.80$), mesh-refined 2D $P_1$ FEM computations at $\alpha \in \{0.002, 0.004, 0.006\}$ confirm $\lambda_2(0.002) + \lambda_2(0.006) - 2\lambda_2(0.004) \approx +3.421 \times 10^{-5} > 0$ ($\lambda_2'' \approx +8.55$).

## Files
- [`paper.tex`](paper.tex) — Complete self-contained LaTeX manuscript.
- [`verify_laugesen_conj_c.py`](verify_laugesen_conj_c.py) — Independent SymPy + 1D/2D FEM verification script.
- [`PRIORITY.md`](PRIORITY.md) — Multi-channel novelty and prior-art audit record.
- [`RATING.md`](RATING.md) — O.W.L. v1.3 self-assessment.
- [`CITATION.cff`](CITATION.cff) — Citation metadata.
