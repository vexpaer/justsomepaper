# Resolution of the Cassano–Lotoreichik Conjecture for the MIT Bag Model on Non-Convex Cones

**Author:** Ximing Wang  
**Date:** 2026-12-12  
**O.W.L. Rating (v1.3):** 🐦‍🔥 **O** (Provisional, 92)  
**Formalization status:** 未形式化 (Not formalized in Lean 4; 100% purely analytic proof + independent symbolic & 50-digit numerical audit in [`verify_cassano_lotoreichik.py`](verify_cassano_lotoreichik.py)).

## Target Open Problem

Resolves **Remark 2.4** of B. Cassano and V. Lotoreichik, *Self-adjointness for the MIT bag model on an unbounded cone*, *Mathematische Nachrichten* **297** (2024), no. 3, 1006–1041 (`DOI: 10.1002/mana.202200386`, [`arXiv:2201.08192`](https://arxiv.org/abs/2201.08192)):

> Does the angular spin–orbit operator $K_\omega$ on a non-convex circular cone $\mathcal{C}_\omega \subset \mathbb{R}^3$ of half-aperture $\omega \in (\pi/2, \pi)$ satisfy $\sigma(K_\omega) \cap [-1/2, 1/2] = \emptyset$, so that the minimal MIT bag Dirac operator $D_\omega$ is essentially self-adjoint with $\operatorname{dom}(\overline{D_\omega}) = H^1_{\mathrm{MIT}}(\mathcal{C}_\omega; \mathbb{C}^4)$?

## Main Results

1. **Unified Riccati Barrier & Spectral Gap (Theorem 1.1):** For every half-aperture $\omega \in (0,\pi)\setminus\{\pi/2\}$ and every azimuthal mode $k \in \mathbb{Z}$,
   $$\sigma(\widetilde{T}_k) \cap [-1/2, 1/2] = \emptyset \implies \sigma(K_\omega) \cap [-1/2, 1/2] = \emptyset,$$
   and for all $k \notin \{0, -1\}$, the stronger gap $\sigma(\widetilde{T}_k) \cap [-1, 1] = \emptyset$ holds. The proof uses an exact first-order Riccati ODE for the Ferrers associated Legendre ratio $R(\theta) = (\lambda+k+1) P_\lambda^{-k-1}(\cos\theta) / P_{\lambda-1}^{-k}(\cos\theta)$, yielding the exact barrier derivative
   $$\left. R'(\theta) \right|_{R(\theta)=1} = \frac{(\sin\theta - 1)\bigl(2k + 1 - 2\lambda\sin\theta\bigr)}{\sin\theta\cos\theta},$$
   which simultaneously proves both the non-convex ($\omega \in (\pi/2,\pi)$) and convex ($\omega \in (0,\pi/2)$) regimes.
2. **Sharp Bracket, Endpoint Limits, and Uniform Spectral Gap (Theorem 1.2):** For every $\omega \in (\pi/2,\pi)$, $\lambda_{\min}(\omega) \in (1/2, 1)$ is attained in modes $k \in \{0,-1\}$, obeys $\lim_{\omega \to (\pi/2)^+} \lambda_{\min}(\omega) = \lim_{\omega \to \pi^-} \lambda_{\min}(\omega) = 1$, and admits a strictly positive uniform gap
   $$\lambda_* := \inf_{\omega \in (0,\pi)\setminus\{\pi/2\}} \lambda_{\min}(\omega) > \tfrac{1}{2}$$
   (numerically $\lambda_* \approx 0.791527176811$ at $\omega_* \approx 0.782361464715\,\pi$).
3. **Full Resolution & Uniform Hardy/Coulomb Stability (Corollaries 1.3–1.4):** For all $\omega \in (0,\pi)$ and $m \in \mathbb{R}$, $D_\omega$ (and the quantum-dot family $D_\omega^\theta$ of Proposition 2.8) is essentially self-adjoint with $\operatorname{dom}(\overline{D_\omega}) = H^1_{\mathrm{MIT}}(\mathcal{C}_\omega; \mathbb{C}^4)$, and satisfies the uniform radial Hardy bound $\|D_\omega u\|^2 \ge c_* \||x|^{-1} u\|^2$ with $c_* = (\lambda_* - 1/2)^2 \approx 0.084988 > 0$, ensuring essential self-adjointness of Coulomb perturbations $D_\omega - \nu|x|^{-1}$ for $|\nu| < \lambda_* - 1/2 \approx 0.291527$ uniformly across all circular cones.

## Files

- [`cassano_lotoreichik_mit_cone.tex`](cassano_lotoreichik_mit_cone.tex) — Complete self-contained LaTeX manuscript (compiles cleanly with `pdflatex` to 9 pages).
- [`verify_cassano_lotoreichik.py`](verify_cassano_lotoreichik.py) — Independent `SymPy` symbolic proof verification (general $m \ge 1$ and $m = 0,\dots,15$ + Riccati barrier derivatives) and 50-digit `mpmath` numerical verification.
- [`NOVELTY_CHECK.md`](NOVELTY_CHECK.md) — Multi-channel novelty audit record.
- [`RATING.md`](RATING.md) — O.W.L. v1.3 self-assessment.
- [`CITATION.cff`](CITATION.cff) — Citation metadata.
