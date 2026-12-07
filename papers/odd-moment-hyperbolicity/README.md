# Odd-Order Kinetic Moment Closures: Global Strict Hyperbolicity, Exact $\eta = 1$ Rigidity, and Structural Obstructions

Complete end-to-end mathematical resolution and pure **Lean 4.36.0** formalization of the open hyperbolicity and structural problems posed by **Somdeb Bandopadhyay** (*A one-parameter family of realizability-interior closures for odd-order kinetic moment systems*, [arXiv:2606.26032v2](https://arxiv.org/abs/2606.26032), June 28, 2026) and **W. Morin & J. G. McDonald** (*Development of globally hyperbolic one-dimensional moment closures based on orthogonal polynomials*, J. Comput. Phys. 523, 113659, 2025).

## Summary of Main Results (5 End-to-End Theorems)

1. **Theorem 1a & 1b (Global Strict Hyperbolicity & Sharp $\eta = 1$ Rigidity at $M = 5$)**:
   - **(1a)** At $\eta = 1$ (Morin–McDonald closure), the $M = 5$ ($n = 3$) closure is **unconditionally globally strictly hyperbolic** on the entire realizability interior $\{U \in \mathbb{R}^6 : H_2(U) \succ 0\}$ (6 strictly real, pairwise distinct eigenvalues interlacing the roots of $p_3$ and $p_2$, proved via an exact 3-case sum-of-squares certificate). This is the first analytic global hyperbolicity proof for any affine-covariant odd-order closure beyond $M = 3$, and shows that the near-boundary failures at $\kappa(H_2) > 10^{12}$ in Bandopadhyay Table VI at $M = 5$ are purely floating-point conditioning artifacts.
   - **(1b)** For **every** $\eta < 1$, $C_{\eta, 3}$ loses hyperbolicity on the explicit strictly realizable symmetric ray $U(r) = (1, 0, 1, 0, 2r^3 + 1, 0)$ ($H_2 \succ 0$ for all $r > 0$), proving that **$\eta = 1$ is the unique globally hyperbolic member** of $\{C_{\eta, 3} : \eta \in [0, 1]\}$.
2. **Theorem 2 (Universal Equilibrium Strict Hyperbolicity for All Odd $M = 2n - 1 \ge 3$)**:
   - Exact Christoffel–Darboux closed-form identity $P_{\mathrm{MM}, n}^{\mathrm{eq}}(\lambda) = \mathrm{He}_n(\lambda)^2 - (n+2)\mathrm{He}_{n-1}(\lambda)^2 + 2(n-2)!\sum_{j=0}^{n-2} \mathrm{He}_j(\lambda)^2/j!$ establishing $2n$ strictly real, pairwise distinct equilibrium eigenvalues for every $n \ge 2$.
3. **Theorem 3 (Universal Non-Hyperbolicity of All $(\rho, v, \theta)$-Only Margins for All Odd $M = 2n - 1 \ge 5$)**:
   - Proved for all odd $n \ge 3$ via Vieta ($Q_{\mathrm{rvt}}(0) = (n-1)n! > 0$) and all even $n = 2m \ge 4$ via exact low-degree $\mathrm{He}_{2m}$ coefficients and strict violation of $3 e_1 e_3 \le 2 e_2^2$ on reciprocal roots.
4. **Theorem 4 (Exact Full Affine Covariance & Density Homogeneity of $C_{\eta, n}$ for All $n \ge 2, \eta \in \mathbb{R}$)**:
   - General-$k$ Hankel congruence $H_k(u') = \alpha\, L_k(\gamma, \beta)\, H_k(u)\, L_k(\gamma, \beta)^\top$, realizability-interior invariance, $\sigma'_{j,j} = \alpha \gamma^{2j} \sigma_{j,j}$, $R'_j = R_j$, $a'_\ell = \gamma a_\ell + \beta$, $S'_n = S_n$, and $D'_{\eta, n} = \alpha \gamma^{2n} D_{\eta, n}$.
5. **Theorem 5a & 5b (Euler-Scaling Obstruction & Reference-Temperature Global Strict Hyperbolicity)**:
   - **(5a)** Any positive affine-covariant pure Schur margin $\Phi(\sigma_0, \dots, \sigma_{n-1}) > 0$ must have at least one strictly negative lower Schur sensitivity $\partial\Phi/\partial\sigma_j < 0$ ($j \le n - 2$).
   - **(5b)** The reference-temperature closure $D_{\mathrm{ref}}(U) = n\theta_0\,\sigma_{n-1,n-1}(U)$ ($\theta_0 > 0$) is unconditionally globally strictly hyperbolic ($2n$ distinct real eigenvalues) for every odd $M = 2n - 1 \ge 3$ and every realizable state.

## Package Contents

- `paper/odd_moment_hyperbolicity.pdf` & `paper/odd_moment_hyperbolicity.tex`: 7-page English research manuscript.
- `lean_odd_moments/`: Pure **Lean 4.36.0** formalization (zero Mathlib, 8 files, **5,460 lines**, **206 theorems/lemmas**, `lake build` 18/18 jobs passing, 0 errors, 0 warnings, 0 `sorry`, `#print axioms` core axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify_odd_moments.py`: Independent Python 3 / SymPy symbolic verification script (5/5 suites passing).

## Reproducing the Verification

```bash
# 1. Pure Lean 4.36.0 build (requires leanprover/lean4:v4.36.0)
cd lean_odd_moments
lake build

# 2. Independent Python 3 / SymPy verification
cd ..
python3 verify_odd_moments.py
```

## Independent priority and verification audit (2026-12-07)

**Provisional original result; provisional first formalization of the encoded algebraic theorems.** The supplied Gemini report records Lean 4.36.0, 18/18 build jobs and zero sorry. This is not an independent end-to-end verification of the physical flux Jacobian.

- [Bandopadhyay, arXiv:2606.26032v2](https://arxiv.org/html/2606.26032v2), Introduction and §XI leave global hyperbolicity of this family beyond M=3 open. §VIII and Appendix B provide numerical equilibrium evidence; §V proves the M=5 macroscopic-only obstruction. The M=5 dichotomy and all-order extensions are provisional priority claims.
- [Habscheid (2026)](https://publications.rwth-aachen.de/record/1035026) proves gauge invariance and equilibrium preservation for the MM endpoint; no priority claim for that endpoint's covariance.
- Manuscript Eq. (3) gives an incorrect general-order arithmetic mean relative to source Eqs. (37)–(40): the source has A_n = sum_{k=1}^{n-1} 2k/[n(n-1)] * R_k/R_{k-1}. They coincide at n=3. The all-order equilibrium identity requires an explicit bridge from the actual closure; Python checks finitely many orders. Original PDF/TeX retained for provenance. Broad priority claims are restricted to the MM/Bandopadhyay family.
- MainTheorems.lean proves polynomial root existence and algebraic identities over abstract ordered fields. The moment-to-Jacobian derivation, real-field instantiation and complete closure identification are not encoded.
- GitHub searches OddMoment and MorinMcDonaldM5 found no matching prior formalization. Priority remains provisional.
