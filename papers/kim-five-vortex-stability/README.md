# Complete Stability Classification of Five Identical Planar Point Vortices: Resolution of Woojin Kim's Conjecture

**Author:** Ximing Wang.

This package contains a complete, self-contained mathematical proof, a pure Lean 4.36.0 formalization (zero Mathlib, zero custom axioms, zero `sorry`, zero `native_decide`), and an independent zero-dependency Python 3 verification script resolving **Woojin Kim's Conjecture on the five-vortex system** (arXiv:2609.15090v2, Remark 1.5, p. 3).

## Main Result

Combining Jie Wang's complete algebraic classification of all five physical relative equilibria of five identical planar point vortices (arXiv:2610.00358) with the universal harmonic-Hessian spectral identity $L^2 = M^2 - 4I$ ($L = JH$), exact symbolic computation over exact algebraic number fields, and zero-calculus Möbius–Descartes root/sign certification, we prove:

| Configuration | Reduced Spectral Cubic $P_3(\tau)$ | Morse Index | Unstable Real Modes $\lambda > 0$ | Stability |
| :--- | :--- | :---: | :---: | :--- |
| Regular Pentagon | $\tau(\tau - 1)^2$ | 0 | 0 | Nonlinearly orbitally stable (global min) |
| Centered Square | $(\tau - 4/25)(\tau - 16/5)^2$ | 0 | 0 | Nonlinearly orbitally stable (strict local min) |
| Nonclassical $E_-$ | $0 < \tau_3 < 1 < \tau_2 < 4 < \tau_1$ | 1 | 1 ($\approx 1.1977$) | Unstable saddle (linearly & Lyapunov unstable) |
| Nonclassical $E_+$ | $0 < \tau_3 < 4 < \tau_2 < 14 < \tau_1$ | 2 | 2 ($\approx 2.7316, 4.1347$) | Unstable saddle (linearly & Lyapunov unstable) |
| Collinear $H_5$ | $(\tau - 16)(\tau - 36)(\tau - 64)$ | 3 | 3 ($2\sqrt{3}, 4\sqrt{2}, 2\sqrt{15}$) | Unstable saddle (linearly & Lyapunov unstable) |

## Contents

- `Kim_2026_Five_Vortex_Stability.pdf` / `.tex`: Complete English mathematical manuscript.
- `verify.py`: Standalone zero-dependency Python 3 symbolic verification script (~2.1s).
- `lean_five_vortex/`: Pure Lean 4.36.0 formalization (`lake build`: 14/14 jobs, 0 errors, 0 warnings, 0 `sorry`):
  - `FiveVortex/OrderedField.lean` — Axiom-free ordered field typeclass and lemmas.
  - `FiveVortex/Certificates.lean` — Zero-calculus Möbius–Descartes and polynomial-shift soundness theorems.
  - `FiveVortex/HarmonicStability.lean` — Universal identity $L^2 = M^2 - 4I$ (`linearized_sq_eq`) and Morse-spectral equivalence (`morse_iff_spectral_unstable`).
  - `FiveVortex/ExactAlgebra.lean` — Pure-kernel (`rfl`) exact equilibrium & spectral cubic verification for all five configurations, including the 16-dimensional algebraic tower over $\mathbb{Q}[H]/(Q_*(H))$.
  - `FiveVortex/SpectralCertificates.lean` — Complete root isolation of $Q_*(H)$, uniform Möbius–Descartes sign chains for $E_-$ and $E_+$, and algebraic cubic root-ordering theorem (`cubic_sign_chain`).
  - `FiveVortex.lean` — Master theorem `kim_2026_remark15_resolution`.

## Reproducing the Verification

```bash
# 1. Independent Python 3 verification (zero dependencies)
python3 verify.py

# 2. Pure Lean 4.36.0 build & axiom audit
cd lean_five_vortex
lake build
```
