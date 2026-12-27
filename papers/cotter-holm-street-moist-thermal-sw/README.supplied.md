# Round 43: Energy Structure, Complementarity Closure, Hyperbolicity, and Rotating Dispersion of the Moist Thermal Rotating Shallow Water Model

**Target Problem**: Open structural, energy-conservation, complementarity-closure, hyperbolicity, Friedrichs-symmetrizability, and rotating-dispersion problems for the newly derived **moist thermal rotating shallow water (MSW)** model of Colin J. Cotter, Darryl D. Holm, and Oliver D. Street ([arXiv:2606.26353v1](https://arxiv.org/abs/2606.26353), 24 June 2026).

## Main Results

1. **Theorem 1 — Energy Correction, Exact Conservation, and Hessian Obstruction (`MoistThermalSW/Theorem1Energy.lean`)**
   - Proves that the Legendre transform of the MSW Lagrangian $\ell_{\mathrm{MSW}}$ produces the potential energy density $-\frac{1}{2}g b D(D - 2H)$, correcting the printed sign $+\frac{1}{2}g b D(D - 2H)$ in Eq. (40) of `arXiv:2606.26353v1` (exact discrepancy $g b D(D - 2H)$).
   - Establishes the exact local energy conservation law $\partial_t e_{\mathrm{true}} + \nabla \cdot (\mathbf{u} F_{\mathrm{coeff}}) = 0$ along smooth solutions, and proves that the printed Eq. (40) energy fails conservation at $j = 0, H = 0, b = -1$ with residual $g D^2 (\partial_x u + \partial_y v)$.
   - Computes the exact $(D,b)$-Hessian determinant $\det D^2_{D,b} V = -(gD + gB/A)^2 \le 0$ (non-convexity obstruction) and shows that switching to the entropy-like variable $s = \ln \Theta$ with $\Theta = A D + B$ yields a strictly positive definite potential Hessian $V_{ss} = 2(AD+2B)E/D$ and $\det D^2_{D,s} V = \frac{E}{D}\bigl(A(AD+4B)E + 2g(AD+2B)\bigr)$.

2. **Theorem 2 — Complementarity Closure and Thermodynamic Singularity (`MoistThermalSW/Theorem2Complementarity.lean`)**
   - Proves exact Lagrangian invariance of the total moisture ratio $q_t = (D_v + D_c)/D$ and dry-air ratio $q_d = D_d/D$.
   - Solves the saturated complementarity closure $(g\Theta - 2L q_{\mathrm{sat},b})\,j = -g D^2 \Theta q_{\mathrm{sat},D}\,(\nabla \cdot \mathbf{u})$ and identifies the exact moist buoyancy-production coupling $\Gamma_{\mathrm{moist}} = \frac{2L q_{\mathrm{sat},D}}{g\Theta - 2L q_{\mathrm{sat},b}}$.
   - Establishes a thermodynamic singularity: on the critical locus $g\Theta = 2L q_{\mathrm{sat},b}$ with $\Theta, q_{\mathrm{sat},D}, \nabla \cdot \mathbf{u} \neq 0$, no finite condensation rate $j$ satisfies the saturated closure equation.

3. **Theorem 3 — 2D Hyperbolicity and Friedrichs Symmetrizability (`MoistThermalSW/Theorem3Hyperbolicity.lean`)**
   - Computes the exact 2D characteristic polynomial $\det(\lambda I_4 - A(\xi)) = (\lambda - u_\xi)^2\bigl((\lambda - u_\xi)^2 - c_{\mathrm{eff}}^2(\xi_1^2 + \xi_2^2)\bigr)$ with effective wave speed squared $c_{\mathrm{eff}}^2 = -g b D - \frac{1}{2} g D^2 \Gamma$.
   - Constructs an explicit 4-vector eigenbasis and proves that a simultaneous 2D symmetric positive definite (SPD) Friedrichs symmetrizer $S(s_{44})$ exists **if and only if** $c_{\mathrm{eff}}^2 > 0$ (explicit sufficiency for $s_{44} > \frac{g^2 D^3}{4 c_{\mathrm{eff}}^2}$, and universal necessity for **any** SPD $4\times 4$ matrix symmetrizing $A_1$).
   - Proves a length-2 Jordan block at $c_{\mathrm{eff}}^2 = 0$, unique real root $\lambda = u_\xi$ (loss of hyperbolicity) when $c_{\mathrm{eff}}^2 < 0$, and moist latent-heat destabilization for $b < 0$ whenever $\Gamma \ge -2b/D$.

4. **Theorem 4 — Rotating Dispersion, Geostrophic Balance, and Short-Wave Instability (`MoistThermalSW/Theorem4Dispersion.lean`)**
   - Derives the exact 2D rotating dispersion relation $\det(\omega I_4 - M(\mathbf{k})) = \omega^2\bigl(\omega^2 - f^2 - c_{\mathrm{eff}}^2 |\mathbf{k}|^2\bigr) = 0$.
   - Constructs the exact 2D geostrophic-balance nullspace and inertio-gravity eigenvectors.
   - Proves neutral stability ($\operatorname{Im}\omega = 0$) whenever $f^2 + c_{\mathrm{eff}}^2 |\mathbf{k}|^2 \ge 0$, identifies the Coriolis stabilization band $|\mathbf{k}|^2 \le f^2 / (-c_{\mathrm{eff}}^2)$ for $c_{\mathrm{eff}}^2 < 0$, and proves unbounded short-wave Hadamard blow-up $\omega = \pm i\sigma$ ($\sigma^2 = -c_{\mathrm{eff}}^2|\mathbf{k}|^2 - f^2$) at high wavenumbers.

## Repository Contents

- `lean-toolchain`, `lakefile.lean`, `MoistThermalSW.lean`: Pure Lean 4.36.0 project configuration (zero Mathlib dependencies).
- `MoistThermalSW/OrdField.lean`: Ordered-field algebraic lemmas (68 theorems).
- `MoistThermalSW/System.lean`: Core definitions of the 2D MSW system, matrices, and dispersion symbols.
- `MoistThermalSW/Theorem1Energy.lean` (16 theorems), `Theorem2Complementarity.lean` (4 theorems), `Theorem3Hyperbolicity.lean` (11 theorems), `Theorem4Dispersion.lean` (6 theorems).
- `MoistThermalSW/MainTheorems.lean`: Top-level exports and `#print axioms` verification audit (22 audited main theorems, all strictly core axioms only).
- `verify_moist_thermal_sw.py`: Independent Python 3 symbolic & numerical verification script (4/4 test suites passing).
- `round43_moist_thermal_sw.tex`, `round43_moist_thermal_sw.pdf`: Complete 4-page mathematical manuscript.

## Verification

- **Lean 4.36.0**: `lake clean && lake build` passes 18/18 jobs with `-DwarningAsError=true`, **8 files**, **2,980 lines**, **105 theorems**, **0 `sorry`**, **0 `native_decide`**, and **0 custom axioms**.
- **Python 3**: `python3 verify_moist_thermal_sw.py` passes **4/4** verification suites.
- **LaTeX/PDF**: `pdflatex` compiles cleanly to 4 pages with 0 errors and 0 `Overfull \hbox`.
