Resolution of Conjectures 7(a) and 7(b) of Laurent-Polz, Montaldi & Roberts (2011)
Complete mathematical proof, pure Lean 4.36.0 end-to-end formalization (zero Mathlib), and independent zero-dependency Python 3 verification resolving both open conjectures in Section 7 of:
Frédéric Laurent-Polz, James Montaldi, & Mark Roberts, Point Vortices on the Sphere: Stability of Symmetric Relative Equilibria, Journal of Geometric Mechanics 3(4):439–486 (2011) (DOI: 10.3934/jgm.2011.3.439, arXiv:math/0402430v2).
Main Results
For aligned two-ring point-vortex relative equilibria $\mathbf{C}_{nv}(2R)$ on $\mathbb{S}^2$ with colatitudes $0 < \theta_1 < \theta_2 < \pi$ (stereographic radii $0 < r_1 < r_2$) and vorticity ratio $\kappa = \Gamma_2 / \Gamma_1 \neq 0$:
Conjecture 7(a) (LMR2011.conjecture_7a_same_sign_unstable): For every $n \ge 2$ and every $\kappa > 0$, the axisymmetric mode $\ell = 0$ linearized block has a strictly positive real eigenvalue $\lambda_0 > 0$.
Theorem 2 (LMR2011.aligned_even_kneg_unstable): For every even $n = 2m \ge 8$ and every $\kappa = -k < 0$, the mode $\ell = m$ biquadratic characteristic polynomial $\mu^4 + c_2 \mu^2 + c_0$ satisfies $c_2 > 0$ or $c_0 < 0$.
Theorem 3 (LMR2011.aligned_odd_kneg_unstable): For every odd $n = 2m+1 \ge 7$ and every $\kappa = -k < 0$, the mode $\ell = m$ non-biquadratic characteristic polynomial $\mu^4 + c_2 \mu^2 + c_1 \mu + c_0$ cannot have four real roots ($c_2 > 0$ for all $S = (r_1/r_2)^{2m+1} \le 1/6$; quartic obstruction $c_2 > 0$ or $(c_0 < 0 \land 27 c_1^4 < 4096(-c_0)^3)$ for all $S \ge 1/6$).
Conjecture 7(b) (LMR2011.conjecture_7b_all_n_ge_7_unstable): Every aligned two-ring relative equilibrium $\mathbf{C}_{nv}(2R)$ on $\mathbb{S}^2$ with $n \ge 7$ and $\kappa \neq 0$ (including degenerate equilibria) is strictly linearly unstable.
Contents
lmr2011_aligned_two_rings.pdf / .tex: Complete English manuscript with proofs and formalization summary.
lean_lmr2011/: Pure Lean 4.36.0 project (zero Mathlib, 16 .lean files, 9,944 lines, 316 theorems, 0 sorry, 0 native_decide, 0 custom axioms).
verify.py: Standalone zero-dependency Python 3 verification script (3D spherical ODE, finite-difference $4n \times 4n$ Jacobian vs. charPolyMode4, exact fractions.Fraction partition checks, and dense sweeps).
Reproducing Verification
Lean 4.36.0
cd lean_lmr2011
lake build

All 34 build jobs succeed with 0 errors and 0 warnings. #print axioms on all main theorems reports exclusively [propext, Classical.choice, Quot.sound].
Python 3
python3 verify.py

Runs all 5 independent verification suites using only the Python 3 standard library.