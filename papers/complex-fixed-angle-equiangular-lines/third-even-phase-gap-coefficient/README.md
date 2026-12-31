# The third exact nonlinear even phase-gap coefficient

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

Let τ=tanh(1). For sufficiently large even n, prove

n³Δₙ = 4τ + (12τ−4(1−τ²))/n + (τ⁴/2+259τ³/6+272τ²/3−107τ/2−121/6)/n² + O(n⁻³).

The new exact coefficient is 10.9138764486… . Uses the exact nonlinear sign theorem and retains the cubic, quartic, sphere normalization and second metric projection terms. No closed-form finite minimum or effective order threshold. O/91 unchanged, no Lean/release.

Run symbolic_integrals.py (SymPy; eight exact rational-function coefficient identities), numerical.py and finite_probe.py (SciPy/NumPy, numerical corroboration only).
