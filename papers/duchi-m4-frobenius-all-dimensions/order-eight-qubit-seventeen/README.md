# Eighth-order qubit tight frames at length seventeen

Ximing Wang, South China University of Technology. December 25, 2026.

The squared-Frobenius sampling inequality at order eight holds for every 17-vector complex qubit unit-norm tight frame. Extends the previously proved range n≥18. An anisotropic weighted Bessel bound for the harmonic Bloch third tensor, higher quotient-graph intersections, and exact affine spectral arithmetic close the entire ordered covariance simplex.

- [Paper PDF](paper.pdf) and [LaTeX](paper.tex).
- Exact proof replay: from this directory run `python3 replay17.py` (Python with SymPy, no LP solver). The compressed certificate contains 164 dyadic leaves: 26 infeasible, 138 nonempty; 121,026 word inequalities and minimum gap > 50349/10^9.
- Independent audits: `python3 audit_aff17.py` (64,274 rational operations); `python3 audit17_frame.py` (requires NumPy; 52,052 exact quotient-graph comparisons on fourteen frames).
- The optional generator `genaffpart.py` (SciPy/NumPy) discovers integer rows; it is not needed for verification. It can run with a binary prefix for a dyadic subrectangle. `pending17.py` identifies uncovered prefixes from generator logs.

The complete order-eight unit-norm tight-frame range now includes d≥4; d=3, n=8,9 and n≥13; d=2, n≥17. Remaining cases are d=3, n=10–12 and d=2, n=8–16. This is not an arbitrary PSD higher-order or unsquared-norm solution. No Lean formalization or external acceptance claim. E/87 retained.
