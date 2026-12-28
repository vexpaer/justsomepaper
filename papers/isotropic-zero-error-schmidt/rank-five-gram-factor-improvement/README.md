# Improved four-to-six-copy rank-five bounds

Ximing Wang, South China University of Technology. December 29, 2026.

This supplement improves the previous exact finite lower bounds in [rank-five-four-to-six](../rank-five-four-to-six/README.md). For four, five and six equal isotropic qubit copies the achievable Schmidt-number-five fidelities are 0.7473, 0.6898 and 0.65382 respectively, with gaps less than 0.000374391, 0.000064832 and 0.0000102441 to the joint Bell upper bounds. Each has a certified full unequal-product neighborhood of radius 10^-16 and factor width greater than five for the corresponding diagonal coherence product.

- [Proof (PDF)](paper.pdf), [LaTeX](paper.tex)
- [Exact integer Gram factors](new456.json)
- `OPENBLAS_NUM_THREADS=1 python verify456.py` (Python 3, SymPy, NumPy). The floating-point inverse is only a proposal, and the residual certificate, positivity, rank and moment identities are all checked exactly.
- [Replay](replay.log)

These are rigorous finite lower bounds, not a claim of unrestricted cutoff optimality, Lean verification or a new external submission. Original twirl and Bell/factor-width results are credited in the parent paper. AI-assisted search and drafting were used.
