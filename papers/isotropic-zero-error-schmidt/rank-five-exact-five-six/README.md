# Exact rank-five Bell endpoints at five and six copies

Ximing Wang, South China University of Technology. December 29, 2026.

For equal isotropic qubit copies, the exact unrestricted Schmidt-number-five fidelity thresholds are **5^(1/5)/2** and **5^(1/6)/2** at n=5 and n=6. Together with the earlier n≥7 theorem, this establishes the Bell-saturating threshold for every n≥5. Within distance 10^-16 of either equal tuple, Schmidt number is exactly five iff the product of the doubled fidelities is at most five. The corresponding coherence product has factor width greater than five.

- [Proof (PDF)](paper.pdf) · [LaTeX source](paper.tex)
- [Integer projector frames](endpoint56.json)
- Exact verification: `OPENBLAS_NUM_THREADS=1 python verifyendpoint.py` (Python 3, SymPy and NumPy).
- [Replay output](replay.log), [SHA256 manifest](SHA256SUMS).

The frames define exact orthogonal projectors through the adjugate of the 5×5 Gram matrix; the weights are rational polynomials in 5^(1/n)−1 and verified by algebraic interval bounds. The full-mask inverse is verified in rational arithmetic. No new Lean verification, release or external peer review is claimed. Four copies remain open. AI-assisted exploration and drafting were used.
