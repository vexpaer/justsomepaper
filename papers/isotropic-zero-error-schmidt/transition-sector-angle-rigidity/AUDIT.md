# Exact scope and independent verification

* Analytic proof: simultaneous swap eigenspaces, odd spin-flip antiunitarity, Pauli Parseval, Hilbert–Schmidt orthogonality, Bessel and secular concavity yield the stated inequalities. All rank thresholds use rational endpoint tests and monotonicity, not a numerical search.
* `python verify.py`: pure standard-library rational complex pairs, exact transition sectors, cross-pair spin-flip coefficient identity, spectral variance, full algebraic two-angle bounds, and interval endpoint inequalities. 47,475 assertions.
* `python independent.py`: independent exact SymPy matrices with actual rank-five four-qubit projectors, all four independently rounded outcomes, signed Pauli witness, spin-flip pairing, and an equal-angle concrete example. 175 exact assertions; equal-angle witness -9110.
* PDF was compiled twice and all three pages visually checked. The author is Ximing Wang, SCUT.
* No claim of unrestricted endpoint, Lean formalization, exhaustive priority search or expert acceptance. Parent provisional O/91 remains unchanged (23/23/18/14/8/5); the original exact regularized results support its gate.
