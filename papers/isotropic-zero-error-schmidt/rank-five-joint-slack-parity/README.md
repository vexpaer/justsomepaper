# Joint slack and compressed parity obstruction

For nonscalar product-unitary-symmetric rank-five four-qubit projectors, the reweighted Pauli profile is at most 11149/400 = 27.8725. This strengthens the previously published cap 57839/2072 − 17/5000. The restricted four-copy fidelity gap is 3.44e-7 below 5^(1/4)/2, versus 1.98e-7 previously; the unrestricted endpoint remains open.

- [Paper](paper.pdf), [TeX](paper.tex).
- Exact shared-budget and Bell-transfer certificate: `python split.py`.
- Two independent three-site covers: `python cover.py`, `python independent.py`.

The new contribution is joint-slack angular cancellation, compressed parity/single-flip estimates, exact three-site refinement, and the propagated bound. The independent original symmetry obstruction and geometric estimates of Jiarong Ma are explicitly credited. No Lean or independent external review is claimed.
