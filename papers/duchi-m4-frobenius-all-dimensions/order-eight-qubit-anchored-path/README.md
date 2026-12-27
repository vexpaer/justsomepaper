# Principal-axis row caps and anchored path bounds

A strict eighth-order squared-Frobenius sampling inequality for unit-norm tight qubit frames of lengths 13–16 in expanded high-covariance regimes. Here h is the largest eigenvalue of the unnormalized Bloch covariance.

| n | New lower h threshold | Previous threshold |
|---|---:|---:|
| 13 | 10.930248 | 11.445 |
| 14 | 12.05445 | 12.2048 |
| 15 | 12.72 | 13.28 |
| 16 | 14.017672 | 14.1458 |

The new regions are nonempty: explicit tight frames have h = 67/6, 145/12, 105/8, and 225/16, respectively. The proof combines principal-axis row caps with anchored injective-path bounds. The exact rational verifier and independent integer audit are included; the latter passes 16 matrices and 11,446,292 weighted path transitions.

- [Manuscript](paper.pdf) ([TeX](paper.tex))
- [Rational certificate](certificate.txt), [verifier](verify.py)
- [Independent audit](audit.py), [output](audit.log)

Author: Ximing Wang (South China University of Technology). No Lean verification is claimed for this supplement. Intermediate covariance regions and the unrestricted conjecture remain open.
