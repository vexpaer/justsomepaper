# Signed colored-graph and bipolar eighth-order qubit bounds

**Scope:** complex unit-norm qubit tight frames, squared Frobenius, order eight only; strict comparison in independent ranges.

| n | F = tr(M²) ≤ | lambda_max(M) ≤ | lambda_max(M) ≥ |
|---:|---:|---:|---:|
| 12 | 2643/50 | — | — |
| 13 | 41369/600 | 27/4 | 2289/200 |
| 14 | 268/3 | 35/4 | 7628/625 |
| 15 | 225/2 | 52/5 | 332/25 |
| 16 | 418/3 | 239/20 | 70729/5000 |

The separate high-covariance twelve-vector result is unchanged. Intermediate spectra remain; this is not a full solution for these lengths, unrestricted PSD, or the unsquared Duchi conjecture.

- [Paper PDF](paper.pdf), [TeX](paper.tex).
- `python verify.py` reconstructs the 106 normal forms, 62 signed colored polynomial groups, exact interval certificates and independent high-spectrum sign-pattern bounds. It verifies the grouped coefficients by recombining them back into their original forms; `certificate.txt` records the exact results.
- `python audit_new.py` independently evaluates nine rational frames via direct subset DP and checks the quotient expansion (2,959,817 mapped assignments; 14,688 kernel multiplication identities). Four further rational high-spectrum frames are directly tested. `audit.log` is the replay.
- `adaptive_center.py`, `reduce_full.py`, `reduce.py` reproduce the previously established degree-two reduction; `spectral_bounds.py` and `grouped_bounds.py` contain the new grouped Bernstein and spectral/forest bounds.

Author: Ximing Wang, South China University of Technology. Lean not supplied. Provisional E/87 retained.
