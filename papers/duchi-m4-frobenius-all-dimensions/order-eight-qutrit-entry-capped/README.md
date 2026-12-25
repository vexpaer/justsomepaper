# Eighth-order qutrit sampling: entry-capped regimes
Strict squared-Frobenius comparison for complex unit-norm tight frames, in each of the following independent ranges. S is the covariance of the centered rank-one projectors on traceless Hermitian matrices, V=tr(S−(n/12)I)^2, and h=lambda_max(S).
| n | V ≤ | h ≤ |
|---:|---:|---:|
| 10 | 5/54 | 23/25 |
| 11 | 1369/6750 | 53/50 |
| 12 | 289/750 | 131/100 |

The complementary PSD Gram bound is C_ij≤min(1,H(1−2/n)−1/3) for H≥h. Apply entry-scaled signed Bernstein grouping to the exact colored quotient expansion. Six rational certificates pass, with 937,365 independent mapped assignments and 11,362 matrix identities.

- [Paper PDF](paper.pdf) · [TeX](paper.tex)
- Run `python verify.py` for the exact certificates and `python audit.py` for independent DP; corresponding outputs are [certificate.txt](certificate.txt) and [audit.log](audit.log).
- [Priority note](PRIORITY.md).

The remaining spectra of all three lengths are not claimed; no arbitrary PSD higher-order or unsquared result and no new Lean formalization. Ximing Wang, South China University of Technology. Provisional E/87 retained.
