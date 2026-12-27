# Refined high-spectrum eighth-order qutrit sampling

**Author:** Ximing Wang (South China University of Technology)

For complex unit-norm tight frames in dimension three, let h be the largest centered projector covariance eigenvalue. The strict squared-Frobenius eighth-order comparison holds at lengths 10, 11, 12 when n/3-h is at most 19/80, 533/2000, 189/1000, respectively. This extends the previous n12 threshold h≥3.8341 to h≥3.811, and proves separate conditional high-spectrum bounds at n10 and n11. The eleven-vector regime is nonempty (explicit tight frame with Rayleigh quotient 2299/675). No attainment claim is made for n10's high band. Every qutrit frame with n not divisible by 3 satisfies h≤n/3-(2n+1)/(9n).

- [PDF](paper.pdf), [TeX](paper.tex)
- Exact rational interval certificate: `python verify.py` ([output](certificate.txt))
- Independent exact path DP: `python audit.py` ([output](audit.log)): 29 matrices, 1,051,688 weighted transitions.
- [Priority](PRIORITY.md)

Remaining intermediate spectra, unrestricted higher-order PSD and unsquared inequalities remain open. No Lean, release or external acceptance claim.
