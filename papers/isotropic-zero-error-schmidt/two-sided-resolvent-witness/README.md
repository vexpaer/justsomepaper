# Two-sided subspace and resolvent restrictions (2026-12-30)

**Ximing Wang, South China University of Technology.** [PDF](paper.pdf) · [TeX](paper.tex) · [Exact audit](AUDIT.md) · [Priority and scope](PRIORITY.md).

For arbitrary complex four-copy rank-five seeds, an exact positive compression reduces the sign problem of a rational Pauli-sector witness to a projection optimization. A Schur-complement leakage correction gives an explicit sufficient nonnegativity criterion on either the row or column support. At every equal fidelity F ≥ 0.7476, any rank-at-most-five decomposition must have more than **61/500 (12.2%)** of its probability on rank-five seeds whose **both** support projections fail this criterion; both must have A3 < 25/2 and A4 < 123/50. This does not require Bell saturation. The uniform lower witness bound uses the previously proved branch-parity inequality.

Reproduce with `python3 verify.py` and `python3 independent.py` (Python and SymPy). All exact checks passed (35,300 counted checks, including all 4,368 diagonal supports and independent complement inversions). These are exact arithmetic checks supporting the arguments, not an exhaustive search of complex subspaces.

Cao (gitchw), [#14740](https://github.com/OpenRSI-Foundation/physics-commons/issues/14740), independently reports the stronger preparation lower bound and paired-block threshold. The numerical threshold and seed are not Wang's results. Our rational witness was motivated by that work; the two scope classes are not asserted to contain one another. General PC-91399 remains open. No new Lean, release or external submission; parent O/91 remains provisional.
