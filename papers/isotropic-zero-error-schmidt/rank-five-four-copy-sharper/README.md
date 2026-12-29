# Sharper four-copy rank-five certificate

**Ximing Wang (South China University of Technology), December 29, 2026.**

The remaining unrestricted rank-five cutoff satisfies 0.747363 ≤ F₄,₅ ≤ 5^(1/4)/2, with width less than 0.000311391 (previously 0.000374391). Five integral rank-five Gram factors and an exact positive mixture certify the lower point; 108 permutation columns certify the entire unequal-fidelity box of radius 10^-11, with Schmidt number exactly five and binary-coherence factor width greater than five.

- [Paper](paper.pdf) · [TeX](paper.tex)
- `python3 verify.py` independently evaluates every moment via partial trace and Pauli enumeration, solves the rational mixture, verifies factor rank and computes an exact 16-column inverse.
- Optional independent SymPy replay: `python3 verify_corners.py` reconstructs every box corner via Pauli amplitudes alone.
- [Data](factors.json) · [Replay](replay.log)

This narrows the remaining four-copy gap, not an optimality result. Five and six copies have already been solved exactly. No new Lean verification, release, or external submission.
