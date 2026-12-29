# Fixed-rank odd-sector geometry and parity coherence

**Ximing Wang**, South China University of Technology · December 29, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [exact verifier](verify.py) · [output](verification.log) · [audit](AUDIT.md) · [priority](PRIORITY.md)

- All qubit counts n ≥ 3 and all projector ranks: exact one-body range at a prescribed spin-flip principal-angle sine list, given by a weighted antipodal-cube maximum. Both endpoints and every intermediate value are attained.
- Four qubits, ranks 1–5 (and complements): closed sharp piecewise odd-sector geometry. At rank five, A1−A3 ≤ 32; the four-copy equal Bell-endpoint target matches an actual rank-five projector in both odd sectors, so an odd-sector-only separator cannot work.
- Sharp odd-rank parity-pinching inequality: A_n(P) + 2δ_Q ≥ 1 for any full-weight product parity Q. The hypothetical equal rank-five endpoint ensemble must have >67.5708% of its weight outside the whole class commuting with any product parity; every component-dependent parity choice has mean squared coherence >0.337854.

14,262 exact rational assertions. Parent O/91 (provisional) unchanged; the unrestricted equal four-copy rank-five endpoint remains open. No new Lean verification, release or external submission.
