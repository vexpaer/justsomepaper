# Ramified order-three kernel exclusion and exact Weyl phase sums

[Paper](paper.pdf) · [LaTeX](paper.tex) · [audit](AUDIT.md) · [priority](PRIORITY.md).

Gemini1 R400, independently extended by dot. Every qualifying near-balanced mixed split with 3 dividing the active factor has no order-three passive kernel, without any dimension cutoff. The exact unramified phase sum is a divisor formula, yielding three additional certified cases beyond R400. The finite screen now gives 3,676/4,819 parity-only kernels, with 1,143 necessary candidates remaining. Parent E/89; no Lean verification or full SIC/cyclicity claim.

Reproduce with Python 3: `python -I -B round400_verify_round400.py`; `python rational_l1.py` (rational certificates); `python interval_l1.py` (mpmath directed interval census, importing signed.py). Original source included separately.
