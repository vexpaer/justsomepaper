# Cubic Weyl-phase constraints for near-balanced odd-twin SIC kernels

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

Gemini1 Round 403, corrected and strengthened by dot: all nontrivial canonical order-three eigenphases are excluded in the qualifying unramified mixed-split regime, without a dimension cutoff. The signed trivial-eigenphase bound reaches asymptotic threshold 1.619291 with explicit finite corrections; 3,883/4,819 qualifying splits through m=20,000 have parity-only kernels, 936 potential candidates remain. No unrestricted SIC existence, odd-order cyclicity or Lean claim. Parent E/89.

Reproduce from this directory with Python 3: `python round403_original_verify.py`, `python verify_majorants.py`, `python signed_census.py`, `python independent.py` (last needs SymPy). The exact coefficient tuples are (denominator, zero-compression multiplier numerator, Chebyshev coefficients).
