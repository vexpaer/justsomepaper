# Sharp minimum phase energy (v1.17.0)
Exact minimum imaginary Gram energy near the upper fixed-angle transition for every fixed cluster size k≥5, attained precisely by the projected single-edge fan. Combined with the prior k=3/4 results, the local minimum is now determined at every cluster size. The k=5 localization is a rigorous finite rational interval computation, independently replayed.

[PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

Run `python verify.py`, `python five_cert.py`, and `python five_independent.py` (Python/SymPy; latter only standard library). Supplementary `OPENBLAS_NUM_THREADS=1 python numerical.py` uses SciPy/NumPy. 24,464 exact algebraic assertions, 16,950 exact interval nodes over 32 signed incidence types, and 216,360 exact nodes over all 288 ordered signed cases in the independent replay. 400 numerical optimizations and 108 nonlinear Gram replays. No new Lean or external peer review. Same parent provisional O/90, no separate O admission or unrestricted cardinality result.
