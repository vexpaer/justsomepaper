# Cubic sliding-window Smith forms

**Status:** proved finite matrix theorem, independent exact replay; no Lean. [PDF](paper.pdf) · [TeX](paper.tex) · [Priority](PRIORITY.md) · [Rating](RATING.md) · [Replay](verify.py) · [Log](verify.log).

The nonsingular integral monomial case of the cubic inverse power has an exact block decomposition even without scalar-power assumptions, including noncommuting bidiagonal monomial links in the common centralizer. After integral triangular operations, permutation gauges split the matrix into independent scalar weighted interval matrices. All local determinantal divisors are obtained by disjoint-interval minimization in O(m²) arithmetic per block. An exact necessary-and-sufficient interval test determines when diagonal Smith equivalence holds.

For independent companion axes of any degrees, the safe multiplier residues are α≡k−2 or k−1 modulo k (sufficient in arbitrary length). In particular the sliding-window multiplier is safe for every mixture of degrees 2 and 3. With two axes a closed primewise classification changes at most one pair; two degree-4 axes with scalar 2 give an 80×80 actual window with 49 units, 22 factors 2, and 9 factors 4, rather than the predicted 48/24/8.

Verification: 83 gauge cases, 102,209 entries, 2,049 scalar Smith comparisons and interval tests, 28,082 exact minors, 74 direct prime-local cube spectra (1,832 pivots), 146 ordinary integer cube spectra, 50 residue-theorem spectra, 18 actual windows (28 prime spectra), 5,120 two-axis corrections and 2,400 arbitrary-length residue tests. Run python verify.py with SymPy.

Scoped A/67; earlier local A/74 retained. The parent numerical Schanuel conjecture remains Pending. No general nonmonomial, higher-power, unrestricted signed-grid, numerical transcendence, or priority claim.
