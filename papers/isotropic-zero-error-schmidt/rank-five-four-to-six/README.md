# Rank-five isotropic qubit bounds for four, five and six copies

Ximing Wang · 2026-12-28 · Research supplement on main (not a new release).

Exact rational mixtures give Schmidt number five for equal-product fidelities:

| Copies | Achievable lower bound | Bell upper bound | Certified gap below |
| --- | ---: | ---: | ---: |
| 4 | 0.7466605390 | 5^(1/4)/2 | 0.001013852 |
| 5 | 0.6896791071 | 5^(1/5)/2 | 0.000185724 |
| 6 | 0.6538152260 | 5^(1/6)/2 | 0.000015018 |

All three improve the prior diagonal factor-width-five cutoffs (approximately 0.746292858, 0.689285471, 0.653535396). Explicit unequal-fidelity boxes of radius 10^(-12), 10^(-13), and 10^(-14) respectively also have Schmidt number exactly five and factor width greater than five.

- [Proof](paper.pdf), [TeX](paper.tex), [exact seed data](certificates.json).
- Replay: `python3 verify.py` (SymPy, NumPy, SciPy). The equal-product certificates are exact rational solves; basis selection/approximate inverse for unequal products is independently certified via exact rational norm tests. [Replay log](verify.log).
- [Scope and priority](PRIORITY.md).

No exact unrestricted cutoff, new regularized result, Lean verification, release, or Zenodo record is asserted. Parent project remains provisionally O/91.
