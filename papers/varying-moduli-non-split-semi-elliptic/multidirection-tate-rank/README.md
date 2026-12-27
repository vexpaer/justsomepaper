# Independent directions in moving Tate grids

**Ximing Wang**, South China University of Technology. [PDF](paper.pdf) · [TeX](paper.tex) · [exact verifier](verify.py) · [scope and prior art](PRIORITY.md).

For any finite selection of integral slope vectors in several small Legendre logarithms, split the moving Serre columns by primitive direction modulo sign. The exact functional transcendence degree is the sum of the signed incidence ranks of those blocks, the stationary torsion rank and the raw quadratic/linear rank. A hierarchy of algebraic Legendre multisections realizes it on one varying curve, and an exact search certifies a common height. Already with two logarithms, arbitrarily large finite mixed-slope families are independent at suitably chosen heights. In the explicit level-three example with heights (4,2), exact cusp series through w^50 certify joint rank ten (six moving Serre, one stationary Serre, three raw sigma). A closed modular Wronskian bound also removes the mixed-weight rank search from the previous single-direction height criterion.

Run `python verify.py` (Python 3, SymPy). This replays 60 multidirection grids, 88,950 clean-grid residue entries, 78,779 exact lex-order comparisons, the actual cusp character ranks and symbolic E2 covariance. No Lean, prescribed-modulus result, global priority claim, or repair of the original numerical Schanuel inequality.
