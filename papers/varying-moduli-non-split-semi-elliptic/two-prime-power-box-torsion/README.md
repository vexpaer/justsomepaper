# Sharp Two-Prime Torsion in Prime-Power Tate Box Grids

**Ximing Wang**, South China University of Technology · 2026-12-25

[PDF](paper.pdf) · [TeX](paper.tex) · [exact verifier](verify.py) · [audit](audit.log) · [scope and priority](PRIORITY.md).

In the support-restricted unweighted model at level (n=p^a q^b), the full box matrix is totally unimodular exactly when one exponent is one. A single prime is always totally unimodular. Both exponents at least two permit a determinant-two staircase minor. At (n=36), 1,292 singleton columns and four boxes of slopes 4, 9, 6, 36 give rank 1,296 over characteristic zero and odd fields and 1,295 in characteristic two. The sole nonunit Smith factor is 2.

For any fixed pair of distinct primes, raising both exponents realizes arbitrary cyclic torsion by a staircase of boxes. Disjoint translated gadgets realize every finite abelian group as the full cokernel on the grid. This preserves the prior sharp squarefree and line-only thresholds. The common-multiplier lift also removes unit slope.

Reproduce with Python 3 and SymPy: `python verify.py`. Exact certificates cover 188 Smith computations, 35,768 actual CRT support comparisons, 1,392 lifted membership controls, and 255,406 signed sums on 1,250 laminar row restrictions.

No fixed-modulus transcendence, unrestricted-support classification, Lean verification, or general Schanuel repair.
