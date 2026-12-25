# Three-prime Smith torsion in incomplete Tate box grids

Ximing Wang, South China University of Technology. [PDF](paper.pdf) · [TeX](paper.tex) · [exact verifier](verify.py) · [audit](audit.log) · [priority and scope](PRIORITY.md).

- Arbitrary point and line selections have an exact relative-cohomology cokernel description.
- In the squarefree support-restricted coordinate-box model, every selection on at most two prime factors is saturated, including the whole-box column.
- Three prime factors suffice for arbitrary finite abelian Smith torsion when point columns are allowed, improving the earlier four-factor line-only threshold (which remains valid in its original subclass).
- Explicit level 105 with slopes 1,3,5,7: 11,055 selected columns, rank 11,025 in characteristic zero/odd characteristic, rank 11,024 in characteristic two. Sole nonunit Smith factor 2.
- Common multiplier 3 gives the same Smith invariants with slopes 3,9,15,21, none equal to one and no extra prime.
- Exact independent replay: seven mapping-cone/wedge cases, 27,810 CRT and lifted-support checks, 912 two-factor arbitrary-box selections.

Run `python verify.py` (requires SymPy). No numerical Schanuel claim, no Lean, no exclusive priority.

**Prime-power extension:** [Two-prime prime-power box torsion](../two-prime-power-box-torsion/README.md) proves the sharp threshold after allowing prime powers and realizes arbitrary torsion at a fixed pair of primes. The squarefree theorem above is unchanged.

