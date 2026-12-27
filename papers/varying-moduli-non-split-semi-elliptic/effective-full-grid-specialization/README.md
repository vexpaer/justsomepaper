# Effective full-grid specialization

Ximing Wang, South China University of Technology, December 24, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [verifier](verify.py) · [replay log](verify.log) · [priority](PRIORITY.md)

Effective cutoff for all finite full Tate grids with |m|≤M at level n: compute pole-union P(n,M) by Jordan totients, bound the leading Taylor degree by 2P+1, and use weight-wise modular valence plus terminating exact cyclotomic low-degree rank checks. This gives a uniform sufficient Legendre exponent s0(n,M). A single computable Liouville parameter with computable Liouville j preserves the entire algebraic relation structure of the countably generated field of all enumerated grid functions and comparison factors; thus all individually certified ranks persist simultaneously. Exact ranks for n=3…8 and 24 direct torsion pole-union/cutoff checks pass. No prescribed modulus, general Schanuel resolution, global priority or Lean claim.

Run `python verify.py` with SymPy. The matrix ranks are computed over exact cyclotomic number fields. The prior functional rank theorem and classical modular valence are explicit inputs; the algorithm provides a sufficient, not necessarily minimal cutoff. The numerical theorem proves existence/computability and simultaneous exact specialization, not a decimal value of the parameter. Project rating Pending.
