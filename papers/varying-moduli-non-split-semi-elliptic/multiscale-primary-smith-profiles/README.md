# Sharp multiscale primary Smith profiles and high-rank homocyclic groups

**Ximing Wang (South China University of Technology)** · December 26, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verifier](verify.py) · [Verification log](verify.log) · [Priority and rating](PRIORITY.md)

For the two-prime fixed-depth Tate-grid incidence model, prescribe finitely many positive half-integer logarithmic scales \(t/2\) and prime-primary multiplicities \(\beta_{\ell,t}P^2\). These profiles are asymptotically realizable if and only if \(\sum_{\ell,t}t\beta_{\ell,t}\le1\). Equality saturates the previously proved total-order entropy coefficient 1/2. The construction permits mixed primes and scales; even-length chains give exactly equal elementary divisors rather than merely asymptotic concentration. For even \(t=2m\), it realizes homocyclic groups of rank asymptotic to \(P^2/t\) and common log-factor asymptotic to \((t/2)\log R\), including growing \(t\) and changing torsion prime when \(\log(t\ell)=o(\log R)\).

The new device alternates the augmentation of the projective point–hyperplane incidence with the augmentation of its transpose, whose product is a scalar on the augmentation lattice, in a unit-linked block chain. Packed grounded-cycle replay is exact. Example P=121, Q=6889: \((\mathbb Z/9)^{78}\oplus(\mathbb Z/8)^{12}\) in one tested selection. The verifier passes 20 integer and 22 local Smith forms, 63,050 chain-matrix entries, seven actual CRT grids with 149,112 points and 147,558 unit pivots, 1,554 residual rows, and 34 exact allocation inequalities.

Scoped **A/68**, not a numerical Schanuel resolution or Lean result. The parent project remains Pending.
