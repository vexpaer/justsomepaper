# Sharp uniform Smith entropy via cycle-space projection

Fix distinct primes p<q and P=p², Q=q² in the same fixed-depth Tate grid incidence family as the preceding two-parameter entropy and square replay notes. The new upper bound is:

`M(P,Q) ≤ 2^(P²/2) sqrt(binomial((P+1)Q+P²−1, P²))`.

Combined with the earlier saturated upper and binary-packing lower, this proves `log M = (1/2) P² log min(P,Q/P) + O(P²)` with an absolute error constant, and sharp leading coefficient 1/2 along P→∞ and Q/P→∞. The bounded-ratio leading constant is not determined. The determinant proof uses the sign of transfer currents between edges incident to one vertex, the exact integral cycle-basis/spanning-tree Gram identity, and orthonormal projection of the box-endpoint labels. Rectangular maximum equals the square maximum at every level; all rectangular torsion subgroups stabilize at `Q ≥ P² + floor((P²/2) log₂(2P+2))` (no minimality claim, no preservation of free rank).

`python verify.py` (SymPy) reproduces `verify.log`. Exact rational and integer checks supplement the proofs. No Lean, global first-priority or numerical Schanuel claim.
