# Scalar-normalized spin-cover signings of LPS graphs (G2-05 Round 6)

[PDF](spin-signing.pdf) · [TeX](spin-signing.tex) · [Exact verifier](verify_spin.py) · [Log](verify.log) · [Priority audit](PRIORITY.md)

For distinct odd primes p=1 mod 4, (p/q)=1, q>2 sqrt p, the non-bipartite LPS graph X^{p,q} has an explicit signing of norm at most 2 sqrt p. Its Cayley two-lift is a connected non-bipartite Ramanujan graph on actual SL2(F_q) (not the projective quotient). Choose quaternion generators with real part 1 mod 4 before determinant normalization; a sign-sensitive norm-count theta difference is cuspidal by finite discriminant automorphism, and Deligne plus a signed nonbacktracking trace yields the two-sided bound. For q>p² the base has no 4-cycle, hence is not a nontrivial Cartesian product. The general Ramanujan-base signing problem remains open.

54 exact norm/word tests, 5,070,672 directed transition-round checks and 13,600 cusp histogram checks. No Lean. Mathematical priority is provisionally scoped to the explicit central sign lift and corrected proof.

## Composite-modulus extension

See [R7](composite-moduli/README.md). The extension uses N>p/2 for simplicity; N>2√p is not sufficient for arbitrary composites.
