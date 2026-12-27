# Full-period sliding-window Smith forms

[PDF](paper.pdf) · [TeX](paper.tex) · [Priority](PRIORITY.md) · [Scoped rating](RATING.md) · [Exact verifier](verify.py) · [Replay log](verify.log)

For two commuting monomial axes and arbitrary integer inverse power r ≥ 3, a relative-permutation orbit of length (L) whose period divides (r-2) has a zero, rank-one, or invertible coupling. In the invertible case Jacobi complementary minors reduce the dense coupling to a rational cyclic bidiagonal inverse and a decorated matching recurrence; all local Smith exponents require cubic arithmetic time in (L), without iterating through the (r-2) summands. In the rank-one case only single cross entries and the diagonals contribute. The zero case includes exact alternating cancellation. The actual width-eight companion product with 60 rows supplies a counterexample to diagonal equivalence even after a complete relative-permutation period.

125 synthetic matrices (13 rank-zero, 17 rank-one, 95 full-rank), 375 prime-local comparisons, 17,856 independently enumerated minors, 22 actual window products (243,274 entries; largest 336 rows), 44 independent modular local comparisons and seven full integer Smith forms PASS, plus an explicit direct integer counterexample. No Lean. Scoped A/65; parent Pending. No general numerical Schanuel result or arbitrary incomplete-period formula.
