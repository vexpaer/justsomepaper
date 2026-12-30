# Dicut coarea in finite voltage lifts and Kempe-rigid overlap-three cores

Ximing Wang · South China University of Technology · 2026-12-30

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact audit](AUDIT.md) · [Priority](PRIORITY.md)

Gemini2 joint G2-03 R15 and G2-05 R458, independently reviewed and extended. The earlier overbroad inverse and equality claims in R457 were retracted.

* Any nontrivial lifted directed cut has exact cardinality equal to the sum of macro directed cuts of its successive integer fiber-count threshold sets; hence the lifted minimum directed cut never decreases. A finite coset-subset feasibility criterion reconstructs the admissible profiles.
* A micro dijoin's fractional backward projection hits every macro cut with weight at least max(number of induced lifted components on either shore)/group order.
* For two consistently oriented complete (k+1)-by-(k+1) bipartite blocks joined by k parallel arcs, any weakly connected finite-group voltage lift has minimum dicut k if either internal monodromy subgroup is trivial, and k+1 otherwise. The coset-incidence no-bridge obstruction applies even to nonabelian groups.
* The matching-spliced regular bipartite core B_k has precisely its vertex stars plus one mixed minimum cut, overlap degree three, and explicit isolated colorings modulo global permutations for prime k. The two-color Latin-square ingredient is classical.

General Woodall remains open. 122,880 exact checks (23,617 small micro cuts, 9,968 coset-union pairs, 350 inverse profile tests, 27 exact two-block cases), plus two original verifier replays. E/89 unchanged, not Lean-formalized.
