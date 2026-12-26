# Prime-primary sharp Smith entropy

December 26, 2026. Let `R = min(P,Q/P)`. For every prime ℓ, including primes independent of the two grid primes, the largest finite ℓ-group order among nonsingular square fixed-depth Tate-grid incidence selections satisfies

`log M_ℓ(P,Q) = (1/2) P² log R + O(P² log ℓ)`

with an absolute error constant. The same uniform leading law holds for rectangular selections with ℓ-primary torsion. For fixed ℓ, or log ℓ = o(log R), the leading coefficient is 1/2 as R grows. These are **entirely prime-primary** groups, not just the primary part of a larger mixed-prime group. For fixed ℓ and R→∞, the construction simultaneously attains generator rank (1−o(1))P² and concentrates all but o(P²) nonunit invariant factors in [R^(1/2−ε), R^(1/2+ε)] for every ε>0. Earlier cyclic initial-interval entropy by itself does not give this high-rank profile.

Projective point–hyperplane incidence on F_ℓ^d, restricted to the integral augmentation lattice, gives a signed k×k matrix, k=ℓ+⋯+ℓ^(d−1), whose determinant has magnitude ℓ^((d−2)k/2). The classical Chandler–Sin–Xiang formula identifies its Smith multiplicities. Mixed-size grounded cycle packing realizes these groups at the same uniform leading entropy. At grid P=49, Q=2209, ℓ=3, the verified four-copy construction has order 3^156, including 76 factors 3 and 40 factors 9. At P=169, Q=22801, a verified construction realizes (Z/11Z)^66.

- [Paper](paper.pdf) / [TeX](paper.tex)
- `python verify.py` (Python 3, SymPy): 34,295 exact design Gram checks, 13 direct integer Smith matrices, 14 local Smith matrices, 20 large-dimension exact multiplicity/concentration controls, 13 actual CRT grid selections, 145,178 point/membership comparisons, 141,189 unit pivots, and 3,989 reduced rows PASS.
- [Scope and priority](PRIORITY.md)

Original numerical Schanuel statement remains false; this supplementary incidence result does not repair it. No Lean, global first-priority, or external submission claim.
