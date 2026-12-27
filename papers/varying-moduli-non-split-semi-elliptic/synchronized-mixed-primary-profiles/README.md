# Synchronized exact mixed-primary Smith profiles on fixed-depth Tate grids

**Ximing Wang (South China University of Technology)** · 26 December 2026 · mathematical research with AI assistance.

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verifier](verify.py) · [Verification log](verify.log) · [Priority and scope](PRIORITY.md)

For distinct torsion primes with scales λᵢ>0, define D={z∈([0,1/2]∪{1})ᴱ: Σλᵢzᵢ≤1/2}. Every rank vector in conv(D) is realized by exactly homocyclic finite primary groups, with a common exponent per prime across all direct-sum types. Synchronizing exponents before packing is essential; separate independent rounding only yields concentration.

At equal scale λ, let 1/(2λ)=k+α, 0≤α<1. The toolkit polytope is given by all subset-sum bounds from the decreasing vector (1ᵏ,min(α,1/2),max(α−1/2,0),0,…), truncated to the number of primes. Hence the entire sharp entropy region is attained for α≤1/2, including all reciprocal scales λ=1/(2k). For α>1/2 the toolkit adds only the (k+1)-subset cap k+1/2. This is not a necessity theorem for all signed constructions. Examples: three primes each rank 2/3 at scale 1/4; four primes each rank 5/8 at scale 1/5. Both attain entropy and exceed the old sum-of-scales criterion.

Replay with ordinary Python, NumPy and SymPy: `python3 verify.py`. Exact Smith replays on four local and two tensor matrices, a synchronized 288-row mixed presentation (Z/2)^160 ⊕ (Z/3)^176, 10,368 CRT points, 10,344 literal pivots, 24 residual rows (including separate disjoint-leaf groups using shared right blocks), 57,288 equal-scale support comparisons, 240 unequal-scale independent vertex comparisons, and 5,969 integer synchronization checks all pass.

No Lean. No numerical Schanuel claim, no exact single-prime solution above scale 1/2 at rank above 1/2, no new release or DOI.
