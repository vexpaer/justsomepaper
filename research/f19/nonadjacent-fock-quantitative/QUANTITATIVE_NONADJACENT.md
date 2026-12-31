# Quantitative Wigner–Husimi inequality on nonadjacent Fock pairs

Ximing Wang (South China University of Technology), December 31, 2026. AI-assisted mathematical research and exact integer verification.

Let L=||W||₁ and A=(∫√Q dx dp)²/(8π), in the normalization of Gagatsos and PC-90038. **Theorem.** For every finite mixture of density operators each supported on any displaced two-level span |m>,|n> with 2≤m<n≤9, one has

    L − 1 < (3/4)(A − 1) − 1/400.

There are 28 distinct spans, consisting of the seven [quantitative adjacent-pair proof](../adjacent-fock-quantitative/QUANTITATIVE_ADJACENT.md) cases (which already give 1/250), and the 21 nonadjacent cases certified here. For a normalized pure vector in span{|m>,|n>}, n>m≥2, a phase rotation and global phase reduce it to √v|m>+√(1−v)|n>, 0≤v≤1. With k=n−m, t=2|α|², its Wigner polynomial after removing the factor 2e^(-t)/π is

    D(v,t)+C(v,t)cos(kθ),
    D(v,t)=v(-1)^m L_m(2t)+(1-v)(-1)^n L_n(2t),
    |C|=2√(v(1−v))√((2t)^k m!/n!) |L_m^k(2t)|.

The off-diagonal associated Laguerre factor follows by expanding the normal-ordered displacement operator e^(-|β|²/2)e^(βa†)e^(-β̄a); after factoring √(m!/n!) β^(n−m), the coefficient of |β|^(2j) is (-1)^j binom(n,m−j)/j!. This gives the asserted polynomial (the irrelevant phase/sign is absorbed into the angle). The angular distribution of cos(kθ), k a positive integer, is identical to that of cos θ. The Husimi amplitude similarly has coefficients √v(2u)^(m/2)/√m!, √(1−v)(2u)^(n/2)/√n!, u=|α|²/2, and relative winding k, so the same angular mean and positive squared-binomial lower bound from the adjacent proof apply.

The directed certificate uses 512 initial parameter boxes, 10,240 radial cells per box and 256 angular cells. For the three pairs (2,7),(2,8),(2,9), boxes with a lower margin at most 1/100 are bisected dyadically until every leaf exceeds 1/100; deepest denominator 4096. This addresses a failed coarse certificate, not a counterexample. The only mathematical changes are the two nonadjacent diagonals, associated Laguerre index k, and the cross prefactor sqrt((2t)^k m!/n!). For t≥40, the latter is at most (2t)^ceil(k/2); this gives a conservative rigorous exponential tail via the finite integer moment formula. The verifier checks exactly 3A−4L+1 using directed integer arithmetic with denominator 2^80. Independently, the normal-order coefficient identity, diagonal normalization and tail majorants are replayed in independent_identities.py.

For finite convex mixtures, L is convex and A concave (the norm triangle inequality for the vector of square-root Husimi densities); thus the same quantitative linear bound and a uniform positive gap survive arbitrary mixture weights and independent displacements. No claim is made for coherent superpositions of more than two levels, unrestricted squeezed two-level states, or general F19.

## Prior results

- Gagatsos, [arXiv:2611.30969](https://arxiv.org/abs/2611.30969), conjecture and pure-state reduction.
- [OQP F19](https://openquantumproblems.com/p/F19) records prior two-level claims (including Kim's vacuum-number family), Ma's three-quarter constant on the first three Fock levels, Yu's ordinary bound on the first four levels. The prior [TruReTuring ordinary two-level result](https://github.com/the-omega-institute/trureturing/blob/864003ba92ba434c283a3c39a28c531e7b9d238d/Library/ContinuousObservables/gagatsos2026wignerhusimi.md) is credited. We do not claim first proof of the basic coefficient-one bound on these pairs.
- [OpenRSI #2086](https://github.com/OpenRSI-Foundation/physics-commons/issues/2086) covers Gaussian images of individual number states, not these coherent pairs.
- [Ma #12493](https://github.com/OpenRSI-Foundation/physics-commons/issues/12493) is a strict bound on infinite widely-separated Fock subspaces (sqrt(n+1) separation ≥4), a different regime. The present adjacent/nonadjacent pairs satisfy much smaller level separation.
- [Kuang #16768](https://github.com/OpenRSI-Foundation/physics-commons/issues/16768) is an accepted universal coefficient bound below 1.13879, not the stronger localized deficit inequality here; the general sharp inequality and equality condition remain open.

## Replay

Run python3 verify.py with each nonadjacent pair m:n except 2:7, 2:8, 2:9; run python3 verify_adaptive.py 2:7 2:8 2:9 for those three. python3 independent_identities.py and python3 verify_margin_log.py verify the independent identities and log coverage/margin. Python standard library only. The smallest certified fourfold margin across the 21 nonadjacent pairs is 12632402538233249435257 / 1208925819614629174706176 (pair 2:8), strictly greater than 1/100. The adjacent certificate has a margin greater than 4/250. Thus the combined theorem has uniform gap >1/400. The finite checks are exhaustive directed bounds for the stated parameter ranges, not a Lean proof.
