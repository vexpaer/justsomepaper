# Internal proof audit (2026-12-29)

A separate proof pass reconstructed the argument from the original definitions and checked the following potential failure points. This is internal analytic review, not peer review, external validation, or a Lean proof.

1. **Projection:** the rank-one operator Gram equals diag(a_i²−1)+J. Its inverse and Hilbert–Schmidt projection yield the displayed λ inequality. Both traces are exact, bounding λ−W; the per-index inequality bounds negative deviations and the top-eigenvector identity bounds their total positive mass. In the unequal-length case the cutoff is on weighted deviations, so tiny positive norm gaps are not silently assumed uniformly separated.
2. **Exact rank perturbation:** diagonal D uses (1−w_i||z_i||⁴)/2; direct substitution yields w_i c_i²||z_i||². Off-diagonal decomposition follows from |c_i c_j+b_ij|²=1. F has at most one positive eigenvalue and rank at most two. Rank-nullity on the real Gram gives the exact multiplicity lower bound. The weighted row identity follows by expanding b_ij and using the top-eigenvector equation, supplying a norm bound even for dense matrices.
3. **Multiplicity limit:** threshold degrees are bounded by the squared norm bound; include discrete level-entry marks to avoid threshold endpoint discontinuity. Consistent rooted balls define a countable graph; finite compression and truncation estimates control the operator and empirical moments. The odd-moment argument uses nonnegative entries and finite positive outlier count. An infinite component at eigenvalue one has a one-dimensional strictly positive Perron eigenspace and its projection has trace one. Sending its diagonal mass to each target gives finite outgoing and infinite incoming mass; mass transport excludes it. Finite components must have at least k vertices; averaging their projector diagonal proves the atom estimate. Portmanteau works for the closed singleton and does not identify pointwise limits of eigenvectors.
4. **Large cosine:** rederived the Schur-square identity from the squared overlap equation. Its nonnegative matrix is bounded entrywise between (2−t²−o(1))C and 2C; two positive outliers at most. Since 2−t²>t precisely for t<1, the moment argument forces zero normalized multiplicity. The fixed-cutoff power estimate follows from an odd trace bounding the high negative eigenvalues and the positive spectral cutoff.
5. **Lower bound:** block row sums and modulus constraints checked for odd/even k including antipodal labels and k=3, t>1. The Fourier mode of B is ρ_j U_j, with conjugate symmetry and exact normalized unitary across A and its conjugate. The two/four-factor moment expansion distinguishes even-orbit parity and signed base-nine frequency cancellation; a constant product has zero label sum. The second moment mean is exactly constant, not approximately constant.
6. **PSD:** all four label/core sectors are invariant. Nonconstant/nonconstant is exactly a unitary off-diagonal normalization (half rank). The nonconstant label/core mean sector has fixed positive diagonal gap δ and perturbation O(√η)+O(η)+o_h(1). The constant label/core orthogonal sector is zero. In the constant/constant sector the fourth-power nonconstant error has norm O(η/(Lh²)), while the added diagonal ε is of that order and the β deficit is order 1/(Lh). Taking η small first and h large second makes both inequalities strict; this repairs an otherwise invalid constant-mode block. Rank bound and dense Paley order padding were checked independently. No generalized Hadamard existence hypothesis for composite orders is used.
7. **Stability:** equality of the spectral atom bound forces finite components of exactly k vertices. A fixed positive threshold preserves their connectivity because a smaller component has norm <1 by the entry bound. The limiting within-cluster positive kernel follows from Re Z=t(I−C), PSD, and Perron positivity. Endpoint cases t=1 and t=2d were checked separately.
8. **Variable lengths:** row norm remains bounded even as t_i→0 because relative norm deviation is controlled by w_i|c_i²−1|. Cubic trace and Jensen give multiplicity ≤n/2+O_K(1) with bounded outliers. For real T<2 negative overlaps are impossible after a fixed cutoff. All lower examples have nonunit squared lengths.
9. **Boundary and scope:** α fixed strictly between zero and one; t=1 and t=2 individually attained by explicit constructions, not extrapolated from nearby open intervals. Exact finite-r formula or uniformity in α is not claimed.

## Reproduction

`python3 verify.py` executes exact rational/integer checks, including identities, circulant norm bounds, fourth-moment support and explicit sufficient-size inequalities. The numerical experiments are not the proof: small choices of L may fail PSD, and the construction prescribes sufficiently large fixed M,N followed by sufficiently large Hadamard order h. The rigorous error hierarchy is established in the paper without extrapolating numerical samples. TeX compiled successfully; first-page signature verified as Ximing Wang, South China University of Technology.

## Optional numerical mode sanity check
The separate `numerical.py` uses the actual independently indexed Walsh construction at composite order k=6 and h=4096. It reports a failed small choice M=8,N=128,t=9 (minimum aggregate eigenvalue −0.05867), and two successful larger choices M=8,N=256 (minimum aggregate eigenvalue 1.593745 at t=9 and 1.462138 at t=10). These are floating-point checks of the reduced sectors, not exact finite certificates, and the theorem uses the analytic estimates rather than them.


## v1.1.0 separate internal proof audit
See [large-cosine exact continuation](large-cosine-exact/AUDIT.md). Exact supporting arithmetic count is 57,307 additional; numerical fixed-point results are explicitly separated from proof. The original v1.0.0 proof and checks are preserved above.

## v1.2.0 separate internal proof audit
See [boundary exactness audit](boundary-exact/AUDIT.md). The unrestricted eventual 3r−3 bound at cosine 1/2 is now proved, with 3,065,103 new supporting checks. The original and v1.1.0 manuscripts are preserved as historical versions.

## v1.3.0 separate internal proof audit
See [real bounded-length exactness](real-bounded-exact/AUDIT.md). The exact real bounded-length cardinality and equality classification are obtained for every fixed K>1; 50,327 additional support checks. No new Lean claim.


## v1.4.0 separate internal proof audit
See [complex bounded-length transition](complex-bounded-two/AUDIT.md). Exact 3r−3 at K=2 for arbitrary nonunit variable lengths, with 1,289,282 additional checks.

## v1.5.0 separate internal proof audit
See [sharp complex cap-three audit](complex-bounded-three/AUDIT.md). Eventual sharp upper and exact on infinitely many dimensions; no integer precision claim elsewhere. Complementary PSD identity, finite-exception trace budget, rank and tiny-gap arguments, exact Paley construction. 87,644 supporting checks.

## v1.6.0 independent extension
[Audit](near-cap-transition/AUDIT.md) isolates the paired-deficit identity and tiny weighted resultant. The limiting coefficient two is sharp against any bounded additive loss; exact fixed-angle cardinality remains open. 227,422 arithmetic checks and six symbolic identities. Test counts are supporting, not theorem proofs.

## v1.7.0 quantitative continuation
[Audit](logarithmic-moving-cap/AUDIT.md): weighted uniform frame estimate, quantitative spectral moments, logarithmic cutoff controls maximum centroid energy times codimension even with an unbounded number of omitted pairs, tiny-block trace and a one-sided deficit inequality. 27,360 exact checks and six symbolic identities; not Lean.

## v1.8.0 quantitative continuation
[Audit](square-root-moving-cap/AUDIT.md): new leverage truncation relative to the original real difference span, then one-sided deficit absorption. 5,508 new exact supporting checks, 4,953,816 total across nine manuscripts. Not formalized.

## v1.9.0 exact partial-star extension
[Audit](two-centre-partial-star/AUDIT.md): axis-vanishing product defect and bounded transverse energy give sharp 4r−7 under complete first star plus at least one compatible second pair. 61,482 exact checks.

## v1.10.0 unconditioned centroid rigidity
[Audit](centroid-rigidity/AUDIT.md): bounded-defect finite-exception pairing, real projection, weighted spherical-bin quadratic concentration (without assuming uniform scaled centroids), and two-centre imaginary Gram kernel. Sharp full (r−1)-star bound 4r−8. General exact 4r−6 case open. 758,194 new supporting checks; 5,773,492 cumulative. No new Lean.

## v1.11.0 cluster geometry audit
[Audit](cluster-geometry/AUDIT.md) derives all three-point residual types by the planar modulus equation, then parameterizes the complete local Gram manifold at every fixed cluster size using the positive eigenvector and analytic inverse. Exact fourth-order expansion, sharp odd energy and explicit even parity gap, sparse triangle instance. 64,060 exact supporting checks, 360 supplementary numerical reconstructions. Cumulative 5,837,552. Local admissibility only; no new Lean.

## v1.12.0 global triple realization
[Audit](global-triple-realization/AUDIT.md): exact half-rank nonconstant sector, constant-sector Schur criterion, 45-degree real cross rotation and strict scalar positivity in both isosceles ranges. 95,689 exact supporting checks, 191 reduced numerical reconstructions and four full finite Gram checks; 5,933,241 cumulative. Not Lean.

## v1.13.0 weighted Walsh and four-point phase audit
[Audit](weighted-four-point-realization/AUDIT.md): exact weighted kernel cancellation, fourth-moment Schur repair, diamond quotient and paw cubic-field reflection certificates; Hodge circulation quartic extrema and analytic stationarity. 28,031 new exact supporting checks; 25 Schur reconstructions and two full Gram rank/modulus checks. Cumulative 5,961,272. Not Lean.

## v1.14.0 paired Walsh flat modes
[Audit](paired-walsh-flat-mode-realization/AUDIT.md): paired shear involutions, flat plane squares, parity-product bound and kernel repair; tetrahedral orthogonal-compression no-go. 731,238 exact supporting checks, two finite full Gram rank/modulus checks and one k=5 constant sector. Cumulative 6,692,510. Not Lean.

## v1.15.0 near-complete regular-deletion audit
[Audit](regular-deletion-cluster-realization/AUDIT.md): exact weighted degeneracy, fourth-moment selector, swap cancellation and projected Schur positivity. 7,411 exact assertions, including 780 scalar rational sufficient-order certificates, and 26 distinct numerical checks (10 strict finite successes; some smaller orders failed). Cumulative 6,699,921. No Lean.

## v1.16.0 arbitrary-defect audit
[Audit](arbitrary-defect-cluster-realization/AUDIT.md): exact Schur complement for every defect, weighted quotient degeneracy, uniform strict positivity and rational size certificate. 42,760 exact assertions, 39 uniform finite-order certificates, 16 numerical checks (6 strict successes, all failures retained). 6,742,681 cumulative. No Lean.

## v1.17.0 sharp minimum phase energy
[Audit](minimum-phase-energy/AUDIT.md): projected-edge fan quartic inequality, analytic for k≥6 and exact rational interval localization for k=5; two independent interval traversals (233,310 nodes total). Equivariant exact scalar inverse gives the equality cases. 24,464 arithmetic assertions, 6,767,145 cumulative, no Lean.

## v1.18.0 sharp even-size phase gap
[Audit](even-phase-gap/AUDIT.md): incidence-metric divergence cost, nonlinear deviation control, exact Perron secular identity, prior BL extremality, and cyclic correction with sharp constant. 31,311 exact assertions; 6,798,456 cumulative, no Lean.
