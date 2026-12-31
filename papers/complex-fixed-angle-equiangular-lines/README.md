# The Asymptotic Number of Complex Equiangular Lines at Every Fixed Hermitian Angle

**Ximing Wang · South China University of Technology · v1.15.0 · 2026-12-30**

For every fixed 0<α<1, let Nα^C(r) denote the largest set of complex lines with common Hermitian angle arccos(α). Put t=1/α−1. The manuscript proves
```
lim N_alpha^C(r)/r = 2                     (0<t<1)
                  = 3                     (1<=t<2)
                  = 2+2/ceil(t/2)         (t>=2).
```
The universal sharp maximum leading coefficient is four, attained only at α=1/3.

- Exact leading coefficient for **every** fixed angle, including all composite cluster orders. Sharp large-cosine power-saving upper error and asymptotic extremizer cluster theorem.
- Sharp bounded-length equioverlapping vector coefficients over real and complex fields: for squared norm bound K>1, real 1 or 2 (transition at K=3), complex 2, 3 or 4 (transitions at K=2 and K=3). No lower norm gap is required, and vectors of unit norm are excluded.
- This resolves the leading asymptotic part of Balla's [2025 fixed-angle question](https://arxiv.org/abs/2110.15842) and sharpens the bounded-length question in [Balla–Kučerák–Shu](https://igorballa.com/Talks/laplacians_equioverlapping.pdf). The original v1.0.0 manuscript does not determine the exact eventual finite-r cardinality. The new [v1.1.0 addendum](large-cosine-exact/) settles that exact question for every fixed 1/2<α<1: N=2r−1 for sufficiently large r, and gives the exact bounded-length complex maximum 2r for 1<K<2 (2r−1 if all squared norms exceed one). The [v1.2.0 boundary continuation](boundary-exact/) proves the unrestricted exact eventual cardinality N=3r−3 at α=1/2, using bounded defects and Dirichlet coercivity. Smaller-angle cardinalities remain open at integer precision, as does Zauner's SIC conjecture. The [v1.3.0 real bounded-length continuation](real-bounded-exact/) gives the exact eventual maximum r+1 for 1<K<3 or 2r−2 for K≥3, and classifies the extremizers, including unequal lengths. For all-long vectors the first number is r. The [v1.4.0 complex bounded-length transition](complex-bounded-two/) proves the exact eventual maximum 3r−3 at squared-norm cap K=2, allowing unequal nonunit lengths arbitrarily close to one, without an assumed lower norm gap.

[Paper PDF](paper.pdf) · [TeX source](paper.tex) · [Priority and scope](PRIORITY.md) · [Proof audit](AUDIT.md) · [O.W.L. assessment](RATING.md)

Run `python3 verify.py` for 143,863 exact rational/integer supporting checks in v1.0.0. For v1.1.0 see [addendum replay and audit](large-cosine-exact/AUDIT.md): 57,307 additional exact checks and 722 successful numerical constructions (78 failures retained). For v1.2.0 see [boundary audit](boundary-exact/AUDIT.md): 3,065,103 additional exact checks. For v1.3.0 see [real bounded-length audit](real-bounded-exact/AUDIT.md): 50,327 additional exact checks. For v1.4.0 see [complex bounded-length transition audit](complex-bounded-two/AUDIT.md): 1,289,282 additional exact checks. The proof is analytic, not a finite enumeration. **Lean: not formalized.** Mathematical priority is provisional; no external acceptance or peer review is claimed. AI-assisted research and drafting are disclosed in the manuscript. No additional license grant is asserted for the manuscript or Python artifact.

## v1.5.0: complex cap three
The [new manuscript](complex-bounded-three/) proves the eventual upper 4r−3, attained in all sufficiently large skew-conference-admitting dimensions (infinitely many Paley orders). Exact all-dimension cardinality remains open. At equal squared norm 3, eventual upper 4r−6. Every exact-cap upper-bound extremal sequence has one small-gap vector and approximate skew-conference rigidity; cap 3−(2+ε)/(r−1) cannot attain the bound eventually. 87,644 new exact supporting checks, 4,693,526 total across six manuscripts.

## v1.6.0: sharp moving cap and fixed cosine 1/3
The [continuation](near-cap-transition/) proves divergence of the additive cardinality gap to 4(r−1) at every cap 3−(2+ε)/(r−1), ε>0, while cap 3−2/(r−1) attains 4r−3 in sufficiently large conference dimensions. The fixed-cosine lower bound improves to 4r−7 on Hadamard dimensions; this leaves a one-line gap to 4r−6 there. No all-dimension exact maximum or quantitative divergence rate is claimed. 227,422 new supporting checks, 4,920,948 total across seven manuscripts.

## v1.7.0: logarithmic moving-cap loss
The [quantitative continuation](logarithmic-moving-cap/) proves loss at least c_epsilon log(r−1) at cap 3−(2+epsilon)/(r−1), for every fixed epsilon > 0 and sufficiently large r. No matching rate or explicit optimal constant. 27,360 exact checks, 4,948,308 total across eight manuscripts.

## v1.8.0: square-root moving-cap loss
The [new continuation](square-root-moving-cap/) strengthens the gap to Ωε(√(r−1)) via real-frame leverage truncation and one-sided centroid absorption. 5,508 new exact supporting checks; 4,953,816 total across nine manuscripts. No matching rate or optimal constant is asserted.

## v1.9.0: sharp extension of arbitrary nonempty partial second stars
The [new continuation](two-centre-partial-star/) proves exact extension maximum 4r−7 on sufficiently large Hadamard dimensions if the family contains the complete first star and even one prescribed compatible second-star pair. The rest of the second star may be deleted and replaced arbitrarily. The product-small cross defect and summed transverse variance remove any restriction on the number of deletions. This is not a solution of the unrestricted one-line gap. 61,482 new supporting checks; 5,015,298 total across ten manuscripts.

## v1.10.0: spherical centroid rigidity and full-star obstruction
The [new continuation](centroid-rigidity/) proves spherical concentration of all near-bound fixed-cosine 1/3 families with bounded cardinality defect. At hypothetical size 4r−6 it forces all pairs into two asymptotically balanced midpoint clusters and a squared bipartite imaginary Gram kernel, without an exact-star assumption. Separately a complete (r−1)-pair unit-centre star forces at most 4r−8, sharp on dimensions admitting a Hadamard matrix of order r−3. The unrestricted one-line gap remains open. 758,194 new supporting checks; 5,773,492 total across eleven manuscripts.

## v1.11.0: exact cluster geometry and circulation spheres
The [new continuation](cluster-geometry/) classifies every admissible three-point limiting Gram, with a distinct isosceles branch only for 2<t≤2√2 except its coincidence at t=5/2. For every cluster size k≥3 near the upper transition t=2(k−1), the entire labeled local-Gram space is an analytic sphere of skew circulations. Odd k has exact sharp imaginary-energy maximum 2kε−kε²/(k−1) via regular tournaments; even k has an explicit second-order parity gap. This is local geometry, not global realization or the remaining unrestricted integer cardinality. 64,060 exact supporting checks, 5,837,552 total across twelve manuscripts.

## v1.12.0: global realization of every three-point limiting cluster
The [new continuation](global-triple-realization/) gives a two-sided Hadamard realization criterion and proves global realizability of every individual admissible three-point shape in its asymptotically optimal range, including the full nonuniform isosceles branch. Exact overlap and rank at most 2q+4 for 6q lines along a Sylvester subsequence. 95,689 new exact supporting checks; 5,933,241 total across thirteen manuscripts. Arbitrary mixed-type families and exact unrestricted finite-dimensional cardinalities remain open.

## v1.13.0: weighted Walsh realization and sharp four-point energies
The [new continuation](weighted-four-point-realization/) handles nonuniform real kernels by exact weighted second-moment cancellation and fourth-moment Schur repair. Every real admissible four-point shape (paw, diamond, simplex) is globally realized. For all sufficiently small ε=6−t>0 the exact local phase-energy interval is [6(1−(a−1)²), 8ε−2ε²], a=(t−12/t)/2, with triangle and four-cycle equality cases. 28,031 new exact checks; 5,961,272 cumulative across fourteen manuscripts. General complex four-point realizability, mixed-type and unrestricted integer cardinalities remain open.

## v1.14.0: paired Walsh flat-mode realization
The [new continuation](paired-walsh-flat-mode-realization/) globally realizes all admissible finite abelian translation-invariant complex clusters, including every circulant cluster and the exact four-cycle phase endpoint. It allows matched skew-mode pairs with different types and proves a single-core real-cross obstruction near the tetrahedron. 731,238 new exact checks, 6,692,510 cumulative across fifteen manuscripts. Arbitrary nonuniform complex clusters and unrestricted exact integer cardinalities remain open.

## v1.15.0: arbitrary fixed regular deletions
The [new continuation](regular-deletion-cluster-realization/) proves global realizability at its own fixed angle of every real cluster obtained by deleting any fixed regular graph from a sufficiently large complete graph along explicit power-of-four clique orders. Kernel-weighted quotient degeneracy, a Hadamard column-sum fourth-moment selector, and zero-column swaps certify the entire infinite-order family, including every fixed deleted matching. 7,411 exact assertions, 780 explicit rational sufficient-order certificates, 6,699,921 cumulative across sixteen manuscripts. Unrestricted exact integer cardinality remains open.

## v1.16.0: arbitrary fixed defects, without regularity
The [new continuation](arbitrary-defect-cluster-realization/) proves global realization at each fixed angle for every simple fixed defect graph deleted from a sufficiently large complete graph. A weighted Schur factorization preserves exact quotient degeneracy with nonuniform Perron weights, and the rational threshold works uniformly over all graphs of a given defect size. 42,760 new exact checks, 39 uniform finite-order certificates, 6,742,681 cumulative across seventeen manuscripts. No unrestricted exact integer cardinality claim.

## v1.17.0: sharp minimum phase energy at every cluster size
The [new continuation](minimum-phase-energy/) determines the exact minimum imaginary Gram energy and all equality cases for k≥5 near the upper transition: the projected single-edge fan. Combined with prior k=3/4 results, this completes the local minimum-energy classification. The k=5 localization uses an exact rational interval certificate (16,950 and 216,360 nodes in two independent replays); k≥6 is analytic. 24,464 new exact arithmetic checks, 6,767,145 cumulative across eighteen manuscripts, interval nodes counted separately. General even-size maximum and global realization of every complex shape remain open.

## v1.18.0: sharp large-even-size maximum-phase deficit
The [new continuation](even-phase-gap/) proves n³Δ_n=4 tanh(1)+O(n⁻¹/²) and stronger explicit finite parity lower bound for the second-order local phase-maximum coefficient. Exact weighted divergence cost is linked to the Perron-root deficit, using prior Drury Brualdi–Li theorem, Kirkland asymptotic and characteristic polynomial, with a feasible cyclic correction and independent Fourier computation. 31,311 exact checks, 6,798,456 cumulative across nineteen manuscripts. Exact even-size finite maxima and general complex global realization remain open.

## Unreleased continuation after v1.18.0: uniform rigidity of even-phase minimizers
The [new manuscript](uniform-phase-minimizers/) improves the asymptotic to n³Δₙ=4 tanh(1)+O(n⁻¹), proving every minimizing circulation has entrywise relative magnitude error O(n⁻¹), bounded sign-tournament score imbalance and directed diameter at most three. An exact feasible edge reflection propagates multiplier bounds. 137,926 new exact checks, 6,936,382 cumulative across twenty manuscripts. Exact finite even maxima and unrestricted integer cardinalities remain open.

## Unreleased continuation: almost-regular signs and cubic phase optimization (2026-12-31)
The [new manuscript](almost-regular-phase-minimizers/) proves exact sign imbalance ±1 at every vertex for all global minimizing circulations of sufficiently large even order, and uniform entrywise O(n⁻²) agreement with the explicit quadratic divergence correction. A joint feasible directed-path reflection yields the integer balance theorem. The cubic-corrected discrete minimum over almost-regular sign tournaments approximates the nonlinear minimum to O(n⁻²). 48,923 new exact checks, 6,985,305 cumulative across twenty-one manuscripts. Exact finite optimizing sign class and unrestricted cardinalities remain open.

## Unreleased continuation: fourth-order phase cost and directed-cycle geometry (2026-12-31)
The [new manuscript](fourth-order-phase-cycle-geometry/) gives an explicit second-order metric correction and uniform O(n⁻⁴) discrete surrogate, quartic objective expansion with O(n⁻³) error, and uniqueness within each sign class of global minimizers at sufficiently large even orders. Every bounded directed cycle has multiplier-plane oriented area ≥−O(n⁻¹); uniformly bounded approximate global vertex potentials characterize the separated margins. 182,360 new exact supporting checks, 7,167,665 cumulative across twenty-two manuscripts. Exact finite minimizing sign class and unrestricted cardinalities remain open.

## Unreleased continuation: linear edit stability and sharp next coefficient (2026-12-31)
The [new manuscript](linear-edit-phase-stability/) proves every sufficiently large even global optimum has sign tournament at O(n) edit distance from a permuted classical Brualdi–Li tournament, via a new weighted positive-resolvent majorization, imbalance switching and an entry-sum self-consistency comparison. The precise expansion n³Δₙ=4 tanh(1)+(12 tanh(1)−4 sech²(1))/n+O(n⁻²) follows. 11,774 new exact arithmetic checks, 7,179,439 cumulative across twenty-three manuscripts; reference numerical trial corroborates coefficient only. Exact finite signs and unrestricted cardinality remain open.

## Unreleased continuation: exact weighted resolvent and second Brualdi–Li gap (2026-12-31)
[New manuscript](weighted-resolvent-second-gap/). Exact weighted skew-box resolvent minimum, exact nontransitive second minimum, and exact eventual next Brualdi–Li surrogate value (single five-vertex defect block, gap 32 sech²(1)/n³+O(n⁻⁵)). Finite nonlinear optimizer still open. 44,726 new exact checks; 7,224,165 cumulative across twenty-four manuscripts. O/90 retained, no Lean or release.

## Unreleased continuation: eventual exact nonlinear Brualdi–Li classification (2026-12-31)
[New manuscript](exact-nonlinear-brualdi-li-classification/). Actual nonlinear global minimizers have exactly Brualdi–Li signs for every sufficiently large even n, and exactly n! labeled minimizing circulations; closed-form edge magnitudes and minimum values remain open. Weighted-edit and alternating-resolvent comparison Ψ(S)−Ψ(S*)=8(q−q*)+O(B/n⁴). 74,480 new exact checks; 7,298,645 cumulative across twenty-five manuscripts. Provisional O/91 (reach +1); no new O project or Lean/release.

## Unreleased continuation: third exact even-phase coefficient (2026-12-31)
[New manuscript](third-even-phase-gap-coefficient/). Third exact even phase-gap coefficient τ⁴/2+259τ³/6+272τ²/3−107τ/2−121/6 (τ=tanh 1), about 10.9138764486, with O(n⁻³) error for n³Δₙ. Full nonlinear optimizer via actual sign theorem, all quartic/normalization/metric projection terms retained. Eight exact symbolic integral checks; 7,298,653 cumulative across twenty-six manuscripts. O/91 unchanged, no Lean/release.

## Unreleased continuation: regular weighted Walsh realization of nonuniform complex clusters (2026-12-31)
[New manuscript](regular-weighted-complex-realization/). New weighted complex moment criterion, improved regular convolution bound L⁻¹/², exact global realization of nonuniform complex triangle–apex clusters throughout 4<t≤t₀≈4.489308251, including the marginal endpoint via positive Schur correction. Sharp obstruction only for the specified two-sided real-isometry construction beyond t₀. 9,577 exact checks, 7,308,230 cumulative across twenty-seven manuscripts. General complex clusters and unrestricted cardinalities remain open. O/91 retained; no Lean/release.

## Unreleased continuation: entire alternating complex diamond branch (2026-12-31)
[New manuscript](alternating-complex-diamond-realization/). Single rotational Walsh channels replace scalar weighted planar moments by block orthogonality, giving every nonuniform complex alternating diamond with 4<t<1+√17 and recovering the old real endpoint. Exact global asymptotically optimal realization, 1,538 new exact checks; 7,309,768 cumulative across twenty-eight manuscripts. O/91 retained; no Lean/release. General complex clusters remain open.

## Unreleased continuation: single-transposition nonuniform complex branch (2026-12-31)
[New manuscript](single-transposition-complex-realization/). Third nonuniform complex four-point branch: single transposition, five nonreal edges, exact rational rotational criterion for 4<t<t*=4.409985574..., endpoint not claimed. 29,000 new exact independent checks; 7,338,768 cumulative across twenty-nine manuscripts. O/91 retained, no Lean/release.

## Unreleased continuation: sharp single-transposition rotation and local rigidity (2026-12-31)
[New manuscript](sharp-single-transposition-rotation/). Complete positive-kernel local classification for zero-edge transposition symmetry at t>4: the two non-twin weights must be equal. The two determinant factors of the entire single-plane rotation certificate give strict feasibility exactly for 4<t<t_rot≈4.434109479, improving the previous fixed rotation 4.409985574. This is sharp for the stated strict certificate, not general nonrealizability. 59,708 new exact independent checks; 7,398,476 cumulative across thirty manuscripts. O/91 retained, no Lean/release.

## Unreleased continuation: negative-edge mixed realization (2026-12-31)
[New manuscript](negative-edge-mixed-realization/). Complete negative-edge transposition local classification: symmetric branch 1+√17≤t≤6 and asymmetric branch 4<t≤4.340172973. Exactly two skew-matched mixed negative-/zero-edge complex pairs globally realized at t≈4.059395513 and 4.154466544, with rigorous strict self-pair single-rotation obstruction at both. Exact resultant and Sturm root counts, 28 rational interval LDL pivots and 66 self-obstruction interval nodes. Parent O/91 (23/24/18/15/6/5) provisional retained; no Lean/release or separate O admission.

## Unreleased continuation: macro-constant skew cancellation (2026-12-31)
[New manuscript](macro-constant-skew-cancellation/). Real leading-core criterion for k≥4 via independent macro-constant skew cancellation and balanced local-kernel repair; zero-edge transposition strict realization extends 4<t<4.485519801 (prior 4.434109479), sharp only for specified real-core rotational certificate. 59,756 exact matrix assertions and 5,460 balanced convolution entries; 7,463,692 cumulative exact arithmetic checks, 233,376 interval nodes across thirty-two manuscripts. Parent provisional O/91 (23/24/18/15/6/5) retained, no new O admission, Lean or release.

## Unreleased continuation: common-channel fully asymmetric realization (2026-12-31)
[New manuscript](common-channel-asymmetric-realization/). Common-channel real-leading criterion without weighted block-moment compatibility; an open two-dimensional family of fully asymmetric complex four-point Grams at every 4<t<t₀≈4.489308251, with four unequal kernel coordinates and six nonreal edges. Explicit angle 4/21 root certificate; 480, 992, 2016, 4064 lines in ranks ≤200,392,776,1544 certified. 73,816 exact supporting checks and 192 finite-block interval pivots; cumulative 7,537,508 arithmetic checks and 233,376 prior interval nodes across thirty-three manuscripts. Parent provisional O/91 (23/24/18/15/6/5) retained; no full complex realization or exact integer extremum, Lean or release.

## Unreleased continuation: continuously mixed fully asymmetric clusters (2026-12-31)
[New manuscript](continuously-mixed-asymmetric-clusters/). At every 4<t<t₀≈4.489308251, infinitely many inequivalent fully asymmetric matched pairs occur jointly in exact asymptotically optimal equiangular families. At t=17/4, exact 15-dimensional contraction and nonsingular Jacobian yield a regular three-parameter mixed-pair family, with both four distinct kernel weights and all six nonreal edges; four finite systems (480, 992, 2016, 4064 lines) certified in ranks ≤200,392,776,1544. 28,500 new exact rational rotation equalities, plus 15×15 interval derivative and 199 real-core/finite-block pivots; 7,566,008 cumulative arithmetic checks across thirty-four manuscripts, 233,376 prior interval nodes. Parent provisional O/91 (23/24/18/15/6/5) retained; arbitrary mixtures and integer extremum remain open, no Lean/release.

## Unreleased continuation: local skew landscape and unequal-skew rank cost (2026-12-31)
[New manuscript](local-skew-landscape/). At every 4<t<t₀≈4.489308251 the apex normalized skew² is a nondegenerate strict local maximum, with regular lower-level circles and smooth three-parameter matched pairs at coefficient 8/3. Unequal skews have minimum real common-channel core rank four, giving open four-parameter joint families at coefficient 2 in this construction, and exact 480/992/2016/4064 lines at ranks ≤256/512/1024/2048. Symbolic Hessian and eight Bernstein signs, 4,805 exact rank checks, 14×14 interval derivative and 199 positive pivots; 7,570,813 cumulative exact arithmetic checks across 35 manuscripts, 233,376 prior interval nodes. Parent provisional O/91 (23/24/18/15/6/5) retained; no global unequal-skew optimality, unrestricted integer extremum, Lean or release.


## Unreleased continuation: spectral real-channel rank (2026-12-31)
[New manuscript](spectral-real-channel-rank/). Exact minimum real-cross PSD core rank for arbitrary Hermitian diagonals, including singular real supports and saturated skews: max(m+max(l−k), n+max(k−l)); equal r gives r+max|k−l|. Near matched simple spectra a minimizing cross approaches the matched cross; exact rational six-support example has rank seven with all three skew modes changed. 173,782 exact supporting assertions; cumulative 7,744,595 across 36 manuscripts, plus 233,376 prior interval nodes. Parent provisional O/91 (23/24/18/15/6/5) retained; no unrestricted mixed realization, integer extremum, Lean or release.


## Unreleased continuation: multichannel Gaussian rank (2026-12-31)
[New manuscript](multichannel-gaussian-rank/). Exact multichannel real-cross PSD rank for arbitrary many blocks with at most one normalized skew pair per block: M+L, plus one exactly when the unique strict deficit-polygon offender has maximal radical dimension L. Smaller-radical offenders absorb the deficit along a spare shared real axis. 3,025 exact supporting assertions; cumulative 7,747,620 across 37 manuscripts, plus 233,376 prior interval nodes. Parent provisional O/91 (23/24/18/15/6/5) retained; no unrestricted mixed equiangular realization, integer extremum, Lean or release.


## Unreleased continuation: multimode Gaussian completion (2026-12-31)
[New manuscript](multimode-gaussian-completion/). Exact real-cross PSD rank for one arbitrary multimode block plus arbitrarily many single-mode blocks and arbitrary radical dimensions, by rank-limited symplectic downdate interlacing and a polynomial-size linear feasibility test; closed auxiliary prefix criterion without radicals. Two-axis absorption example yields ranks 6/7/8. 1,163 exact supporting assertions; cumulative 7,748,783 across 38 manuscripts, plus 233,376 prior interval nodes. Parent provisional O/91 (23/24/18/15/6/5) retained; no full multimode marginal, unrestricted equiangular realization, integer extremum, Lean or release.
