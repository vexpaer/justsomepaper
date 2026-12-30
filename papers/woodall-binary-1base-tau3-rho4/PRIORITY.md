# Priority and scope

Mathematical priority is provisional for the **binary 1-base matroid case** at minimum dicut 3 and discrepancy 4, and the separate Fano-contraction exclusion in the stated format. No claim of an exhaustive global search. No Lean formalization is present.

* [Woodall, *Menger and König systems*](https://link.springer.com/book/10.1007/BFb0070359?page=3): original packing conjecture and its general scope.
* [Abdi–Cornuéjols–Zlatin, *On packing dijoins in digraphs and weighted digraphs*](https://ahmadabdi.com/papers/dijoins.pdf): reduction to 1-base matroids, box-TDI model, and Question 8.1. The present paper uses this framework rather than claiming it as new.
* [Eriksson, AIRR ARR-2026-2X9SNW6SCQ801TVZ](https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/): the binary potentials there are 0–1 functions for a fixed-base obstruction, not GF(2) representability of the entire 1-base matroid. Related balanced single-sink reductions also do not give this classification and exclusion.

This snapshot is the frozen Rev 3 binary/Fano package, not the subsequent nonbinary work. Its weakest exact negative dual values are −999981/1000000 (connected) and −443/300000 (disconnected). No general Woodall resolution or external review status is claimed.

## December 24 R350 audit

The near-regular excluded-minor theorem of [Hall–Mayhew–van Zwam](https://arxiv.org/abs/0902.2071) and GF(4) classification of [Geelen–Gerards–Kapoor](https://www.math.uwaterloo.ca/~jfgeelen/Publications/gf4.pdf) are established results, not claimed as new. The new local originality is the explicit forbidden-minor certificates for the lattice-modular class from R349, the resulting characterizations conditional on that class membership, and explicit internal sharpness witnesses. Searches for Woodall 1-base matroid near-regularity and lattice-modular quaternary characterizations found no directly matching result; this is not an exhaustive priority claim. Eriksson’s related fixed-base realization witnesses address a different question. R350 is not a general packing proof. [Revised manuscript](near-regularity/near-regularity.pdf) and [exact replay](near-regularity/independent.py). No Lean or external review claim.

## R351 follow-up
[ACZ 2023](https://arxiv.org/abs/2202.00392), Lemmas 6.6–6.7 and Theorem 6.8 cover rank ≤3; earlier repository rank-four classification and R349 regularity substantially overlap the positive rank-four sector. R351 adds a different graph/cographic proof with exact two-base remainder checks and demonstrates the general regular-matroid analogue's barrier. K4-minor-free density is classical. No independent full Woodall claim or additional rating credit.

## R354 priority

[ACZ published manuscript](https://www.andrew.cmu.edu/user/gc0v/webpub/dijoins-SIDMA.pdf), §7 shows failure for a particular basis partition; §8.1 asks existence of some good partition. The new family rules out every partition, all τ≥3. Theorem 6.8 concerns a two-base restriction at discrepancy three, sufficient for τ=3. [Eriksson Dec 6](https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/) and [follow-up](https://airr.science/papers/ARR-2026-6ZHQCDBY409NXRZ7/versions/v1/) address infeasibility of prescribed base colorings, not nonexistence of an SBO remainder after every deletion. Targeted searches found no earlier equivalent all-partition counterexample; priority provisional, not exhaustive. The revised manuscript also proves all family members have τ dijoins, distinguishing it from Woodall itself. No Lean or external acceptance.

## R356 priority
[ACZ 2023](https://arxiv.org/abs/2202.00392), §8.2 asks when disjoint rounded-factor witnesses exist. [Eriksson Dec 6](https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/) and [follow-up](https://airr.science/papers/ARR-2026-6ZHQCDBY409NXRZ7/versions/v1/) already show prescribed full color infeasibility in multiple regimes; no first-priority claim for that statement. The new result is a pairwise impossibility construction for every τ≥3 including M1 partitions, and its conditional and fractional extensions, while the same digraphs pack τ dijoins. Scoped search did not locate earlier equivalent all-τ every-pair witnesses. Revised proof avoids the full characterization claim; all-τ M0 single-cut threshold proven, M1 single-cut examples verified 4–30 only. Hakimi orientation criterion credited. No Lean or editorial validation.


## R368 follow-up
[Corrected non-twin boundary criteria](non-twin-boundary-deficits/PRIORITY.md) credit Frank's discrete separation and known weighted classes. Exact normalized deficit-envelope feasibility and two-vertex/common-terminal reductions, conditional recombination. No unsupported theta-spine closure or general weighted Woodall claim.


R378/R379: [recursive SP](recursive-sp-separators/PRIORITY.md) and [HP layer DAG](hamiltonian-layered-dag/PRIORITY.md) extend the specified hybrid network classes, not arbitrary Woodall packing.

R380: [corrected general two-terminal spined hybrid DAG packing](two-terminal-layered-dag/PRIORITY.md). The earlier R378/R379 incomplete Type M endpoint interval proof is superseded by the corrected all-pairs model and signed net port proof. Prior known weighted classes explicitly credited; general Woodall unresolved.


December 25–26: [Overlap-sensitive deletion packing below 7.5d](dense-overlap-deletion-packing/PRIORITY.md). R398 incoming 9d+2 cutoff held as weaker than merged 9d. Independent repair proves symmetric threshold p,q≥4d+ceil(2√[d(3d+1)])≈7.464d and asymmetric condition min≥E+2d,max≥d+E+ceil(d(d+E+1)/(E−2d)) for integer E>2d, by high-cut overlap accounting. Exact replay 111 cases, 382 dijoins/peels, 66,929 maximal-cut audits, 64,220 degree-budget checks and 12 actual high-rounding cuts passed. Scoped improvement retains E/89; general Woodall conjecture and Lean not solved.


December 26: [R400](mixed-orientation-matching-threshold/README.md), [R402](direct-linear-parity-obstructions/README.md), [R403](balanced-bisection-deletion-packing/README.md). R400, R402, and R403 audited: bidirectional matching threshold 2d−1 for source–sink connectivity (sharp at 2d−2); explicit mixed weighted obstructions; exact direct linear obstruction family p=floor((6d_T+6)/5), q=floor((6d_S+6)/5), τ=2, ν=1, binary weights for d_S,d_T≥12 and scaled parity formula; balanced bisection at q≥floor(10d/3)+1,p≥p2(q,d), with τ≥3 reduction to base τ=2 at p≥p3(d), even τ≥4 halved at p,q≥3d+1. 5,436 exhaustive orientations, 98 sharpness families, 4,094 core subsets, 10,000 degree profiles, 75,800 integer threshold checks and 294 original bisections passed. Corrected full core, sharpness matching, recursion leaf count, output complexity and full-cluster sublattice scope; LP barrier withheld. Known weighted counterexamples credited, general Woodall open, no Lean. Provisional E/89 retained. Source–sink connectivity packing theorem (Schrijver, Feofiloff–Younger) and Schrijver 1980 weighted counterexample are prior; Harvey–Király–Lau 2011 large-cut counterexamples and weighted chordal results (arXiv:2501.10918) credited. No global priority certification.


## December 26 — Constructive Kempe packing at small deletion degree

Gemini1 R406/R408 independently audited and repaired: direct nonempty source–sink cluster blowups of K_{p,q}−H with arbitrary nonnegative integer arc weights admit exact weighted dijoin packing ν=τ for unrestricted Δ(H)≤2, p,q≥7 (including C4), and separately arbitrary H with min(p,q)≤2. For C4-free H with Δ(H)≤d, all p,q≥2d+2 suffice. Exact Kempe repair with weighted multigraph expansion, corrected small-side no-new-red-bad argument and phase-count/output-sensitive complexity. Two incoming verifiers and independent 9,977 forced-bad multigraphs / 30,318 candidate flips pass. General Woodall open, threshold not globally optimal, no Lean. Provisional E/89 retained.

[Unrestricted degree two PDF](delta-two-kempe-packing/paper.pdf) · [C4-free cutoff PDF](c4free-kempe-packing/paper.pdf) · [Priority and verification](c4free-kempe-packing/)

## Residue-adaptive staircase rounding (R425–426) — December 27, 2026

See [scope and references](residue-adaptive-staircase-rounding/PRIORITY.md) and [manuscript](residue-adaptive-staircase-rounding/paper.pdf). Arbitrary deletion degree d in direct bipartite clusters: p,q≥floor(10d/3)+1, τ≥4 threshold 3d+1, τ=2 exact quadratic cutoff; 519,213 arithmetic checks, output-sensitive construction. E/89 retained. Priority remains provisional, scoped to the explicitly proved results.

## December 29 — Cube lift and H14 obstruction
Gemini2 G2-01 Round 9 with independent reconstruction. ACZ 1-base matroid framework is prior, and sparse paving abstract matroids are not claimed novel. Novel scope: the all-k explicit cube lift, packing, deletion minor and eight deletion isomorphisms; all-k obstruction to the fixed H14 lift family, not all realizations. No equivalent located in targeted search; priority provisional. [Audit](cube-lift-matroid-obstruction/AUDIT.md).

## December 30 — Semiregular H24 and zero-slack group lifts
[Scope / audit](semiregular-h24-and-voltage-lifts/) credits ACZ's actual degree-restricted framework, ordinary voltage connectivity and Kempe theory. Explicit three-clone repair converts the G2 R13 discrepancy witness into a genuine active-source minor; all proper source sets replayed. Complete zero-slack forward lifting and strict deficiency are scoped improvements; no global priority or Woodall solution.

## December 30 — Voltage-dicut coarea and Kempe-rigid overlap-three cores

[Scope and audit](voltage-dicut-coarea-kempe-cores/) credit ordinary voltage connectivity, coset path lifting, and classical cyclic Latin factorizations. The exact coarea, component inverse, bridge obstruction and two-block growth, and minimum-cut splice application are scoped extensions of G2-03 R15/G2-05 R458; targeted search did not locate these specific deductions. Provisional priority, not unrestricted Woodall.

## December 30 — Quotient packing and strengthened overlap filters

[Scope and references](quotient-packing-overlap-filters/PRIORITY.md): earlier coarea, quotient/voltage-cover tools, degree-divisibility and elementary matching bounds are credited. New exact quotient packing and normal-subgroup family (including coprime orders), and finer actual pair/subset capacity census. Scoped novelty only; no general Woodall resolution.

## December 30 — Label-balanced quotient packing and triple pinning

[Scope and references](label-balanced-quotient-packing/PRIORITY.md). Classical atom and Robbins arguments credited; new label-balance combination removes all normality/relative-order restrictions from the two-block family and generalizes to regular bipartite block systems. ACZ exact pinning and refined finite necessary conditions are scoped. Provisional priority, general Woodall open.

## December 30 — Proportional macro layers and nonempty-triple ACZ exclusion

[Scope](proportional-macro-layer-packing/PRIORITY.md). Earlier normal/abelian two-block and classical matching/Robbins results credited; new proportional macro layers and the nonempty-triple census scoped to the stated hypotheses.

## December 30 — Exact ACZ contraction budgets

[Scope](exact-acz-contraction-capacity/PRIORITY.md). Gemini2 R19/R19/R462 original scripts independently replayed. New m=6 Qempty elimination and stronger necessary templates with actual contraction budgets; frozen finite quotient evidence only. G2-03 reverse-only test sufficient, not generally equivalent, and heuristic search uses floating point; independent certificate verification exact. Prior ACZ and existing proportional layer results credited.

[Scope](permuted-missing-neighbor-bridge-packing/PRIORITY.md). Gemini2 R21/R464 cyclic and local-search results independently replayed; Dot extends to arbitrary macrographs and permutations, proves minimal three-transfer repair. Prior ACZ and proportional layers credited, no full Woodall.

December 31: [Scope](condensation-anchor-holonomy/PRIORITY.md). Builds on R464 and previous split-bridge construction. New pure-bridge assignment and permutation-holonomy consistency remove internal-sink requirements in strong macro-components and yield degree-exact tree condensation. No general Woodall claim; established regular instances and ACZ credited.

December 31: [Free terminal row completion](free-terminal-row-packings/PRIORITY.md) bypasses the terminal holonomy restriction for all k≥3 and arbitrary directed macro-multigraphs in the specified missing-neighbor family; permits certain colliding terminal labels. Prior split bridges, ACZ and general quarter bound credited; no general priority or conjecture claim.

December 31: [Irregular two-bridge extension](irregular-two-bridge-extensions/PRIORITY.md), new dummy-vertex application of BKW (1997), arbitrary nonregular omissions and general seed recursion. Prior Woodall families credited; provisional scope only.

December 31: [Unrestricted single-anchor extension](unrestricted-single-anchor/PRIORITY.md). Monotone colour-chain removes prior tail multiplicity restriction; targeted comparison with SSC, ACZ, Guenin and balanced single-sink interfaces; provisional new restricted scope only.


