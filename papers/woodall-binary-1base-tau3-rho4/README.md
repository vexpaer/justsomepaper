# Woodall's conjecture at τ=3, ρ=4 for binary 1-base matroids

**Ximing Wang** · [Manuscript PDF](woodall_tau3_rho4_binary_consolidated_rev3.pdf) · [TeX](woodall_tau3_rho4_binary_consolidated_rev3.tex) · [provisional O.W.L. E / 87](RATING.md).

**Scope.** A sink-regular (3,4)-bipartite digraph with minimum dicut 3, discrepancy 4, and a binary 1-base matroid has three disjoint dijoins. Separately, the proof excludes every rank-four, 12-element, three-base-partitionable candidate for this 1-base matroid that has a contraction whose simplification is the Fano matroid, without a representability assumption. General Woodall and general nonbinary (τ,ρ)=(3,4) remain open.

**Proof evidence.** A classification of 361 binary matroid classes gives 358 direct strongly base-orderable remainder decompositions. The three exceptions are excluded via the Fano case. Exact rational Hasse-flow certificates cover 203 connected orbits and 60 disconnected certificate orbits, with all 256 disconnected affine-facet choices explicitly mapped. Verification is exact Python arithmetic, **not Lean**.

## Reproduce

Run `python3 verify.py` from this folder using ordinary Python with assertions enabled. The wrapper checks the frozen SHA-256 values, expands the two compressed JSON datasets into a temporary directory, and replays both original verifiers. It compares the regenerated direction map to the shipped explicit map. It does not modify the original archive or certificates. The author PDF and TeX are the unchanged Rev 3 files.

## AI disclosure

Gemini assisted with exploration, orbit enumeration, certificate discovery, verifier scripting, and drafting. Dot independently inspected the matroid and dicut scope, recomputed the upper-set right-hand sides and dual constraints with rational arithmetic, and checked the pinned PDF byline and both deterministic replays.

[Prior work and scope](PRIORITY.md) · [Licensing status](LICENSING.md). No external deposit or release is asserted.

## General forbidden-minor supplement (R349)

[PDF](forbidden-minors/forbidden-minors.pdf) · [TeX](forbidden-minors/forbidden-minors.tex) · [original verifier](forbidden-minors/verify_r349_woodall_excluded_minors_O7_F7_V8_P8.py) · [independent verifier](forbidden-minors/verify_independent.py).

All 1-base matroids under the ACZ sink-regular hypotheses lie in the stated lattice-modular class. This class is minor- and dual-closed and excludes O7, non-Fano, Fano, their duals, Vámos V8, and ternary P8 as minors by balanced indicator identities. In particular **every binary 1-base matroid in the ACZ domain is regular**, not just the original rank-four case. Pointwise proofs on 192 Boolean cells independently replayed by rank-by-bases with full flacet tests and direct GF(3) dependence checks. No claim of minimal excluded minors, of membership inferred from a relaxation, or of full Woodall packing. Lean pending.

## Near-regularity and quaternary supplement (R350)

[PDF](near-regularity/near-regularity.pdf) · [TeX](near-regularity/near-regularity.tex) · [independent replay](near-regularity/independent.py). The new balanced certificates eliminate AG(2,3) minus a point and its dual/Delta–Y exchange, plus doubly relaxed P8 and its six-hyperplane relaxation. In the lattice-modular class, ternary equals near-regular, and GF(4) representability is equivalent to excluding U2,6, U4,6, P6. Actual lattice-modular presentations show sharpness inside that class, not realization by all Woodall digraphs. The original six exact checks and 256 independent Boolean cells plus the P6 71-upset audit passed. Lean not yet formalized; general Woodall remains open.

## Regular decomposition and the threshold barrier (R351)

[PDF](regular-threshold/paper.pdf) · [TeX](regular-threshold/paper.tex) · [Independent replay](regular-threshold/independent351.py). Alternative proof for rank ≤4 regular three-base-partitionable matroids; both K4-minor-free remainder and its partition into two bases are verified. Explicit simple graphic and subdivided cographic families show the general regular-matroid property cannot hold uniformly beyond rank four. This is not a Woodall counterexample; the previously admitted binary rank-four scope overlaps. Lean pending.

## Genuine dicut-flow obstruction (R353)

[PDF](dicut-flow-no-go/paper.pdf) · [TeX](dicut-flow-no-go/paper.tex) · [original replay, scoped](dicut-flow-no-go/verify_r353_woodall_simple_graphic_nogo.py) · [independent replay](dicut-flow-no-go/independent.py). For every integer τ≥3, a sink-regular positively integer-weighted (τ,τ+1)-bipartite digraph with minimum dicut at least τ cannot have its 1-base matroid equal to the cycle matroid of any simple 3-connected graph, including K6 at τ=3. Exact symbolic flow and Boolean-cell inequalities, with 8,128 direct cell checks, 39,396 cell-flow checks, 61,504 gap checks and all 65,534 proper vertex masks for the positive multigraph example independently replayed. This is a non-realizability theorem, not a proof of the full rank-five ACZ Question 8.1 or Woodall. No zero-weight arc claim; Lean pending.

## Full counterexample to ACZ Question 8.1 (R354)

[PDF](acz-q81-counterexample/paper.pdf) · [TeX](acz-q81-counterexample/paper.tex) · [original exact replay](acz-q81-counterexample/verify_r354_acz_q81_all_tau_refutation.py) · [independent constructive packing](acz-q81-counterexample/verify_all_tau_packings.py). For every integer τ≥3 an explicit simple weakly connected unweighted sink-regular (τ,τ+1)-bipartite digraph with 6τ²+3τ+3 vertices, 3τ²(τ+1) arcs and discrepancy 3(τ−1) disproves the existential question: every basis complement fails SBO. At τ=3 this is a 66-vertex 108-arc example. The revised proof constructs τ disjoint dijoins for every member of the family via designated-occurrence bipartite edge coloring. Original verifier 4/4 PASS; independent constructive replay τ=3…30, 676,998 arcs, all obstruction triples checked through τ=18. This resolves Question 8.1, not Woodall's general conjecture. Lean pending; no new release/DOI.

## Pairwise obstructions to ACZ Question 8.2 (R356)

[PDF](acz-q82-obstructions/paper.pdf) · [TeX](acz-q82-obstructions/paper.tex) · [Extended exact replay](acz-q82-obstructions/verify_r356_acz_q82_all_tau_obstructions.py). For every τ≥3 there exist explicit simple sink-regular digraphs with τ disjoint dijoins and prescribed M0 or M1 basis partitions admitting no disjoint pair of realizing rounded 1-factors, even fractionally. Single-cut excess holds automatically at τ=3 but fails for every τ≥4 in M0, with M1 examples verified through 30. Given one witness at τ=3, residual Hakimi orientations exactly characterize the remaining pair; weighted length inequalities characterize fractional simultaneous realizability. Five verifier suites pass, parameter ranges extended through 30. Prior Eriksson prescribed-full-realizability obstructions credited; no full Q8.2 characterization or Woodall solution. Lean pending.

## Planar prescribed-basis connected-complement conjecture (R358)

[PDF](acz-conj84-planar-refutation/paper.pdf) · [TeX](acz-conj84-planar-refutation/paper.tex) · [independent replay](acz-conj84-planar-refutation/independent.py). Refutes ACZ Conjecture 8.4, even for simple 3-connected planar sink-regular (3,4)-bipartite digraphs with three disjoint rounded 1-factor dijoins (all discrepancy ρ≥3). The stronger simultaneous obstruction applies to all three bases of a prescribed partition when ρ≥9. The 37- and 135-vertex seed certificates and universal sink inflation are exact. It does not refute Woodall or Barnette or the unrestricted existential-over-all-bases variant. Original and independent replay pass; Lean pending, priority provisional.

## Half-integral gap and prescribed-base complexity (R357)

[PDF](acz-q82-integrality-gap/paper.pdf) · [TeX](acz-q82-integrality-gap/paper.tex) · [original verifier](acz-q82-integrality-gap/verify.py) · [independent verifier](acz-q82-integrality-gap/verify_independent.js). For every τ≥3, a simple sink-regular graph with a genuine τ-dijoin packing has a prescribed partition into M1 bases with a half-integral full realization, but no integral pair for Q0 and Q1. For every fixed τ≥3, the prescribed M0 pair, triple, and full realization decisions are NP-complete under the stated known-packing/base promises. Independent proof repairs replace the local SCC argument and the binary split reduction with complete core reachability and capacity-one bridge constructions; NO-instance base membership is independently established. Exact 46-pattern base audit, 491 search nodes, three skeleton reorientations and 4096 directed-graph split tests. Not NP-hardness for arbitrary M1 input or a solution of Woodall. Lean pending.

## Primal separator reductions (R359)

[PDF](dijoin-separator-gluing/paper.pdf) · [TeX](dijoin-separator-gluing/paper.tex) · [exact verifier](dijoin-separator-gluing/verify.py). Proves weighted two-vertex and common chain-three separator gluing, including the stated unweighted refinements, and an exact k-chain criterion with a six-vertex sharp counterexample to this gadget at k=4. Single gluing of the stated known base classes only; arbitrary recursive closure and bit-polynomial explicit output are not claimed. Lee–Wakabayashi's prior weighted series-parallel theorem and ACZ one-vertex reduction credited. Actual replay 5/5. Lean pending.

## Polytree-reachability total unimodularity (R360)

[PDF](polytree-reachability-tu/paper.pdf) · [TeX](polytree-reachability-tu/paper.tex) · [exact verifier](polytree-reachability-tu/verify.py). Each minimal nonempty dicut of a weakly connected polytree-reachability bipartite graph is a source star, sink star, or fundamental tree-arc cut. The resulting network-matrix representation proves TU, weighted packing equality, peeling integrality and IDP, output-sensitive minimum-total-cost packing. The cube determinant-two and SSC triangular prism fractional vertex show the polyhedral limits. Standard SSC/cograph consequences not claimed as novel. Independently replayed 60 instances, 800 minors, 100 cographs and both finite witnesses. Lean pending.

## Weighted unicyclic block packing (R361)

[PDF](unicyclic-block-packing/paper.pdf) · [TeX](unicyclic-block-packing/paper.tex) · [prior work](unicyclic-block-packing/PRIORITY.md) · [independent replay](unicyclic-block-packing/verify_independent.py). For all nonnegative integer weights and targets on arbitrary complete blowups of bipartite unicyclic skeletons with attached trees, weighted Edmonds–Giles packing holds. Corrected bridge-tree dual-potential sign and proved integral splitting. 430/430 original checks, 330 dicuts, 147 split targets and 336 tied minimizers independently replayed. Not general Woodall. Lean pending.

## General oriented polytree through-flow formulation (R362)

[PDF](oriented-polytree-through-flow/paper.pdf) · [TeX](oriented-polytree-through-flow/paper.tex) · [independent checks](oriented-polytree-through-flow/verify_independent.js) · [prior work](oriented-polytree-through-flow/PRIORITY.md). Exact canonical dicut characterization and compact totally unimodular extended network-flow formulation for arbitrary oriented-tree block blowups and polytree reachability (including empty blocks). All integer weights and targets admit peeling in output-sensitive polynomial time. Original 540 weighted packings and 9 unweighted checks; independently 7,084 graphs, 141,383 nonempty dicuts, 16,996 peeling steps, and 699,979 induced-subgraph checks. Both classes lie within Floros's claimed 5-chordal theorem; contribution is independent compact EF proof and explicit non-TU/exponential cut barrier, not a new broader packability class. General Woodall unresolved. Lean pending.

## General oriented unicyclic packing and twin-boundary gluing (R366)

[PDF](oriented-unicyclic-block-packing/paper.pdf) · [TeX](oriented-unicyclic-block-packing/paper.tex) · [independent audit](oriented-unicyclic-block-packing/audit.py) · [prior work](oriented-unicyclic-block-packing/PRIORITY.md). R366 corrected: all nonnegative integer weights on complete independent-block substitutions of oriented unicyclic skeletons with incoming trees at cycle sources and outgoing trees at cycle sinks admit weighted dijoin packing at the minimum dicut weight. Capped long-hop network and two-sided dual telescope validated; recursive closure requires a genuine sink/source twin-boundary separation order, including non-tight complete bipartite bridges. H1-only dummy augmentation is false (exact five-vertex example), corrected. Original 502 packings, 1,340 dijoins, 166 dual-level checks; independent 25,000 trial generator checked 12,841 full packings, with exhaustive cuts for small graphs. General Woodall remains open; not a solution of the false general weighted conjecture. Lean pending.

## Exact non-twin boundary deficit criterion (corrected R368)

[PDF](non-twin-boundary-deficits/paper.pdf) · [TeX](non-twin-boundary-deficits/paper.tex) · [independent replay](non-twin-boundary-deficits/verify_independent.py) · [priority](non-twin-boundary-deficits/PRIORITY.md). A normalized positive-intersecting partition-envelope proof characterizes common integral dummy-star capacities, with unconditional weakly connected two-vertex feasibility and independent common-terminal monotonicity characterization. Every given pair of augmented-side packings recombines; R367 is held and not assumed. Explicit counterexample to pre-normalization supermodularity. 2,506 exhaustive direct comparisons and 1,359,754 envelope assertions, plus original verifier pass. No general Woodall theorem, no Lean.

## Arbitrary odd-hop fan-sink packing (R369/R370, corrected)

[PDF](odd-hop-fan-sink/paper.pdf) · [TeX](odd-hop-fan-sink/paper.tex) · [original replay](odd-hop-fan-sink/r370.py) · [independent replay](odd-hop-fan-sink/independent.py) · [priority](odd-hop-fan-sink/PRIORITY.md). For every specified fan-sink digraph with singleton first pole, at least one directed spine, arbitrary terminal/internal sink layers and arbitrary alternating odd-hop branches, the minimum weighted nonempty dicut is attained by an integral dijoin packing. Signed shortest-path projection and compressed Hoffman circulation provide an output-sensitive method, including the actual original Witness C with τ=4. Corrected fixture identification and conditional separator scope. Original 480 packings plus independent 729 ternary instances, 400 mixed cases and ten Witness C allocations; not general Woodall or arbitrary recursive gluing. Lean pending.


## Spineless odd-hop fan-sink packing (R371, corrected)

[Independent corrected proof source](spineless-odd-hop-fan-sink/paper.md) · [budget audit](spineless-odd-hop-fan-sink/verify_budgets.js) · [projection/cut audit](spineless-odd-hop-fan-sink/verify_projection.js). Removes the directed-spine hypothesis for the stated purely bipartite fan-sink class, with coupled forward/backward anchor budgets. Corrected mixed-arc cycles and terminal projection; 35,311 budget profiles and 1,200 global instances (994,560 Hoffman cuts) independently verified. No unconditional non-twin recursive gluing, general Woodall resolution or Lean; PDF/typesetting follow-up pending.

## Both-end double-fan weighted packing (R372, corrected)

[PDF](double-fan-split-root/paper.pdf) · [TeX](double-fan-split-root/paper.tex) · [exact integer verifier](double-fan-split-root/verify.py). Arbitrary source and sink boundary layers, odd-hop double-fan branches with first internal sink singleton, and at least one full direct layer or directed spine. Exact three-variable bottleneck alignment and split-root integral circulation prove weighted packing in this family. Verified 1,458 alignment cases, 291 full packings, 758 dijoins, 202 exact cut checks. Spineless double-fan and general non-twin gluing not covered; not a proof of Woodall. Lean pending.

## Spineless both-end double-fan packing (R373)

[PDF](spineless-double-fan/paper.pdf) · [TeX](spineless-double-fan/paper.tex) · [verifier](spineless-double-fan/verify.py). Reviewed Gemini1 R373. Extends R372 to spineless, arbitrary two terminal sets, odd-hop branches with internal singleton sources and singleton first sink. Six dicut families; dual bottleneck star projection and positive/zero backward bottleneck split. Corrected prefix shore, self-pair distance assertion, and phase-two strong polynomial implementation: unit-drop proves existence, one feasible circulation with fixed terminal flows realizes the target; output-sensitive full packing. Original verification 1500 star projections, 444 packings, 1516 dijoins, 188 brute cut checks, 352 residual triggers passed on independent run. Lee–Wakabayashi DOI 10.1002/jgt.1022 and Younger SSC theorem credited; general weighted conjecture false, no general Woodall solution. No global priority claim; Lean pending.

## Hybrid complete-bipartite and double-fan packing (R374)

[PDF](hybrid-double-fan/paper.pdf) · [TeX](hybrid-double-fan/paper.tex) · [verifier](hybrid-double-fan/verify.py). Reviewed Gemini1 R374. With a directed spine or full direct layer, allows mixed 3-hop complete bipartite internal layers, longer sink-expanded and source-expanded branches and directed spines. Unified hub-transfer and split-root circulation give exact integer peeling. 503+511 star projections, 431 packings, 1037 dijoins, 180 exact cut checks independently replayed. Prior Lee–Wakabayashi DOI 10.1002/jgt.1022, Younger SSC and R372 credited; spineless mixed Type A not proved. General weighted conjecture false, no full Woodall claim. No global priority certification; Lean pending.

## Multi-stage layered hybrid chain packing (R375, corrected)

[PDF](multistage-hybrid-chain/paper.pdf) · [TeX](multistage-hybrid-chain/paper.tex) · [original replay](multistage-hybrid-chain/verify.py) · [independent audit](multistage-hybrid-chain/audit.py) · [priority](multistage-hybrid-chain/PRIORITY.md). Arbitrarily many consecutive stages with arbitrary nonempty separator layers, each with direct complete layer or directed spine and mixed Type A/B/C branches. New vertexwise mixed-separator bottleneck and paired-root integral circulation preserve all crossing cut requirements. Corrected canonical cut proof, signed projection and transportation lift, finite bypass capacity and output-sensitive full-output complexity. Original 431 packings/965 dijoins; independent 6,177 projection systems, 70,048 exact distances and 438 brute-cut comparisons pass. Overlap with SSC/series-parallel and Floros five-chordal credited; direct edge plus five-edge branch may induce a six-cycle. No general Woodall or recursive tree/cycle gluing, E/87 retained; Lean pending.

## Mixed Type M spineless and oriented-tree separator packing (R376–R377, corrected)

[Spineless Type M PDF](mixed-type-m-spineless/paper.pdf) · [tree separator PDF](oriented-tree-separators/paper.pdf) · [independent exact min-cut oracle](oriented-tree-separators/verify_tree_independent.py) · [priority](oriented-tree-separators/PRIORITY.md). Mixed sink/source-expanded independent-set layers with singleton ends, exact endpoint modification projection and split-root positive/zero backward bottleneck coupling; oriented tree separator networks with complete direct layer or genuine directed fan-spine per stage, arbitrary Type A/M branches, exact vertexwise mixed separator cut lower bound and finite paired hubs. Original 1254/404 packings and 1635/261 projections pass; 700 independent random weighted cut cases and 8,324,816 shore masks pass. Minimum-cut formula, not a classification of every inclusion-minimal shore; no arbitrary partial direct edge or cyclic separator gluing. E/87 retained, no general Woodall or Lean.

## Recursive two-terminal SP and Hamiltonian-path layered DAGs (R378–R379)

[SP PDF](recursive-sp-separators/paper.pdf) · [HP DAG PDF](hamiltonian-layered-dag/paper.pdf). Under specified spined hybrid block assumptions, arbitrary nested series/parallel non-singleton separators and arbitrary forward shortcuts of a Hamiltonian-path layered DAG have exact weighted minimum-dicut formulas and integral port/dual-hub circulation packing. Corrected arc indexing, parallel arc identity, frontier and net-flow accounting; only the stated classes. Historical replays on the earlier incomplete endpoint-cut lists: 381/345 packings, 1,494/1,502 dijoins, 205/203 brute-cut checks; 186 new independent shore enumerations passed. Prior series-parallel/SSC results credited. No general Woodall proof, E/87 retained, Lean pending.

**Correction (Dec 25):** the R378/R379 draft Type M interval lists/projection missed some endpoint cuts. The SP/HP conclusions follow from corrected R380 below; use its complete pair system and verifier, not the earlier incomplete checkers. R376/R377 already include all pairs.

## Arbitrary two-terminal layered hybrid DAGs (R380, corrected)

[PDF](two-terminal-layered-dag/paper.pdf) · [TeX](two-terminal-layered-dag/paper.tex) · [corrected verifier](two-terminal-layered-dag/verify.py) · [independent audit](two-terminal-layered-dag/audit.py) · [priority and erratum](two-terminal-layered-dag/PRIORITY.md). Extends spined hybrid Type A/M/D block replacement to an arbitrary finite two-terminal macro DAG, including incomparable separators, N-crossings and unbounded treewidth. Exact vertex-split reverse-coupled maximum flow, signed net port accounting, all forward/backward Type M interval pairs, and integral output-sensitive peeling. An explicit six-vertex counterexample to the earlier incomplete cut formula (11 vs true 2) is repaired. Corrected original tests: 287 packings, 927 dijoins, 164 exact minimum-cut replays; independent 954 cases, 81,302 dicut shores and 1,586 dijoins. No full Woodall claim. E/87 retained; Lean pending.


## Dense bipartite crossing-free deletion packing (R392, corrected)

[PDF](crossing-free-deletion-packing/paper.pdf) · [TeX](crossing-free-deletion-packing/paper.tex) · [edge-disjoint verifier](crossing-free-deletion-packing/verify_block_disjoint.js) · [comparable overlap verifier](crossing-free-deletion-packing/verify_crossing_free.js) · [priority](crossing-free-deletion-packing/PRIORITY.md). Corrected R392: any direct source-to-sink complete bipartite clustered orientation with maximum deletion degree d≥2, p,q≥8d+3, and incomparable maximal nonempty deletion bicliques disjoint on at least one shore, attains integral weighted dijoin packing τ. Comparable intersecting bicliques are allowed; earlier necessity assertion false (K3,3 minus a corner). Added missing row-anchor degree term, robust rounding chain and cluster totals. 240 singleton-cluster graphs, 1,200 integer peeling steps, 800 low-chain steps, 39,480 maximal cut audits passed. Not arbitrary hybrid extensions or general Woodall; Lean pending.

## Two-biclique-bounded dense deletion packing (R393, corrected)

[PDF](two-biclique-bounded-deletion-packing/paper.pdf) · [TeX](two-biclique-bounded-deletion-packing/paper.tex) · [exact verifier](two-biclique-bounded-deletion-packing/verify.js) · [scope and priority](two-biclique-bounded-deletion-packing/VERIFICATION.md). R393 independently repaired: for direct source–sink dense bipartite blocks with arbitrary nonempty clusters, d≥2, p,q≥12d+1, and each deleted edge belonging to at most two maximal deletion bicliques with both sides≥2, exact weighted dijoin packing τ; covers truly incomparable overlapping deletion diamonds. Corrected low-cut poset, two-branch bounded circulation, all cluster/vertex totals, separated high-cut errors and polynomial forced-side min-cut enumeration. 100 cases, 321 peels (179 diamonds), 1,393 maximal cut audits pass. Direct arcs only, no hybrid lifting or general Woodall. E/87 retained, Lean pending.

## Arbitrary bounded-degree dense deletion packing (R394–R395)

[Linear square-sunflower cutoff](dense-unrestricted-deletion-packing/r394.pdf) · [General quadratic cutoff](dense-unrestricted-deletion-packing/r395.pdf) · [R394 exact replay](dense-unrestricted-deletion-packing/verify_r394.py) · [R395 exact replay](dense-unrestricted-deletion-packing/verify_r395.py) · [scope and priority](dense-unrestricted-deletion-packing/VERIFICATION.md). R394 and R395 independently corrected and strengthened. R394: direct weighted bipartite clusters, max deletion degree d≥2, forbidden K2,3/K3,2, arbitrary overlapping square-sunflowers, linear cutoff p,q≥12d+1; all but tightest low square via dual rounding and one chain. 80 cases/738 peels. R395: arbitrary max-degree d≥1 deletion graph, no biclique restriction; compressed actual profiles≤2d, common intersections by d+1 witness subfamily, polynomial constrained min-cuts avoid enumerating all bicliques. Exact weighted packing at p,q≥max{(d+1)(3d+2),(2d+6)d+2d+2}, equals (d+1)(3d+2) for d≥3 (44 at d3), polynomial per peel even variable d; 80 cases,156 peels,19,916 cut checks,94 low cuts. R394 remains sharper in its restricted class. Direct arcs only, no arbitrary hybrid extension or general Woodall, no Lean. E/87 retained to avoid double-counting related structural methods.


## Arbitrary bounded-degree deletions: linear cutoff (R397)

Direct weighted source–sink clusters with arbitrary deletion graph of maximum degree d≥1 now admit τ disjoint dijoins with p,q≥9d (asymmetric min≥7d/max≥9d or min≥6d/max≥10d). Row-normalized low-support compression and integer return circulation replace the quadratic threshold; polynomial per peel. Independent replay 107 cases, 349 peels and 83,705 maximal-cut audits. General Woodall remains open and no Lean is claimed.

[PDF](dense-linear-deletion-packing/paper.pdf) · [TeX](dense-linear-deletion-packing/paper.tex) · [Verification files](dense-linear-deletion-packing/)


## Overlap-sensitive deletion packing below 7.5d

R398 incoming 9d+2 cutoff held as weaker than merged 9d. Independent repair proves symmetric threshold p,q≥4d+ceil(2√[d(3d+1)])≈7.464d and asymmetric condition min≥E+2d,max≥d+E+ceil(d(d+E+1)/(E−2d)) for integer E>2d, by high-cut overlap accounting. Exact replay 111 cases, 382 dijoins/peels, 66,929 maximal-cut audits, 64,220 degree-budget checks and 12 actual high-rounding cuts passed. Scoped improvement retains E/89; general Woodall conjecture and Lean not solved.

[PDF](dense-overlap-deletion-packing/paper.pdf) · [TeX](dense-overlap-deletion-packing/paper.tex) · [Verification](dense-overlap-deletion-packing/)


## Mixed orientations, linear obstructions, and balanced bisection (R400/R402/R403)

R400, R402, and R403 audited: bidirectional matching threshold 2d−1 for source–sink connectivity (sharp at 2d−2); explicit mixed weighted obstructions; exact direct linear obstruction family p=floor((6d_T+6)/5), q=floor((6d_S+6)/5), τ=2, ν=1, binary weights for d_S,d_T≥12 and scaled parity formula; balanced bisection at q≥floor(10d/3)+1,p≥p2(q,d), with τ≥3 reduction to base τ=2 at p≥p3(d), even τ≥4 halved at p,q≥3d+1. 5,436 exhaustive orientations, 98 sharpness families, 4,094 core subsets, 10,000 degree profiles, 75,800 integer threshold checks and 294 original bisections passed. Corrected full core, sharpness matching, recursion leaf count, output complexity and full-cluster sublattice scope; LP barrier withheld. Known weighted counterexamples credited, general Woodall open, no Lean. Provisional E/89 retained.

[Mixed orientation PDF](mixed-orientation-matching-threshold/paper.pdf) · [Direct lower bound PDF](direct-linear-parity-obstructions/paper.pdf) · [Balanced bisection PDF](balanced-bisection-deletion-packing/paper.pdf)


## December 26 — Constructive Kempe packing at small deletion degree

Gemini1 R406/R408 independently audited and repaired: direct nonempty source–sink cluster blowups of K_{p,q}−H with arbitrary nonnegative integer arc weights admit exact weighted dijoin packing ν=τ for unrestricted Δ(H)≤2, p,q≥7 (including C4), and separately arbitrary H with min(p,q)≤2. For C4-free H with Δ(H)≤d, all p,q≥2d+2 suffice. Exact Kempe repair with weighted multigraph expansion, corrected small-side no-new-red-bad argument and phase-count/output-sensitive complexity. Two incoming verifiers and independent 9,977 forced-bad multigraphs / 30,318 candidate flips pass. General Woodall open, threshold not globally optimal, no Lean. Provisional E/89 retained.

[Unrestricted degree two PDF](delta-two-kempe-packing/paper.pdf) · [C4-free cutoff PDF](c4free-kempe-packing/paper.pdf) · [Priority and verification](c4free-kempe-packing/)

## December 26 — Five-cluster degree-two packing

[PDF](delta-two-five-cluster-packing/paper.pdf) · [Source](delta-two-five-cluster-packing/paper.tex) · [Priority](delta-two-five-cluster-packing/PRIORITY.md) · [Exact checks](delta-two-five-cluster-packing/verify.log). Gemini1 R409 independently repaired: arbitrary degree-two deletion graph H (including C4), p,q≥5, nonempty clusters and arbitrary individual nonnegative integer arc weights give ν=τ, improving both prior unrestricted ≥7 and C4-free ≥6. New asymmetric five-cluster boundary proof with third base edge; only smaller side 3,4 remain within degree-two family. Complexity polynomial in explicit edge-copy expansion, not binary encoded weight alone. 11,679 color families, 31,294 flips, 35,643 pair comparisons and 28,520 physical shore checks pass. General Woodall open; no global sharpness claim or Lean. E/89 retained.

## December 26 — Small-side disjoint/circulation packing

[PDF](small-side-disjoint-circulation-packing/paper.pdf) · [TeX](small-side-disjoint-circulation-packing/paper.tex) · [Priority](small-side-disjoint-circulation-packing/PRIORITY.md) · [Verification](small-side-disjoint-circulation-packing/). Gemini1 R410 not admitted as universal: independent scoped repair proves arbitrary weights and side sizes for disjoint maximal deletion bicliques, private/common-target circulation (C6 with isolated targets), and a signed-row TU criterion. Exact 67/132 reduced smaller-side 3/4 templates certified (31/39 at side 3), 65 unclassified by criteria; 1,216 endpoint-column checks and 512 full-biclique parity colorings. The latter obstruction has τ=1 and is not a packing counterexample. E/89 retained; general Woodall and other degree-two cases remain open, Lean pending.

## December 26 — Degree-three induced H7-free weighted packing

[PDF](delta-three-induced-h7-free/paper.pdf) · [TeX](delta-three-induced-h7-free/paper.tex) · [Priority](delta-three-induced-h7-free/PRIORITY.md) · [Verification](delta-three-induced-h7-free/). Gemini1 R411 independently repaired: Δ(H)≤3, induced H7-free deletion graph and p,q≥17 imply arbitrary integer weighted packing equality for all nonempty clusters. Prior unrestricted threshold 23; new restricted theorem permits larger complete bicliques and four-cycles. Unrestricted R411 not admitted. Separately exact degree-seven minimum for specified Schrijver three-path/four-shore obstruction architecture, arbitrary side sizes, two 9×9 degree7 realizations τ2 ν1; not global Δ6 counterexample exclusion. 1,944 normalized profile patterns, 524,288 shore checks, 1,024 parity colorings and all-size six Δ6 failures verified; 16 common-edge tables, 56 parity and 49 plateau controls. General Woodall open, no Lean, E/89 retained.

## December 26 — All degree-two cluster deletions

[PDF](all-degree-two-cluster-deletions/paper.pdf) · [TeX](all-degree-two-cluster-deletions/paper.tex) · [Priority](all-degree-two-cluster-deletions/PRIORITY.md) · [Verification](all-degree-two-cluster-deletions/). Gemini1 R412 independently repaired: arbitrary p,q≥1, Δ(H)≤2, arbitrary nonempty source/sink clusters and individual nonnegative integer arc weights give weighted dijoin equality; all 65 outstanding small-side templates closed. All-disjoint blockers repaired and local-improvement termination explicit over minimal reduced mixed cuts. Polynomial in input and explicit edge-copy expansion. Exact 132 templates, 780 weighted packings, 2,340 dijoins, 1,244 adversarial cases, 512 negative controls; independent 10,172 direct-shore reductions and 194 CSP packings/421 dijoins/2,909 branch nodes PASS. General Woodall and Δ≥3 not solved; no Lean. E/89 retained.

## December 26 — Unrestricted degree-three side-size 18

[PDF](unrestricted-degree-three-side-eighteen/paper.pdf) · [TeX](unrestricted-degree-three-side-eighteen/paper.tex) · [Priority](unrestricted-degree-three-side-eighteen/PRIORITY.md) · [Verification](unrestricted-degree-three-side-eighteen/). Gemini1 R413 independently audited: unrestricted Δ(H)≤3, p,q≥18, arbitrary nonempty source/sink clusters and nonnegative integer individual arc capacities imply weighted dijoin equality, improving unrestricted threshold 23 to 18. Six-edge chains and H7 third-color plateau repaired. 155,417 direct shores, 725 packings/2,177 dijoins, 550 repairs and 1,104 candidate swaps PASS. Polynomial in explicit edge-copy expansion, not strongly polynomial. General Woodall remains open; no Lean. E/89 retained.

## December 26 — Domino-free height-four laminar packing

[PDF](domino-free-laminar-chain-packing/paper.pdf) · [TeX](domino-free-laminar-chain-packing/paper.tex) · [Priority](domino-free-laminar-chain-packing/PRIORITY.md) · [Verification](domino-free-laminar-chain-packing/). Gemini1 R414 independently strengthened: for every d≥3, p,q≥3d+3, induced-domino-free H with Δ(H)≤d and no five-member common-edge maximal-biclique chain, arbitrary nonempty cluster blowups and integer individual capacities satisfy weighted dijoin equality. No five-member chain is automatic for d≤4. Global height≤4 gives strictly order-increasing longest-chain ranks, the same four-rank tent potential, and uniform polynomial enumeration using ≤4 target-neighborhood intersections. Thus d=3 cutoff12, d=4 cutoff15, d=5 cutoff18 with chain condition, and arbitrary higher d under height restriction. Classical domino-free biclique order criterion credited to Amilhastre–Vilarem–Janssen. 1,575,714 direct shores,459 packings,1,377 dijoins,308 repairs,630 candidate swaps,65,536 labelled 4×4 equivalence checks root PASS. No unrestricted general conjecture resolution, no Lean; E/89 retained.

## December 26 — Domino-free arbitrary chain-height packing

[PDF](domino-free-unbounded-chain-packing/paper_r415_universal_linear_h7free.pdf) · [TeX](domino-free-unbounded-chain-packing/paper_r415_universal_linear_h7free.tex) · [Independent audit and priority](domino-free-unbounded-chain-packing/AUDIT.md) · [Verification](domino-free-unbounded-chain-packing/root-verify.js). Gemini1 R415 independently audited and extended: every d≥1 and p,q≥3d+3 with induced-domino-free H, Δ(H)≤d (all chain heights), arbitrary nonempty cluster blowups and individual integer capacities give weighted dijoin equality. Binary-exponential Kempe potential eliminates height restriction; two-row biclique closure enumerates in uniform polynomial time, though repair bound exponential in d. 65,536 graph enumeration, 765 weighted packings, 2,844 dijoins, 766 repairs, 11,368 candidate swaps and 357 actual new blue blockers passed. Prior merged R414 already covers height≤4 and all d≤4; classical order and enumeration credited. No unrestricted general conjecture resolution or Lean. E/89 retained.

## December 26 — Unrestricted degree-three side-size twelve

[PDF](unrestricted-degree-three-side-twelve/paper.pdf) · [TeX](unrestricted-degree-three-side-twelve/paper.tex) · [Priority](unrestricted-degree-three-side-twelve/PRIORITY.md) · [Verification](unrestricted-degree-three-side-twelve/). Gemini1 R416 independently repaired the invalid global common-edge and fixed-third-wing assumptions. Every unrestricted Δ(H)≤3 with p,q≥12 (previous unrestricted cutoff18), arbitrary nonempty clusters and individual nonnegative integer capacities gives weighted dijoin equality; includes induced H7 and three-wing ambient structures. 71,769 direct shores, 564 packings, 1,680 dijoins, 413 repairs, 11,330 swap checks and all 41,503 labelled 4×4 graphs passed. Explicit-expansion polynomial, no sharpness below12 or general Woodall claim, no Lean. E/89 retained.

## December 26 — Polynomial domino-free level repair

[PDF](domino-free-polynomial-level-repair/paper.pdf) · [TeX](domino-free-polynomial-level-repair/paper.tex) · [Priority](domino-free-polynomial-level-repair/PRIORITY.md) · [Verification](domino-free-polynomial-level-repair/). Gemini1 R417 independently audited: at prior domino-free Δ(H)≤d, p,q≥3d+3, descending-level Kempe repair needs at most τ|M(H)|≤τ|E(H)|≤τd min(p,q) swaps. Harmonic edge charging, pairwise closure with radix dedup before expensive closure, O(d²|E(H)|) word-operation enumeration; algorithm polynomial in explicit arc-copy expansion, not binary weights. 65,536 graph checks, 48,160 domino-free, 189,933 biclique/candidate and 353,120 edge-charge checks; five incoming suites pass, including 24 downward blockers. No threshold improvement, general Woodall remains open, no Lean; E/89 retained.

## Residue-adaptive staircase rounding (R425–426) — December 27, 2026

[Manuscript](residue-adaptive-staircase-rounding/paper.pdf) · [TeX](residue-adaptive-staircase-rounding/paper.tex) · [Scope and priority](residue-adaptive-staircase-rounding/PRIORITY.md) · [Verification](residue-adaptive-staircase-rounding/).

Arbitrary deletion degree d in direct bipartite clusters: p,q≥floor(10d/3)+1, τ≥4 threshold 3d+1, τ=2 exact quadratic cutoff; 519,213 arithmetic checks, output-sensitive construction. E/89 retained. No Lean verification or general-conjecture claim.


## Complementary-shore and parity-potential rounding (R427–429) — December 27, 2026

[PDF](complementary-shore-parity-potential/paper.pdf) · [TeX](complementary-shore-parity-potential/paper.tex) · [Scope and verification](complementary-shore-parity-potential/). E/89 retained. Arbitrary bounded deletion degree in direct nonempty bipartite clusters: all-connectivity cutoff floor((9+sqrt(105))d/6)+1, τ=2 cutoff floor((3d+sqrt(11d²+4d))/2)+1. 244,413 exact potential pairs, 260 DP matches, 28 additional verified packings plus R427 checks. Output-sensitive, not strongly polynomial in binary weights; no general Woodall resolution or Lean.

## Direct compressed dijoin packing for oriented-tree blowups (R440 audit) — December 27, 2026

[PDF](oriented-tree-compressed-dijoin-packing/paper.pdf) · [TeX](oriented-tree-compressed-dijoin-packing/paper.tex) · [Scope and verification](oriented-tree-compressed-dijoin-packing/). Deletion-free arbitrary oriented tree antichain blowups with forward shortcuts; explicit minimum-dicut formula, integral circulation bisection and ≤2q+1-support compressed packing. 250 random trees/5,386 actual dicuts plus trillion-fold weights. Prior min-max and algorithmic claims credited, no generic firstness or positive-deletion result; E/89 retained, no Lean.


## matching deleted tree exact packing — December 27, 2026

[PDF](matching-deleted-tree-exact-packing/paper.pdf) · [TeX](matching-deleted-tree-exact-packing/paper.tex) · [Verification and scope](matching-deleted-tree-exact-packing/). Equal p≥4 bipartite-tree clusters with arbitrary matching deletion per block: exact min-dicut/pairwise disjoint dijoin count p−1 if a leaf block has deletions, p otherwise. Alternating defect palettes yield explicit polynomial packing, genuinely non-source-sink-connected classes with induced C6. 399 trees and 163,903 actual dicuts. Arbitrary unequal weights and general Woodall open; E/89 retained, no Lean.

## December 28 — Exact cut sizes and capacitated dijoin lifting

[PDF](cluster-capacitated-dijoin-lifting/paper.pdf) · [TeX](cluster-capacitated-dijoin-lifting/paper.tex) · [Verification](cluster-capacitated-dijoin-lifting/). Gemini1 R443, Gemini2 G2-05 R444, independently strengthened. For bipartite cluster networks with min cluster size ≥2d+1, exact τ=min(δ,τ(H,edge counts)); under the tightened de Werra threshold, any positive-capacity macro dijoin packing lifts, including multigraph tree packing and alternating-cycle bounds. Independent 131 graphs, 51,065 dicuts, 32 cycle checks, 117,092 threshold comparisons. General Woodall open. Parent E/89 unchanged; unformalized.

## December 28 — Four-flacet lattice-modular obstruction

[PDF](four-flacet-lattice-obstruction/paper.pdf) · [TeX](four-flacet-lattice-obstruction/paper.tex) · [Verification](four-flacet-lattice-obstruction/). Gemini2 G2-01 Woodall R1, independently corrected scope and extended GF(5) exclusion. Four circuit-hyperplanes on eight elements, balanced six-set gap −2; all-rank apex family; rational and GF(7) representations, no GF(5) representation by normalized finite exact certificate. No minimal-excluded-minor claim. Conditional on prior Woodall lattice-modular inclusion; parent E/89 unchanged, unformalized.


## December 28 — Sharp K4+ ambient size and minor-minimal four-flacet obstruction

[PDF](k4-ambient-minimal-obstruction/paper.pdf) · [TeX](k4-ambient-minimal-obstruction/paper.tex) · [Verification](k4-ambient-minimal-obstruction/). Gemini2 G2-01 R2 independently strengthened: top coverage and four private cells characterize arbitrary prescribed ambient witnesses, sharp size 11. S8^(4) is excluded-minor minimal for the abstract lattice-modular class, not necessarily actual M1. 16 ambient mask profiles, 2,137 inequalities, all 8 contractions and dual deletions. Parent E/89 unchanged; no Lean.

## December 28 — Nonregular macro divisor peeling

[PDF](macro-divisor-peeling/paper.pdf) · [TeX](macro-divisor-peeling/paper.tex) · [Verification](macro-divisor-peeling/). Gemini2 G2-05 R445 extended: connected spanning subcapacities with all degrees divisible by g yield g disjoint global dijoins via equitable edge coloring and the fixed cluster lift; exact when g=δ(D). 881 connected capacity profiles, 16,323 actual dicuts checked. Classical equitable coloring credited; general Woodall open, no Lean.

## December 28 — Simple sink-regular realization and actual dual-closed excluded minor

[PDF](simple-sink-regular-realization/paper.pdf) · [TeX](simple-sink-regular-realization/paper.tex) · [Verification](simple-sink-regular-realization/). Gemini2 G2-01 R3, independently strengthened. General degree-k sink replacement by K_{k−1,k} preserves the active-source 1-base matroid, discrepancy, min dicut and k-dijoin packability, eliminating all parallels. Explicit 45-vertex 72-arc simple realization of M(K4) plus three free elements; two same-colour switches give two-line and uniform matroids. Earlier four-flacet obstruction is an excluded minor for the minor-and-dual-closed class generated by actual simple 1-base matroids (not necessarily minor-only). 13,551 ideals, 8,192 local masks, 1,530 active subset maxima, nine colour SCCs and all eight contraction patterns checked. Classical ACZ lifting and rank-three packing credited. General Woodall open, parent E/89 unchanged, no Lean.

## December 29 — Cube lift and fixed matroid obstruction

[PDF](cube-lift-matroid-obstruction/paper.pdf) · [TeX](cube-lift-matroid-obstruction/paper.tex) · [Audit and verification](cube-lift-matroid-obstruction/). Gemini2 G2-01 R9 independently reconstructed: every k≥3, a simple cube lift with k disjoint dijoins, explicit rank-four 66/70-base deletion minor, all eight single deletions identified with a dual contraction; all higher lifts of the specified H14 graph cannot realize its K4ext minor even up to isomorphism. 573,370 H14 comparisons and 69,628 full cube source-subset checks at k3,4. The analytic cyclic-slot extension covers every k≥5. General Woodall open; E/89 retained, no Lean.

## December 29 — Free-arc and core-reservation strategy obstructions

[PDF](free-arc-strategy-obstructions/paper.pdf) · [TeX](free-arc-strategy-obstructions/paper.tex) · [Verification](free-arc-strategy-obstructions/). Gemini2 joint R11/R454 independently reconstructed: an exact minimum-cut-valid coloring requires three free-arc changes, with a simple 30-vertex lift; two failed-core, failed-ceiling weighted macro examples still attain 5 and 8 disjoint dijoins. All 256 free assignments and 1,106 macro color-cut checks verified. No general Woodall solution or Lean, E/89 retained.

## December 29 — Blocking overlaps, global locked-color obstruction and tight bipartite lifts

[PDF](blocking-overlaps-and-tight-bipartite-lifts/paper.pdf) · [TeX](blocking-overlaps-and-tight-bipartite-lifts/paper.tex) · [Exact audit and replay](blocking-overlaps-and-tight-bipartite-lifts/). Joint Gemini2 R12/R12/R455 independently corrected and extended: under specified rank-preserving minor and blocker hypotheses all six pair overlaps active and all triples nonempty; exact k=5 permanently locked U2 coloring rescued by a mincut-preserving exchange; corrected template degree count and ±1 cyclic lift criterion for true micro dijoins, with all four example lifts independently checked. 4,394 exact assertions and three original replays. E/89 unchanged; general Woodall open, no Lean.

## December 30 — Genuine semiregular H24 minor and unconditional zero-slack lifts

[Paper and exact verification](semiregular-h24-and-voltage-lifts/). Gemini2 joint R13/R13/R456 independently corrected and strengthened: three-clone degree and inactive-ground repair yields a genuine simple sink-regular (3,4)-bipartite graph with 24 active sources,32 sinks,96 arcs and three disjoint dijoins realizing the seven-element rank-four minor; all 16,777,214 actual proper source sets pass the exact minor census. New blocker-deficiency bound and two-arc U2 rescue; arbitrary finite-group zero-slack voltage lifts preserve every macro dijoin without repeated-bundle color hitting. E/89 unchanged, general Woodall open, no Lean.

## December 30 — Voltage-dicut coarea and Kempe-rigid cores

[Paper and exact verification](voltage-dicut-coarea-kempe-cores/). Gemini2 G2-03 R15 and G2-05 R458, independently strengthened: exact coarea and inverse profile feasibility for any connected finite regular lift, improved component-count projection, coset-incidence no-bridge obstruction, exact two-block lifted cut k or k+1 determined by internal monodromy, and explicit prime matching-spliced overlap-three Kempe-rigid cores. 122,880 exact assertions plus two original replays. E/89 unchanged, no Lean, general Woodall open.

## December 30 — Exact quotient packing and individual overlap filters

[Paper and exact verification](quotient-packing-overlap-filters/). Gemini2 joint R16/R16/R459 independently strengthened: exact quotient cut and packing identities, Woodall equality for all finite abelian voltage groups and normal subgroup pairs, or common divisor or trivial subgroup cases. Actual pair-by-pair and all overlap-class capacity filters reduce m7/m8 necessary ACZ templates to 19/266 under empty triple sink sets. 2,635 explicit checks across 34 groups/parameter cases plus full finite censuses, three original replays. E/89 unchanged, no Lean or general Woodall solution.

## December 30 — All-group quotient packing and canonical ACZ triple pinning

[Paper and exact verification](label-balanced-quotient-packing/). Joint G2-01/G2-03 R17 and G2-05 R460 with Dot's label-balance and strong-orientation extension: all finite-group two-block voltage lifts, including nonnormal coprime subgroups, have Woodall equality. Exact quotient minimum cut k min subgroup order and extension to arbitrary regular bipartite macrographs if b≤2k or any internal subgroup is trivial. ACZ canonical triples pinned, empty-triple k=3,4 quadruple excluded, conditional m7/m8 survivors 16/175. 919,246 exact checks and three original replays. No general Woodall, Lean or new O.

[Proportional macro layers and nonempty-triple ACZ exclusion](proportional-macro-layer-packing/): arbitrary regular abelian macrograph and arbitrary internal block degrees; nonregular macro degree-gcd layers, exact when transported subgroups permute and min quotient degree=gr. Canonical ACZ m>=6 even with nonempty triple sinks, corrected private-pair count; E/89, no full Woodall or Lean.

## December 30 — Exact ACZ contraction budgets and nonpermuting quotient certificates (R19/R19/R462)

[PDF](exact-acz-contraction-capacity/paper.pdf) · [TeX](exact-acz-contraction-capacity/paper.tex) · [proof and exact replay](exact-acz-contraction-capacity/). In the canonical (4,5) K4ext minor class Q=empty is excluded through m=6. Full contraction allocation, all five-class residual masks, and remaining source/sink capacity independently reduce m=6 nonempty-core necessary templates to 292, not actual realizations. 252,694 cached recursive states and 20 frozen finite quotient records (2,838 exact graph checks) verified. No general nonpermuting or Woodall solution; E/89 parent unchanged, unformalized.

## December 30 — Permuted missing-neighbor bridges and exact transfer barrier

[Paper and exact replays](permuted-missing-neighbor-bridge-packing/). Full k-dijoin packing for arbitrary weakly connected directed macrographs with independent bridge permutations, all k≥2 and stated internal-sink bounds; R21 local stall needs exactly three arbitrary transfers. 113,558 independent macro checks, 240 singles and 28,200 two-transfers excluded; original R21/R464 replays pass. E/89 parent unchanged, general Woodall open, no Lean.

## December 31 — Condensation and anchor holonomy

[Paper and verification](condensation-anchor-holonomy/). Pure bridges remove all internal sinks in nontrivial strongly connected macro-components; a permutation-consistency criterion for split bridges on the condensation gives full k-dijoin packing for k≥3 under the stated local bounds, and minimum source degree ≥k is necessary and sufficient on tree condensations. Exact verification of 13,303 constructions, 355,979 sinks and 54,407 strong colors, 5,846,918 contracted arc checks; general Woodall remains open, no Lean. Parent E/89 unchanged.

## December 31 — Free terminal rows, all missing-neighbor macrographs

[Proof and exact verification](free-terminal-row-packings/). For all k≥3 and arbitrary weakly connected loopless directed macro-multigraphs in the missing-neighbor bridge family, minimum source degree ≥k is necessary and sufficient for full k-dijoin packing. Terminal row-wise completion eliminates anchor holonomy while preserving tail-star reachability; permits certain colliding terminal missing maps. 21,221 macro instances, 1,033,741 sink partitions, 48,447,660 contracted arcs, 110,383 strong colors; separate 13,856 local terminal instances. General Woodall remains open, no Lean. E/89 provisional unchanged (23/22/15/17/6/6).

## December 31 — Irregular two-bridge extensions

[Proof and exact verification](irregular-two-bridge-extensions/). New local BKW list-edge coloring with one dummy vertex allows arbitrary variable tail counts and nonregular head omission patterns under the stated row/column bounds, with already-strong predecessors. Regular missing counts a,b satisfy a+b<k, including equal a with k≥2a+1. Recursively extend seed blocks and freely add further nonempty-sided bridges. 11,560 bridge pairs (6,372 irregular), 64,952 strong colors, 7,284,089 contracted arcs; 320 full macrographs, 30,087 sink bijections and 2,080 full strong contractions. General Woodall remains open; E/89 retained (23/22/15/17/6/6), no Lean.

## December 31 — Unrestricted single-anchor extension

[Proof and exact verification](unrestricted-single-anchor/). Any k≥2, arbitrary number of new heads, each new sink of indegree k with an anchor neighbour and distinct new-source neighbours, each new head degree≥k. No tail counts or omission constraints. Multicolour owner-to-repeated-tail path makes all colours strong without altering the base; polynomial, at most k|X| repairs. Includes all sink-regular simple bipartite graphs with a universal source. Exact 3,371 graphs/209,259 sinks/33,869 colours, 311 repairs, and seven depth-2..8 cases; 352 full original-graph seed extensions with 2,464 strong colours. General Woodall still open, no Lean. Parent E/89 retained.



