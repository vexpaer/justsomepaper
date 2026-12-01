# justsomepaper

Research manuscripts and reproducible formal proof artifacts by Vexpaer & many AI.

This collection focuses on AI-assisted mathematical discovery, Lean 4 formalization, and reproducible research in combinatorics, number theory, dynamical systems, graph theory, and mathematical physics.

**51 research paper directories · [10 formalization directories](formalizations/) · [Versioned releases](https://github.com/vexpaer/justsomepaper/releases)**

[Priority and prior work](PRIORITY.md) · [Published Zenodo records](ZENODO.md)

## Original research

### OEIS conjectures

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [A369425](papers/oeis-a369425/) | Kurkov's convolution identity and general threshold theorem | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a369425-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a369425-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a369425-lean.yml) |
| [A375948](papers/oeis-a375948/) | Coupled binomial recurrences, a general parameter family, and algebraic EGFs | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a375948-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml) |
| [A376586](papers/oeis-a376586/) | Five conjectures via a master bivariate generating function, including column rationality and a recurrence threshold | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a376586-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a376586-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a376586-lean.yml) |
| [A380179](papers/oeis-a380179/) | Exact r-Stirling decomposition of Kurkov's row-sum conjecture | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a380179-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a380179-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a380179-lean.yml) |
| [A386970](papers/oeis-a386970/) | Exact Langton's ant period `96n + 16` on the `(3n + 1) × 3` torus for `n ≥ 2`, under both turn conventions | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a386970-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a386970-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a386970-lean.yml) |
| [A394676 / forbidden-sum complementary sequences](papers/forbidden-sum-complementary/) | Trapezoidal-wave characterization, sharp envelope bounds, and exact stable blocks for all m ≥ 3; resolution of A394676 Conjectures 1-2 | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/forbidden-sum-complementary-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/forbidden-sum-complementary-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/forbidden-sum-complementary-lean.yml) |
| [A395454 / A395452](papers/oeis-a395454/) | Alexandersson's differential recurrence and a unified parameterized extension for transformed second-order Eulerian polynomials | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a395454-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395454-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395454-lean.yml) |
| [A395523](papers/oeis-a395523/) | Exact eventual period `a(d·5^e) = 4·5^(e−1)` for divisors `d` of 24 and `e ≥ 1`, on natural and bilateral integer domains | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a395523-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395523-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395523-lean.yml) |

### Dynamical systems

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [Langton's ant on the 3 × n torus](papers/langton-torus-3xn/) | Exact minimal period and first all-white return `6n+4` for every `n ≥ 2`, under both turn conventions | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/langton-torus-3xn-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/langton-torus-3xn-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/langton-torus-3xn-lean.yml) |
| [Real dynamics in Hida's additive Euclid](papers/additive-euclid-real/) | Affine characterization, measure-zero/density dichotomy, and sequence realizability for the terminating set in Hida's additive variant of Euclid on real positions | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/additive-euclid-real-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/additive-euclid-real-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/additive-euclid-real-lean.yml) |

### Mathematical physics

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [Barry–Kevrekidis collinear vortex equilibria](papers/barry-kevrekidis-collinear-vortices/) | Claimed all-N existence, uniqueness and reflection symmetry (Conjecture 4.5); Conjecture 4.6 partial only | [v1.0.0 (CI publication)](https://github.com/vexpaer/justsomepaper/releases/tag/barry-kevrekidis-collinear-vortices-v1.0.0) | [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/barry-kevrekidis-collinear-vortices-lean.yml) — algebraic core only; actual real analytic proof incomplete |
| [F19 — Phase-invariant Wigner–Husimi inequality](papers/f19/) | Sharp inequality for arbitrary countable phase-invariant single-mode mixtures; general F19 remains open | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/f19-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml) — explicit planar series inequality; operator identification remains in the manuscript |
| [O13 — Entanglement-depth speed frontier for complete quantum battery charging](papers/o13-battery-entanglement-depth/) | First publicly checkable self-contained proof and Lean 4 formalization of official O13 | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/o13-battery-entanglement-depth-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/o13-battery-entanglement-depth-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/o13-battery-entanglement-depth-lean.yml) |
| [A37 — Geometric Carleman convergence in the Siegel domain](papers/a37-carleman-siegel-convergence/) | Claimed complete proof of general coupled Siegel convergence, with a dimension-free geometric bound and logarithmic truncation order | [v2.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/a37-carleman-siegel-convergence-v2.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/a37-carleman-siegel-convergence-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/a37-carleman-siegel-convergence-lean.yml) — [126 theorem axiom checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/46240335601); original-coordinate error, uniform convergence, logarithmic order, and canonical supremum limit; catalogue badge pending |
| [E29 — Uniform improvements on the multiqubit magic purity threshold](papers/e29-magic-purity-threshold/) | Unified-constant improvement $a_{\mathrm{new}}>0.484618$ ($Q_{2^n}<2.063479$, $Q_8\le 2.014999$, $L_{2^n}<\sqrt{2}$); official exact threshold remains open | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/e29-magic-purity-threshold-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/e29-magic-purity-threshold-lean.yml) — abstract coupled recurrence, certificates, and tail induction checked; actual $\Lambda_n$ / `CoupledSystem` instantiation is not formalized |
| [E27 — Strict reduction of the universal constant in nonlocal stabilizer entropy](papers/e27-nonlocal-magic-constant/) | Unconditional eighth-root subadditivity $G(A+B)^{1/8}\le G(A)^{1/8}+G(B)^{1/8}$; flat Schmidt spectra $c_1\le\log_2(65536/4209)\approx 3.960738$; all bipartite pure states $c_1\le\log_2(16-2^{-48})<4$, strictly reducing Sierant's universal constant $4$; full E27 conjecture $c_1=0$ remains open | [v2.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/e27-nonlocal-magic-constant-v2.1.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/e27-nonlocal-magic-constant-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/e27-nonlocal-magic-constant-lean.yml) — Theorem 1 unconditional; Theorems 2–3 conditional on explicit hypotheses `SierantStaircaseOptimality`, `SierantMonotonicity`, `SierantShellChannelIdentity` |
| [A41 — Quadratic lower bound for permutation-invariant qubit codes](papers/a41-pi-quadratic-lower-bound/) | Manuscript claims $n_{\min}(d)\ge 3d^2/8$ for all $d\ge2$; quadratic-growth sub-target, full exact-length conjecture remains open | [v1.1 manuscript and source](papers/a41-pi-quadratic-lower-bound/) | [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/a41-pi-quadratic-lower-bound-lean.yml) — character identities unconditional; main bounds conditional on `SU2MacWilliamsFeasible`, Singleton bound and `CPTwirlingNonneg`; independent Lean replay pending |
| [Yanagi's density-matrix trace inequality conjecture](papers/yanagi-trace-inequality-conjecture/) | Explicit $3\times 3$ and all-$n\ge 3$ counterexamples disproving the conjecture, an $n=2$ exact identity with equality iff $[A,B]=0$, and an $\Omega(\log n)$ lower bound showing no dimension-free constant exists | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/yanagi-trace-inequality-conjecture-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/yanagi-trace-inequality-conjecture-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/yanagi-trace-inequality-conjecture-lean.yml) — partial formalization of the 2D scalar identity, 3D spectral calculations, and selected Theorem 3 lemmas; not a Lean verification of the full operator-trace theorems |

| [E28 — Exponent-dichotomy refutation of the Liu–Low–Yin maximal SRE formula](papers/e28-liu-low-yin-sre-disproof/) | Minimax-exponent dichotomy disproves the Liu–Low–Yin formula $\max_\psi M_\alpha=L_{n,\alpha}$ for every odd $n\ge 5$ as a universal statement; official E28 exact maximum for $n\ge 4$ and the qudit variant remain open | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/e28-liu-low-yin-sre-disproof-v1.0.0) | [Lean CI passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652042247) — four declarations compile and pass axiom audit; abstract minimax bridge remains conditional, and the odd-$n$ arithmetic obstruction is prior |

### Graph theory

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [Chartrand–Hallas–Zhang tree proper mean index](papers/tree-proper-mean-index/) | Proof of Hallas–Zhang 2020 Conjecture 1.2: every tree $T$ of order $n\ge 3$ has $\mu(T)\in\{3,4\}$; moreover every such tree admits a proper mean coloring with edge colors in $\{1,2,3,4,5\}$ and $\mu(c)\le 4$ | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/tree-proper-mean-index-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/tree-proper-mean-index-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/tree-proper-mean-index-lean.yml) — [latest build and four axiom checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652125156) |
| [Ghalavand–Ashrafi–Dimitrov (2023) IAG irregularity](papers/ghalavand-ashrafi-dimitrov-2023-iag-irregularity-disproof/) | Complete disproof of Conjecture 1 and the general $r\ge 0$ strengthening: pineapple graphs $P(n,8)$ beat the star $S_n$ for every $n\ge 15$, with explicit 15-vertex witnesses $P(15,8)$ and $P(15,7)$ | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/ghalavand-ashrafi-dimitrov-2023-iag-irregularity-disproof-v1.0.0) | [Lean CI configured; build currently fails on unresolved proof obligations](https://github.com/vexpaer/justsomepaper/actions/workflows/ghalavand-ashrafi-dimitrov-2023-iag-irregularity-disproof-lean.yml) |
| [You–Shen (2013) Conjecture 5.3 on sign pattern bases](papers/you-shen-2013-conjecture-5-3-disproof/) | Complete disproof of $\exp_2(D)=b(D)$ for every primitive digraph: on the directed $n$-cycle with loops $D_n$, $b(D_n)=n+1$ for odd $n\ge 3$ and $b(D_n)=n$ for even $n\ge 4$, so $b(D_n)>\exp_2(D_n)$ for every odd $n$ | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/you-shen-2013-conjecture-5-3-disproof-v1.0.0) | [Lean CI configured; build currently fails on unresolved proof obligations](https://github.com/vexpaer/justsomepaper/actions/workflows/you-shen-2013-conjecture-5-3-disproof-lean.yml) |
| [f-exclusive K₁,₂ extremal bounds](papers/edge-mappings-p3/) | Refutation of Caro–Patkós–Tuza–Vizer Proposition 21, and the sharp bound `s(n,K₁,₂) ≤ p(n,K₁,₂) ≤ 2n` with the K₅ extremal characterization | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/edge-mappings-p3-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/edge-mappings-p3-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/edge-mappings-p3-lean.yml) |
| [Unconditional Linear-Edge Perfectly Pebblable Graphs](papers/sparse-perfect-pebbling/) | Unconditional existence of linear-edge perfectly pebblable graphs; the family `K₁ ∨ Cₖ²` with `\|E\| = 3\|V\| − 3`; an unconditional universal-hub path-cover criterion and unconditional block-wheel result | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sparse-perfect-pebbling-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/sparse-perfect-pebbling-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/sparse-perfect-pebbling-lean.yml) |
| [Samuel–Joseph upper domatic conjecture disproof](papers/samuel-joseph-upper-domatic/) | Eight-vertex 5-regular induced-$K_{2,2,2}$-free counterexample; infinite family with exact deficit $r$ | — | [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/samuel-joseph-upper-domatic-lean.yml) — [3 main theorem axiom audits passed](https://github.com/vexpaer/justsomepaper/actions/runs/46617885101); minimality and connectivity not formalized |

### Discrete optimization

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [Capacity-c Bridge and Torch](papers/bridge-torch-capacity/) | Universal dual lower bound and period-2c block reduction for c ≥ 3; exact closed forms and recurrences for capacities 3–8 | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/bridge-torch-capacity-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/bridge-torch-capacity-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/bridge-torch-capacity-lean.yml) |

### Combinatorics

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [Alanazi et al. Conjecture 10.3 (Part 2)](papers/alanazi-parity-partitions-conjecture-10-3-part2/) | Sharp BW parity-separated partition inequality: $p_{ou}^{ed}(n)>2p_{ed}^{ou}(n)$ for $n=23$ and every $n\ge25$ | [v1.0.0 (CI publication)](https://github.com/vexpaer/justsomepaper/releases/tag/alanazi-parity-partitions-conjecture-10-3-part2-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/alanazi-parity-partitions-conjecture-10-3-part2-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/alanazi-parity-partitions-conjecture-10-3-part2-lean.yml) |
| [Brualdi–Cao–Goldwasser permutation forcing Conjecture 3.1](papers/brualdi-cao-goldwasser-permutation-forcing-disproof/) | Complete disproof for every $5\le k\le n-2$: the explicit fully indecomposable $12\cdots k$-permutation forcing family $M(n,k)$ has $Z(n,k)=g(n,k)-\lfloor(k-3)/2\rfloor<g(n,k)$ zeros; for $k=5$ it attains $f(n,5)$ | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/brualdi-cao-goldwasser-permutation-forcing-disproof-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/brualdi-cao-goldwasser-permutation-forcing-disproof-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/brualdi-cao-goldwasser-permutation-forcing-disproof-lean.yml) |
| [Complete graphs maximize modularity edit distance](papers/modularity-edit-distance/) | Affirmative resolution of McDiarmid–Skerman Question 4 for all n ≥ 4; stronger pure-deletion bound for n ≥ 5 with no isolated vertices and at most one leaf; balanced-cut double counting | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/modularity-edit-distance-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/modularity-edit-distance-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/modularity-edit-distance-lean.yml) — [12 theorem axiom checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/46276098841) |
| [Production matrix characterization of Sprugnoli arrays](papers/sprugnoli-production-matrix/) | Affirmative resolution of Barry's Conjecture 38: a two-striped production matrix with $A(x)+B(x)$ even is a Sprugnoli matrix, over any integral domain | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sprugnoli-production-matrix-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/sprugnoli-production-matrix-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/sprugnoli-production-matrix-lean.yml) |
| [Enumerative chromatic choosability](papers/enumerative-chromatic-choosability/) | Affirmative resolution of Allred–Mudrock Question 9 for every chromatic number $k\ge 2$, with the exact list-coloring deficit $k!-2(k-2)!$ on $G_k=K_{3,3,2,\dots,2}$ for all $k\ge 3$ | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/enumerative-chromatic-choosability-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/enumerative-chromatic-choosability-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/enumerative-chromatic-choosability-lean.yml) |
| [Maximal hyperplane stability](papers/maximal-hyperplane-stability/) | Complete resolution of Question 12 for maximal hyperplane covers of the hypercube; unconditional $1-\frac{3}{2n}$ bound with at least three non-integral coefficients | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/maximal-hyperplane-stability-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/maximal-hyperplane-stability-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/maximal-hyperplane-stability-lean.yml) |
| [Metallic-mean Beatty minimality](papers/metallic-beatty-minimality/) | Least first occurrence $Q_{4v-5}(c)$ in metallic-mean Beatty arrays, plus a sharp logarithmic upper bound | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/metallic-beatty-minimality-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/metallic-beatty-minimality-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/metallic-beatty-minimality-lean.yml) |
| [Higher-order Fibonacci walk parities and discriminant-scaled self-convolutions](papers/higher-order-fib-convolutions/) | All-order walk-parity difference and bijection; discriminant Bézout identity and reduced denominator results | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/higher-order-fib-convolutions-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/higher-order-fib-convolutions-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/higher-order-fib-convolutions-lean.yml) |
| [Odd-power displacement sums](papers/odd-power-perm-max/) | Global optimality of shift-and-reverse permutations for odd-power displacement sums (Pain, INTEGERS 26 #A125), with exact $q=3$ and $q=5$ closed forms | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/odd-power-perm-max-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/odd-power-perm-max-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/odd-power-perm-max-lean.yml) |
| [Flatten P-position enumeration](papers/flatten-ppositions/) | Exact counts for all and fixed-part-count P-positions; fixed-$k$ limits $L_k=c_{k+1}^{k-1}$, super-exponential decay, and global $O(1/n)$ density bound | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/flatten-ppositions-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/flatten-ppositions-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/flatten-ppositions-lean.yml) |

| [Full character spectra of projective systems](papers/rfcs-projective-systems/) | Complete resolution of Li–Li–Luo Conjecture 1 / Problem 5.1 (arXiv:2610.42006v1, 2026-10-30); sharp boosted covering bound over arbitrary fields | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/rfcs-projective-systems-v1.0.0) | [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/november-30-research-lean.yml) — five main theorems; [independent Lean replay and axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/46440250286/job/141923028602) |

### Number theory

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [Off-line Artin holomorphy, CM-core rigidity, and $\mathrm{PSL}_2(\mathbb{F}_q)$ zero multiplicities](papers/erh-off-line-artin-monomial-cones/) | CM-core meromorphic rigidity for non-CM Dedekind zeta functions, quotients, and Hecke $L$-functions; unconditional off-line Artin holomorphy for $S_5$, $S_5\times A$, and $8/11$ of $S_6$; strict monomial $L^2$-bound with $\mathcal{C}_{\mathrm{cyc}}^+$ counterexample; complete CFSG-free characteristic trichotomy for $\mathrm{PSL}_2(\mathbb{F}_q)$ and universal degree-$4$ minimal Heilbronn characters $\Theta_p$ ($p \ge 11$) | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/erh-off-line-artin-monomial-cones-v1.0.0) | — (pure mathematical proof; standalone Python verification and 9-point audit) |
| [Linear-algebraic obstructions, Hadamard–inertia defects, and two-cutoff reductions for non-CM ERH](papers/erh-non-cm-obstructions-reductions/) | Unitary-frame and non-unitary $M$-monomial $1$-cocycle Frobenius rigidity (CM factorization); exact signature classification of all involution-compatible trace forms $q_{\sigma,\beta}$, Sylvester inertia obstruction, and Three-Way Complexification Trap; sharp $\tfrac{1}{2}\log 2$ Fischer–Hadamard defect bound (sharp over $K$) vs. zero-defect rational complexified frames; Schur–Deligne criticality dichotomy, two-cutoff bypass of $\gamma_K$, and exact algebraic Ramanujan–Lucas Maass–Shimura audit of $f_{23}$ (summable $2/(p^2-1)$ supersingular slope); unconditional $\gamma_K$-free two-cutoff analytic reduction for arbitrary non-CM number fields & mixed-signature $S_3$/$D_4$ specializations. Does not prove unconditional non-CM ERH | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/erh-non-cm-obstructions-reductions-v1.0.0) | — (pure mathematical proof; standalone Python verification and 9-point audit) |
| [CM-coset collapse, signature-squaring, and unconditional zero-exclusion for non-CM number fields](papers/erh-non-cm-coset-collapse-zero-exclusion/) | Master CM-coset collapse zero-density theorem on $(\frac{3}{4},1]$; unconditional $100\%$ zero-exclusion for non-CM mixed-signature extensions $\mathcal{K}(k,\mathbf{s};X)$ across the entire unresolved strip $(\frac{1}{2},\theta_G]$ ($2\times$ sharper in $X$ than DH on $(\frac{3}{4},1]$, Goldmakher–Louvel on $(\frac{1}{2},\frac{3}{4}]$); arbitrary degree-$m$ non-CM Dirichlet twists ($m\le 15$ penetrating $\theta_G$, $m_{\mathrm{eff}}=2,3$ for $\mathrm{GL}_2$/$A_4$/$S_4$) and explicit non-CM $D_4$ family $K_d=\mathbb{Q}((2d^2)^{1/4})$ via Alpöge–Claude alone; sub-DH $t$-aspect bound $T^{\frac{4(1-\sigma)}{4\sigma-1}+\varepsilon}$ throughout $(\frac{3}{4},\theta_G]$ for fixed non-CM $S_3$/$D_4$ fields ($K_{23}$, $K_1$) and arbitrary-level $\mathrm{GL}_2$ cusp forms (beating Cossaboom and DH); almost-all PIT to $D_K^{\frac{12}{d}-\varepsilon}$ and least degree-$1$ split prime ideal $(\log D_K)^{2+\eta}$. Does not prove full ERH for an individual non-CM field | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/erh-non-cm-coset-collapse-zero-exclusion-v1.0.0) | — (pure mathematical proof; standalone Python verification and 9-point audit) |

## November 30 research imports

All four imported projects passed the [independent Lean replay and selected-declaration axiom audit](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175) on 2026-11-30. See [PRIORITY.md](PRIORITY.md) for priority and [the project directories](papers/) for formal proof coverage.

| Paper | Scope | Verification |
| --- | --- | --- |
| [E24 — 158-qubit LC₃/LC₂ separation](papers/e24-lc3-graph-states/) | Claimed improved upper bound c(3) ≤ 158; exact value open | [Lean CI + axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550321); Python 6/6 |
| [M17 — Amoeba upper bound](papers/m17-amoeba-upper-bound/) | Upper bound and restricted convergence; general M17 open | [Lean CI + axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849549915); four finite-dimensional lemmas |
| [Erdős #1110](papers/erdos-1110/) | Partial parameter classification and nonrepresentability results | [Lean CI + axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550405); three selected theorems |
| [OEIS A382837 — Constellations](papers/oeis-a382837-constellations/) | Strengthened finite-constellation results; earlier original conjecture proof credited | [Lean CI + axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550648); main constellation and gap theorems |

## Formalizations

Previously established mathematical results with independently developed Lean 4 proof artifacts. See the [formalizations index](formalizations/README.md) for attribution and build instructions, and [PRIORITY.md](PRIORITY.md) for mathematical and Lean priority.

| Formalization | Verification |
| --- | --- |
| [A379458](formalizations/oeis-a379458/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [A371798](formalizations/oeis-a371798/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [A383410](formalizations/oeis-a383410/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [F12 — Reversible correlating dynamics](formalizations/f12-reversible-correlating/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [Lucky Spots in Parking Functions](formalizations/lucky-spots-parking-functions/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/lucky-spots-parking-functions-lean.yml) — replay pending |
| [Mizzi unstable asymmetric graph cycles](formalizations/mizzi-unstable-asymmetric-graph-cycles/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mizzi-unstable-asymmetric-graph-cycles-lean.yml) · [release](https://github.com/vexpaer/justsomepaper/releases/tag/mizzi-unstable-asymmetric-graph-cycles-v1.0.0) |
| [Rivera kth-roots parity (Conjecture 1.4)](formalizations/rivera-kth-roots-parity/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/rivera-kth-roots-parity-lean.yml) · [release](https://github.com/vexpaer/justsomepaper/releases/tag/rivera-kth-roots-parity-v1.0.0) |
| [A326602](formalizations/oeis-a326602/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a326602-lean.yml) · [existing release](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a326602-v1.0.0) |
| [TxGraffiti Conjecture 1](formalizations/txgraffiti-conjecture-1/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml) · [existing release](https://github.com/vexpaer/justsomepaper/releases/tag/txgraffiti-conjecture-1-v1.0.0) |

| [Bartier et al. Question 4.1 — deterministic zombies](formalizations/bartier-deterministic-zombies-pendant/) | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/bartier-deterministic-zombies-pendant-lean.yml) · [v1.0.0 (CI publication)](https://github.com/vexpaer/justsomepaper/releases/tag/bartier-deterministic-zombies-pendant-v1.0.0) |

## Verification and research status

- **Lean CI:** a linked workflow allows readers to inspect actual build and axiom-audit results and their associated commits. A passing build covers the formal statements checked by that workflow.
- **Reported build:** verification is described in the supplied artifacts, but a pinned replay in this collection has not yet been confirmed.
- **Priority and prior work:** maintained in [PRIORITY.md](PRIORITY.md), separately from build status.
- Mathematical proof scope, formalization scope, prior work, and AI assistance are documented in the paper-specific files. A Lean build or GitHub release does not by itself establish novelty, peer review, or journal acceptance.

See the [GitHub Actions dashboard](https://github.com/vexpaer/justsomepaper/actions) for live verification status and [all releases](https://github.com/vexpaer/justsomepaper/releases) for versioned archives.

### Scoped extensions and quantitative improvements

| Paper | Main result | Release | Lean verification |
| --- | --- | --- | --- |
| [N21 — Subspace POVM steering bounds](papers/n21-povm-subspace-bounds/) | Analytic isotropic lower bound 8275/23328 > 0.35 and Werner bound 7/16 for qutrits; exact threshold open | — | [Scoped Lean job passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658842762) — algebraic certificates only; full steering model not formalized |
| [q-commutator — parameter-uniform counterexamples](papers/q-commutator-parameter-counterexamples/) | All real q != 0,1 in n>=3; all negative q; both-traceless sufficient dimension | — | [Scoped Lean job fails](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658841980) — matrix-level draft has unresolved proof obligations |
| [Coronel–Huancas power-exponential boundary obstruction](papers/power-exponential-boundary-obstruction/) | Conjecture 3.3 fails for r > e log(n/(n-1)); Theorem 1.4 fails for n>=4 | — | [Scoped Lean job fails](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658842602) — real-power and witness proofs unresolved |
| [Gamma-ratio boundary convexity](papers/gamma-ratio-boundary-convexity/) | Failure of concavity even under growth exponent 0<=alpha<=1 | — | [Scoped Lean job passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658842691) — earlier polynomial-family results only; new boundary theorem not formalized |
| [M14 — equality in the (4,3) refined BMV inequality](papers/m14-43-equality/) | Commutation is necessary and sufficient for equality in the all-dimensional (4,3) trace-power inequality | — | [Scoped Lean job passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658842594) — polynomial identities only; matrix equality characterization not formalized |
| [Powers of two tiles — exponential counting lower bound](papers/powers-of-two-tiles-counting/) | Explicit all-n bound tau(P_n)^12 >= 6^(n+1) | — | [Scoped Lean job passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658843087) — exponential counting lower bound and construction audited |
| [Erdős #879 — uniform elementary bound](papers/erdos-879-uniform-elementary-bound/) | Every member of every maximizing admissible set has at most 14 distinct prime factors for all n | — | [Scoped Lean job passed](https://github.com/vexpaer/justsomepaper/actions/runs/46652142840/job/142658842954) — uniform elementary bound audited; eventual ≤3 reduction remains conditional |

## Ongoing research

- [F19 general pure-state research and historical snapshots](research/f19/): unfinished; excluded from the paper-specific release archive.
- [F19 non-diagonal operator-bridge (v4.1)](research/f19/non-diagonal-operator-bridge/): sharp constant-one local advance for two non-diagonal infinite families, with Lean 4 formalization. Not a solution of general F19; the frozen phase-invariant baseline remains in [papers/f19](papers/f19/).

## Organization

```
papers/
  <paper-id>/
    README.md
    paper/                  # manuscript PDF and TeX, where organized separately
    FormalConjectures/      # or a standalone Lean project
    scripts/                # reproduction scripts, where available
    CITATION.cff            # where available
    .zenodo.json            # where available
    LICENSE                 # paper-specific terms, where provided
formalizations/
  <formalization-id>/       # previously established mathematics; separate Lean contribution
    README.md
    <Lean source files>
research/
  <paper-id>/
.github/workflows/
```

The original research section includes provisional and partial results with their scope marked; detailed priority assessments are maintained in [PRIORITY.md](PRIORITY.md). Formalization-only contributions are indexed separately; existing release tags remain unchanged after migration.

Directory layouts vary across imported artifacts. Each paper's README is the entry point for its mathematical statement, source files, attribution and reproduction instructions.

## Releases and citation

Use paper-specific tags, for example `oeis-a395523-v1.0.0`. Paper release assets contain the manuscript and proof bundle; a standalone TeX attachment is provided where available. GitHub-generated source archives contain the entire tagged repository, so use the attached paper-specific archive for reproducibility and citation.

[ZENODO.md](ZENODO.md) lists only published Zenodo records, with version DOIs and the associated archived versions, which may differ from GitHub releases. See [PUBLICATION.md](PUBLICATION.md) for the separate DOI workflow. Paper-specific metadata belongs inside each paper directory rather than a single root `.zenodo.json`. Existing published DOI records should be updated through their own Zenodo version history, not replaced by a repository-wide record.

## Attribution and licenses

Prior mathematical results are credited in the corresponding paper documentation. This collection uses generative AI in research, proof development, formalization, and manuscript preparation; paper-specific disclosures describe the scope where documented.

Licenses are specified per paper and artifact. Third-party dependencies retain their respective licenses.
