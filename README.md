# justsomepaper

Research manuscripts and reproducible formal proof artifacts by Vexpaer & many AI.

This collection focuses on AI-assisted mathematical discovery, Lean 4 formalization, and reproducible research in combinatorics, number theory, dynamical systems, graph theory, and mathematical physics.

**27 research paper directories · [6 formalization directories](formalizations/) · [Versioned releases](https://github.com/vexpaer/justsomepaper/releases)**

## Original research

### OEIS conjectures

| Paper | Main result | Priority | Release | Lean verification |
| --- | --- | --- | --- | --- |
| [A369425](papers/oeis-a369425/) | Kurkov's convolution identity and general threshold theorem | Provisional | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a369425-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a369425-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a369425-lean.yml) |
| [A375948](papers/oeis-a375948/) | Coupled binomial recurrences, a general parameter family, and algebraic EGFs | No global priority claimed | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a375948-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml) |
| [A376586](papers/oeis-a376586/) | Five conjectures via a master bivariate generating function, including column rationality and a recurrence threshold | Provisional; prior Fibonacci-column triage recorded | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a376586-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a376586-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a376586-lean.yml) |
| [A380179](papers/oeis-a380179/) | Exact r-Stirling decomposition of Kurkov's row-sum conjecture | Provisional; Broder r-Stirling, Mező r-Bell, and the A108087 r-Bell summation credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a380179-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a380179-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a380179-lean.yml) |
| [A386970](papers/oeis-a386970/) | Exact Langton's ant period `96n + 16` on the `(3n + 1) × 3` torus for `n ≥ 2`, under both turn conventions | Not established | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a386970-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a386970-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a386970-lean.yml) |
| [A394676 / forbidden-sum complementary sequences](papers/forbidden-sum-complementary/) | Trapezoidal-wave characterization, sharp envelope bounds, and exact stable blocks for all m ≥ 3; resolution of A394676 Conjectures 1-2 | Provisional; EulerSolve m=3 / A394576 and Goyal's A394576 Conjecture 1 Lean formalization credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/forbidden-sum-complementary-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/forbidden-sum-complementary-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/forbidden-sum-complementary-lean.yml) |
| [A395454 / A395452](papers/oeis-a395454/) | Alexandersson's differential recurrence and a unified parameterized extension for transformed second-order Eulerian polynomials | Provisional; classical identities credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a395454-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395454-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395454-lean.yml) |
| [A395523](papers/oeis-a395523/) | Exact eventual period `a(d·5^e) = 4·5^(e−1)` for divisors `d` of 24 and `e ≥ 1`, on natural and bilateral integer domains | Provisional; known lower bound and base cases credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a395523-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395523-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a395523-lean.yml) |

### Dynamical systems

| Paper | Main result | Priority | Release | Lean verification |
| --- | --- | --- | --- | --- |
| [Langton's ant on the 3 × n torus](papers/langton-torus-3xn/) | Exact minimal period and first all-white return `6n+4` for every `n ≥ 2`, under both turn conventions | Provisional; formula discovery and finite-n numerics credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/langton-torus-3xn-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/langton-torus-3xn-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/langton-torus-3xn-lean.yml) |
| [Real dynamics in Hida's additive Euclid](papers/additive-euclid-real/) | Affine characterization, measure-zero/density dichotomy, and sequence realizability for the terminating set in Hida's additive variant of Euclid on real positions | Provisional for these real-dynamics and sequence-realizability results; rational termination and weak monotonicity of associated sequences credited to Hida ([INTEGERS 26 (2026) #G5](https://math.colgate.edu/~integers/aag5/aag5.pdf)). Finite $X_n$ game-length and optimal-play questions are outside the scope of this paper | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/additive-euclid-real-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/additive-euclid-real-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/additive-euclid-real-lean.yml) |

### Mathematical physics

| Paper | Main result | Priority | Release | Lean verification |
| --- | --- | --- | --- | --- |
| [F19 — Phase-invariant Wigner–Husimi inequality](papers/f19/) | Sharp inequality for arbitrary countable phase-invariant single-mode mixtures; general F19 remains open | Partial result; general F19 remains open | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/f19-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml) — explicit planar series inequality; operator identification remains in the manuscript |
| [O13 — Entanglement-depth speed frontier for complete quantum battery charging](papers/o13-battery-entanglement-depth/) | First publicly checkable self-contained proof and Lean 4 formalization of official O13 | Provisional; exact staircase frontier and cluster-flip sharpness announced by Sun, Lu, and Jin (arXiv:2605.16935v1); original conjecture and three special cases due to Shi et al. (arXiv:2503.02667) | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/o13-battery-entanglement-depth-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/o13-battery-entanglement-depth-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/o13-battery-entanglement-depth-lean.yml) |
| [A37 — Geometric Carleman convergence in the Siegel domain](papers/a37-carleman-siegel-convergence/) | Claimed complete proof of general coupled Siegel convergence, with a dimension-free geometric bound and logarithmic truncation order | Provisional; Jennings et al. (Quantum 10, 2233, 2026; arXiv:2509.07155) Poincaré and Siegel special cases, and Boreale–Collodi finite-horizon bounds (arXiv:2606.24473v1), credited. [Official review requested](https://github.com/jpbruneton/open_quantum_problems/issues/35#issuecomment-7252703699) | [v2.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/a37-carleman-siegel-convergence-v2.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/a37-carleman-siegel-convergence-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/a37-carleman-siegel-convergence-lean.yml) — [126 theorem axiom checks passed](https://github.com/vexpaer/justsomepaper/actions/runs/46240335601); original-coordinate error, uniform convergence, logarithmic order, and canonical supremum limit; catalogue badge pending |
| [E29 — Uniform improvements on the multiqubit magic purity threshold](papers/e29-magic-purity-threshold/) | Unified-constant improvement $a_{\mathrm{new}}>0.484618$ ($Q_{2^n}<2.063479$, $Q_8\le 2.014999$, $L_{2^n}<\sqrt{2}$); official exact threshold remains open | Provisional; not a solution of official E29. Liu–Liu second-moment recursion and $a^*\approx 0.458327$ (arXiv:2609.03944v3), Zurel–Davis $L_4=(1+\sqrt{3})/2$ and $Q_4=2$ (arXiv:2602.22336), and the Triangle Criterion bound $p^*\le 1/(d-1/2)$ (Liu, Haug, Ye, Liu, and Roth, PRX Quantum 7, 033016, 2026) credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/e29-magic-purity-threshold-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/e29-magic-purity-threshold-lean.yml) — abstract coupled recurrence, certificates, and tail induction checked; actual $\Lambda_n$ / `CoupledSystem` instantiation is not formalized |
| [E27 — Strict reduction of the universal constant in nonlocal stabilizer entropy](papers/e27-nonlocal-magic-constant/) | Unconditional eighth-root subadditivity $G(A+B)^{1/8}\le G(A)^{1/8}+G(B)^{1/8}$; flat Schmidt spectra $c_1\le\log_2(65536/4209)\approx 3.960738$; all bipartite pure states $c_1\le\log_2(16-2^{-48})<4$, strictly reducing Sierant's universal constant $4$; full E27 conjecture $c_1=0$ remains open | Provisional; intermediate-target advance, not a solution of E27. Sierant (arXiv:2609.13106v2: Conjecture 1, staircase optimality, monotonicity, shell-channel identity, constant $4$), Qian–Wang (PRA 111, 052443, 2025), Torre–Franchini–Giampaolo (arXiv:2607.07808), Liu–Cui (arXiv:2609.01993), and Franchini–Giampaolo (arXiv:2608.02745) credited; AI-assisted research | [v2.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/e27-nonlocal-magic-constant-v2.1.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/e27-nonlocal-magic-constant-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/e27-nonlocal-magic-constant-lean.yml) — Theorem 1 unconditional; Theorems 2–3 conditional on explicit hypotheses `SierantStaircaseOptimality`, `SierantMonotonicity`, `SierantShellChannelIdentity` |
| [A41 — Unconditional quadratic lower bound for permutation-invariant qubit codes](papers/a41-pi-quadratic-lower-bound/) | \(n_{\min}(d)\ge(3/8)d^2\) for all \(d\ge 2\), and \(n_{\min}(d)\ge\lfloor 1.58(\lfloor(d-1)/2\rfloor+1)^2\rfloor\) for \(d\ge 5\) (\(\sim 0.395d^2\)); official A41 sub-goal 2 (\(n_{\min}\ge c\cdot d^2\)) settled; equivalently every single-logical-qubit PI code satisfies \(d=O(\sqrt{n})\); the exact formula \(\lceil(3d^2+1)/4\rceil\) and the construction family remain open | Provisional; Improved partial advance, not a solution of A41. Proof provisionally first; Lean first but only a conditional formalization (`SU2MacWilliamsFeasible`, quantum Singleton, `CPTwirlingNonneg`). Bond et al. (arXiv:2603.10981), Kubischta–Teixeira (arXiv:2604.16023), Giannisis Manes–Subramanian–Jiang (arXiv:2610.00561), and Teixeira (arXiv:2605.15372) credited. Yuxuan (Vincent) Zhang posted a public research record on 2026-11-10 asserting \(n_{\min}(5)=19\) (not externally reviewed, no Lean). AI-assisted research | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/a41-pi-quadratic-lower-bound-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/a41-pi-quadratic-lower-bound-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/a41-pi-quadratic-lower-bound-lean.yml) — main theorems conditional on `SU2MacWilliamsFeasible`, the quantum Singleton bound, and `CPTwirlingNonneg` |

### Graph theory

| Paper | Main result | Priority | Release | Lean verification |
| --- | --- | --- | --- | --- |
| [f-exclusive K₁,₂ extremal bounds](papers/edge-mappings-p3/) | Refutation of Caro–Patkós–Tuza–Vizer Proposition 21, and the sharp bound `s(n,K₁,₂) ≤ p(n,K₁,₂) ≤ 2n` with the K₅ extremal characterization | Provisional; definitions and original star bounds credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/edge-mappings-p3-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/edge-mappings-p3-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/edge-mappings-p3-lean.yml) |
| [Unconditional Linear-Edge Perfectly Pebblable Graphs](papers/sparse-perfect-pebbling/) | Unconditional existence of linear-edge perfectly pebblable graphs; the family `K₁ ∨ Cₖ²` with `\|E\| = 3\|V\| − 3`; an unconditional universal-hub path-cover criterion and unconditional block-wheel result | Provisional for these unconditional results; the pebbling framework, complete-graph result, ASH-based sparse existence, and ASH-based block-wheel result are credited to Csernák–Soukup ([2604.22341](https://arxiv.org/abs/2604.22341), [2610.09650](https://arxiv.org/abs/2610.09650), Theorems 6.9, 6.11, 6.13) | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sparse-perfect-pebbling-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/sparse-perfect-pebbling-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/sparse-perfect-pebbling-lean.yml) |

### Discrete optimization

| Paper | Main result | Priority | Release | Lean verification |
| --- | --- | --- | --- | --- |
| [Capacity-c Bridge and Torch](papers/bridge-torch-capacity/) | Universal dual lower bound and period-2c block reduction for c ≥ 3; exact closed forms and recurrences for capacities 3–8 | Provisional; Ern–Sayson capacity-three results and earlier algorithmic work credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/bridge-torch-capacity-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/bridge-torch-capacity-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/bridge-torch-capacity-lean.yml) |

### Combinatorics

| Paper | Main result | Priority | Release | Lean verification |
| --- | --- | --- | --- | --- |
| [Complete graphs maximize modularity edit distance](papers/modularity-edit-distance/) | Affirmative resolution of McDiarmid–Skerman Question 4 for all n ≥ 4; stronger pure-deletion bound for n ≥ 5 with no isolated vertices and at most one leaf; balanced-cut double counting | Provisional (mathematical proof and Lean formalization); [McDiarmid–Skerman](https://doi.org/10.37236/12644) Theorem 1, Proposition 2, Theorem 3, complete and complete multipartite zero modularity, Lemma 7 and the equation (1.2)/Lemma 13 update credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/modularity-edit-distance-v1.0.0) (CI-gated) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/modularity-edit-distance-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/modularity-edit-distance-lean.yml) — independent replay pending at ingestion |
| [Production matrix characterization of Sprugnoli arrays](papers/sprugnoli-production-matrix/) | Affirmative resolution of Barry's Conjecture 38: a two-striped production matrix with $A(x)+B(x)$ even is a Sprugnoli matrix, over any integral domain | Provisional for the sufficiency of Conjecture 38, the first-obstruction formula, the characteristic-free characterization, and the division-free inversion; Barry's definitions, the two-striped form, Proposition 35 (necessity over characteristic 0), and Example 37 / OEIS A055879 are credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sprugnoli-production-matrix-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/sprugnoli-production-matrix-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/sprugnoli-production-matrix-lean.yml) |
| [Enumerative chromatic choosability](papers/enumerative-chromatic-choosability/) | Affirmative resolution of Allred–Mudrock Question 9 for every chromatic number $k\ge 2$, with the exact list-coloring deficit $k!-2(k-2)!$ on $G_k=K_{3,3,2,\dots,2}$ for all $k\ge 3$ | Provisional for the complete $k\ge 4$ resolution and the exact $G_k$ count; the $k=2$ and $k=3$ existence results and Gravier–Maffray choosability are credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/enumerative-chromatic-choosability-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/enumerative-chromatic-choosability-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/enumerative-chromatic-choosability-lean.yml) |
| [Maximal hyperplane stability](papers/maximal-hyperplane-stability/) | Complete resolution of Question 12 for maximal hyperplane covers of the hypercube; unconditional $1-\frac{3}{2n}$ bound with at least three non-integral coefficients | Provisional; Clifton–Huang's LYM framework, Das et al.'s weight-one characterization and general $1/n$ gap, and the sharpness examples credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/maximal-hyperplane-stability-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/maximal-hyperplane-stability-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/maximal-hyperplane-stability-lean.yml) |
| [Metallic-mean Beatty minimality](papers/metallic-beatty-minimality/) | Least first occurrence $Q_{4v-5}(c)$ in metallic-mean Beatty arrays, plus a sharp logarithmic upper bound | Provisional for the full $c\ge 1$ theorem; Ashburn's $c=1$ Conjecture 15 (trureturing PR #14808, 2026-10-09) and Noppakaew–Kanwarunyu–Wanitchatchawan 2023 credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/metallic-beatty-minimality-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/metallic-beatty-minimality-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/metallic-beatty-minimality-lean.yml) |
| [Higher-order Fibonacci walk parities and discriminant-scaled self-convolutions](papers/higher-order-fib-convolutions/) | All-order walk-parity difference and bijection; discriminant Bézout identity and reduced denominator results | Provisional; Slavík's m=2 parity case and m=2–5 convolution formulas credited | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/higher-order-fib-convolutions-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/higher-order-fib-convolutions-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/higher-order-fib-convolutions-lean.yml) |
| [Odd-power displacement sums](papers/odd-power-perm-max/) | Global optimality of shift-and-reverse permutations for odd-power displacement sums (Pain, INTEGERS 26 #A125), with exact $q=3$ and $q=5$ closed forms | Provisional; definitions, candidate sum, and the $27/256$ asymptotic credited to Pain | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/odd-power-perm-max-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/odd-power-perm-max-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/odd-power-perm-max-lean.yml) |
| [Flatten P-position enumeration](papers/flatten-ppositions/) | Exact counts for all and fixed-part-count P-positions; fixed-$k$ limits $L_k=c_{k+1}^{k-1}$, super-exponential decay, and global $O(1/n)$ density bound | Provisional for Q1a–Q1e and their Lean formalization; Hida's P-position criterion (Theorem 1) and the $k=2$ limit (Corollary 2) are credited to Hida, *INTEGERS* 26 (2026) #G6 | [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/flatten-ppositions-v1.0.0) | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/flatten-ppositions-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/flatten-ppositions-lean.yml) |

## Formalizations

Previously established mathematical results with independently developed Lean 4 proof artifacts. See the [formalizations index](formalizations/README.md) for attribution, build instructions, and priority status.

| Formalization | Mathematical priority | Lean priority | Verification |
| --- | --- | --- | --- |
| [A379458](formalizations/oeis-a379458/) | Prior mathematical result | Provisional candidate | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [A371798](formalizations/oeis-a371798/) | Prior mathematical result | Provisional candidate | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [A383410](formalizations/oeis-a383410/) | Prior mathematical result | Provisional candidate | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [F12 — Reversible correlating dynamics](formalizations/f12-reversible-correlating/) | Prior mathematical results credited; catalogue scope caveat | Provisional candidate | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml) — replay pending |
| [Lucky Spots in Parking Functions](formalizations/lucky-spots-parking-functions/) | Prior mathematical results; additional novelty unconfirmed | Provisional candidate | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/lucky-spots-parking-functions-lean.yml) — replay pending |
| [A326602](formalizations/oeis-a326602/) | Prior mathematical proof | Not established | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a326602-lean.yml) · [existing release](https://github.com/vexpaer/justsomepaper/releases/tag/oeis-a326602-v1.0.0) |
| [TxGraffiti Conjecture 1](formalizations/txgraffiti-conjecture-1/) | Prior mathematical proof | Not established | [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml) · [existing release](https://github.com/vexpaer/justsomepaper/releases/tag/txgraffiti-conjecture-1-v1.0.0) |

## Verification and research status

- **Lean CI:** a linked workflow allows readers to inspect actual build and axiom-audit results and their associated commits. A passing build covers the formal statements checked by that workflow.
- **Reported build:** verification is described in the supplied artifacts, but a pinned replay in this collection has not yet been confirmed.
- **Provisional priority:** no earlier equivalent proof was identified in the available searches documented for that paper. This is not a certification of global priority.
- Mathematical proof scope, formalization scope, prior work, and AI assistance are documented in the paper-specific files. A Lean build or GitHub release does not by itself establish novelty, peer review, or journal acceptance.

See the [GitHub Actions dashboard](https://github.com/vexpaer/justsomepaper/actions) for live verification status and [all releases](https://github.com/vexpaer/justsomepaper/releases) for versioned archives.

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

The original research section includes provisional and partial results with their scope marked. Formalization-only contributions are indexed separately; existing release tags remain unchanged after migration.

Directory layouts vary across imported artifacts. Each paper's README is the entry point for its mathematical statement, source files, attribution and reproduction instructions.

## Releases and citation

Use paper-specific tags, for example `oeis-a395523-v1.0.0`. Paper release assets contain the manuscript and proof bundle; a standalone TeX attachment is provided where available. GitHub-generated source archives contain the entire tagged repository, so use the attached paper-specific archive for reproducibility and citation.

See [PUBLICATION.md](PUBLICATION.md) for the separate DOI workflow. Paper-specific metadata belongs inside each paper directory rather than a single root `.zenodo.json`. Existing published DOI records should be updated through their own Zenodo version history, not replaced by a repository-wide record.

## Attribution and licenses

Prior mathematical results are credited in the corresponding paper documentation. This collection uses generative AI in research, proof development, formalization, and manuscript preparation; paper-specific disclosures describe the scope where documented.

Licenses are specified per paper and artifact. Third-party dependencies retain their respective licenses.
