# Priority and prior work

[Back to the research index](README.md)

This register preserves the repository's recorded priority assessments and attribution. **Provisional** means no earlier equivalent result was identified in the documented searches; it does not certify worldwide priority. Mathematical novelty and Lean formalization priority are distinct; a successful build, GitHub release, or Zenodo deposit does not establish priority or peer review. Where a paper's original entry does not explicitly distinguish them, consult its paper-specific review rather than inferring Lean priority from mathematical priority.

## Original research and scoped advances

- [Unbounded Roman domination gaps in generalized Blanuša snarks](papers/luiz-vieira-blanusa-roman-gap/PRIORITY.md): original conjecture disproof is prior work; strengthened mathematical result and corresponding Lean priority are provisional.

- [Exact outer-connected domination gaps for cactus graphs and their middle graphs](papers/kazemnejad-middle-domination-unbounded-gap/PRIORITY.md): original conjecture disproof is prior work; strengthened mathematical result and corresponding Lean priority are provisional.


- [Mozafari-Nia–Iradmusa Conjecture 4.4 — fractional-power incidence coloring](papers/mozafari-nia-iradmusa-conjecture-4-4/PRIORITY.md): provisional first proof and provisional first Lean formalization for $m\geq2$; the 2023 source explicitly leaves Conjecture 4.4 open.

- [MO439179 generalized Hausdorff dimension](papers/mo439179-generalized-hausdorff-dimension/PRIORITY.md): provisional first exact identification and Lean formalization; classical local dimension credited to prior work.

- [Susanto et al. (2022) distance irregular trees](papers/susanto-distance-irregular-trees/PRIORITY.md): provisional first mathematical disproof and first Lean formalization of Conjectures 3.1–3.3, including two infinite linear-gap families.

- [Cairncross et al. alternating path throttling](papers/cairncross-alternating-path-throttling/PRIORITY.md): provisional first proof and Lean formalization of Conjecture 4.11 and its stronger fixed-time inequality; transpose invariance credited to prior work.

- [2D-GHSWME arbitrary-order hyperbolicity](papers/ghswme-global-hyperbolicity/PRIORITY.md): provisional first proof and Lean formalization for the intended rotationally invariant model, with strictly separated spectra beyond the earlier finite-order numerical check.
- [Fischermann–Rautenbach–Volkmann 2003](papers/fischermann-umd/PRIORITY.md): provisional first general mathematical proof and first full Lean formalization; 2003 boundary/construction and 2010 γ=2 credited. 2025 bipartite conjecture is distinct.
- [MO 343351 — finite groups of cyclicality index 3](papers/mo343351-cyclicality-index-3/PRIORITY.md): provisional first complete classification and provisional first Lean formalization. The 2019 MathOverflow and Math.SE threads remain unanswered; prior comments cover the CI=2 baseline and direct-product subcases only. No equivalent complete classification or Lean implementation was found in the documented searches.

- [MO 504074 — sharp nilpotent-product bound](papers/mo504074-sharp-nilpotent-products/PRIORITY.md): provisional first exact mathematical bound; Lean priority is provisional for the constructive lower bound and Q2 only, not the complete Q1 upper bound.
- [MO 495690 — Frobenius embedding obstruction](papers/mo495690-frobenius-embedding/PRIORITY.md): provisional first disproof of the current Hall-π-restricted Question 1; the pre-edit q=7, C6 comments are excluded. Lean priority is provisional for the core automorphism-rigidity obstruction, not the full embedding reduction.


### OEIS conjectures

| Paper | Recorded priority and prior work |
| --- | --- |
| [A277220 — Catalan–Fibonacci log-balancedness](formalizations/oeis-a277220-log-balancedness/) | Mathematics: not first — HYM002's complete proof was public at [Tencent-Hunyuan/Hyra-results commit 9d645385dc592bc1126739a579031fc542e59ab1](https://github.com/Tencent-Hunyuan/Hyra-results/commit/9d645385dc592bc1126739a579031fc542e59ab1), 2026-12-01 09:40:09 UTC. Lean: provisional first formalization; searches for A277220, Kowitz–Zhao Conjecture 26 and the theorem identifiers found no equivalent Lean source; HYM002 contains only Problem.md and Solution.md. |
| [A321941 — Casoratian companion integrality](papers/bgg-a321941-ermakov-companion/) | Main BGG Conjecture 10 (integrality of $r_k$) and the strengthening $r_k\in2\mathbb Z$ are **not first**: ProveIt Part I, Theorem 1.1, was dated 2026-10-01 and public in commit [70d252805bebd07d7cdeac1d8c24737d6b077354](https://github.com/VladimirReshetnikov/ProveIt/commit/70d252805bebd07d7cdeac1d8c24737d6b077354) on 2026-10-02; it also proves a mod-32 congruence for $r_k$. The present **companion $S(h)$ / $q_k$ integrality, evenness and $q_k\equiv r_k\pmod{32}$ result** is a provisional first mathematical contribution after targeted searches. Lean: provisional first formalization; the ProveIt report explicitly has no Lean/Rocq proof, and [OMA PR #82930](https://github.com/lefttosolve2/open-math-agents/pull/82930) formalizes only the tautology $\forall n,\exists d, d=1$. |
| [A369425](papers/oeis-a369425/) | Provisional |
| [A375948](papers/oeis-a375948/) | No global priority claimed |
| [A376586](papers/oeis-a376586/) | Provisional; prior Fibonacci-column triage recorded |
| [A380179](papers/oeis-a380179/) | Provisional; Broder r-Stirling, Mező r-Bell, and the A108087 r-Bell summation credited |
| [A386970](papers/oeis-a386970/) | Not established |
| [A394676 / forbidden-sum complementary sequences](papers/forbidden-sum-complementary/) | Provisional; EulerSolve m=3 / A394576 and Goyal's A394576 Conjecture 1 Lean formalization credited |
| [A395454 / A395452](papers/oeis-a395454/) | Provisional; classical identities credited |
| [A395523](papers/oeis-a395523/) | Provisional; known lower bound and base cases credited |

### Dynamical systems

| Paper | Recorded priority and prior work |
| --- | --- |
| [Langton's ant on the 3 × n torus](papers/langton-torus-3xn/) | Provisional; formula discovery and finite-n numerics credited |
| [Real dynamics in Hida's additive Euclid](papers/additive-euclid-real/) | Provisional for these real-dynamics and sequence-realizability results; rational termination and weak monotonicity of associated sequences credited to Hida ([INTEGERS 26 (2026) #G5](https://math.colgate.edu/~integers/aag5/aag5.pdf)). Finite $X_n$ game-length and optimal-play questions are outside the scope of this paper |

### Mathematical physics

| Paper | Recorded priority and prior work |
| --- | --- |
| [E17 — Antisymmetric-state convergence](papers/e17-antisymmetric-convergence/) | Provisional for limit existence and the specialized conditional Lean theorem; prior bounds by [Christandl–Schuch–Winter](https://arxiv.org/abs/0910.4151), [Rains](https://arxiv.org/abs/quant-ph/0008047), and [Vidal–Werner](https://arxiv.org/abs/quant-ph/0102117); Fekete's lemma already in [mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Subadditive.lean). Full E17 open. |
| [O11 — Toom sparsity for periodically forced continuous-time Glauber π-Toom dynamics](papers/o11-glauber-pi-toom-time-crystal/) | Provisional priority for the official no-inertia continuous-time Glauber intermediate target only; no earlier equivalent proof was found. Related prior work: Toom (1980), Gács (arXiv:2105.05968, 2021), Gray (1999, continuous-time monotone IPS; DOI 10.1007/978-1-4612-2168-5_18), Swart–Szabó–Toninelli (arXiv:2202.10999, 2022; J. Theor. Probab. 2026, DOI 10.1007/s10959-026-01508-2), and Machado et al. (PRL 131, 180402, 2023). These are related frameworks/results, not an equivalent proof for this periodically forced two-layer model. Repository copy corrects the bad-clock factor and autocorrelation threshold. The autocorrelation bound is proved at stroboscopic times Nτ only; all-time autocorrelation and the full underdamped Floquet–Langevin O11 remain open. Lean is partial. |
| [CKO 2024 — symmetric logarithmic spiral vortex sheets](papers/cko2024-spiral-vortex-sheets/PRIORITY.md) | Mathematics: 🟡 provisional first proof of the almost-everywhere conjecture following Eq. (1.11); Theorems 2–4 are the new contribution, while the spectral criterion in Theorem 1 is prior CKO work. Lean: 🟡 provisional first complete formalization; targeted literature and GitHub searches found no equivalent implementation. |
| [Barry–Kevrekidis collinear vortex equilibria](papers/barry-kevrekidis-collinear-vortices/) | Provisional priority for all-N 4.5 existence/uniqueness/symmetry, fully Lean verified ([CI](https://github.com/vexpaer/justsomepaper/actions/runs/46819385450)), and all-N 4.6 spectral proof candidate ([proof](papers/barry-kevrekidis-collinear-vortices/ALL-N-SPECTRAL-PROOF.md)); 4.6 not yet independently reviewed or Lean formalized. [2013 original](https://arxiv.org/abs/1306.1545), [2015 polynomial approach](https://arxiv.org/abs/1407.7965), [2020 few-vortex computational algebra](https://www.sciencedirect.com/science/article/pii/S0196885820301020) and adjacent polygon 4.4 credited. |
| [F19 — Phase-invariant Wigner–Husimi inequality](papers/f19/) | Partial result; general F19 remains open |
| [O13 — Entanglement-depth speed frontier for complete quantum battery charging](papers/o13-battery-entanglement-depth/) | Provisional; exact staircase frontier and cluster-flip sharpness announced by Sun, Lu, and Jin (arXiv:2605.16935v1); original conjecture and three special cases due to Shi et al. (arXiv:2503.02667) |
| [A37 — Geometric Carleman convergence in the Siegel domain](papers/a37-carleman-siegel-convergence/) | Provisional; Jennings et al. (Quantum 10, 2233, 2026; arXiv:2509.07155) Poincaré and Siegel special cases, and Boreale–Collodi finite-horizon bounds (arXiv:2606.24473v1), credited. [Official review requested](https://github.com/jpbruneton/open_quantum_problems/issues/35#issuecomment-7252703699) |
| [E29 — Uniform improvements on the multiqubit magic purity threshold](papers/e29-magic-purity-threshold/) | Provisional; not a solution of official E29. Liu–Liu second-moment recursion and $a^*\approx 0.458327$ (arXiv:2609.03944v3), Zurel–Davis $L_4=(1+\sqrt{3})/2$ and $Q_4=2$ (arXiv:2602.22336), and the Triangle Criterion bound $p^*\le 1/(d-1/2)$ (Liu, Haug, Ye, Liu, and Roth, PRX Quantum 7, 033016, 2026) credited |
| [E27 — Strict reduction of the universal constant in nonlocal stabilizer entropy](papers/e27-nonlocal-magic-constant/) | Provisional; intermediate-target advance, not a solution of E27. Sierant (arXiv:2609.13106v2: Conjecture 1, staircase optimality, monotonicity, shell-channel identity, constant $4$), Qian–Wang (PRA 111, 052443, 2025), Torre–Franchini–Giampaolo (arXiv:2607.07808), Liu–Cui (arXiv:2609.01993), and Franchini–Giampaolo (arXiv:2608.02745) credited; AI-assisted research |
| [A41 — Quadratic lower bound for permutation-invariant qubit codes](papers/a41-pi-quadratic-lower-bound/) | Partial advance (Improved target); global priority not independently established; prior work and Zhang's $d=5$ candidate credited in v1.1 |
| [Yanagi's density-matrix trace inequality conjecture](papers/yanagi-trace-inequality-conjecture/) | Provisional; Yanagi 2018 Remark 2.1(2) and 2024 Remark 2.5(3) credited; 2020 IntechOpen examples are not density-matrix counterexamples |
| [E28 — Exponent-dichotomy refutation of the Liu–Low–Yin maximal SRE formula](papers/e28-liu-low-yin-sre-disproof/) | Provisional; not a complete solution of official E28. Odd-$n$ Pauli two-valued-spectrum / MUB-fiducial nonexistence (Theorem 1) is due to Zhaoting Ye (GitHub/Zenodo, 2026-11-26; [issue #26](https://github.com/jpbruneton/open_quantum_problems/issues/26)). Even $n\ge 4$ formula disproof needs a bridging lemma |

### Graph theory

| Paper | Recorded priority and prior work |
| --- | --- |
| [Chartrand–Zhang Conjecture 2.8 — strong Ramsey numbers](papers/chartrand-zhang-strong-ramsey-2k2/PRIORITY.md) | Mathematics: 🟡 provisional first proof of the corrected formula $\\bar R(F,2K_2)=\\max\\{R(F),5\\}$; $P_3$ is the unique exception to the literal conjecture. Lean: 🟡 provisional first formalization; Kejriwal's [arXiv:2612.04412](https://arxiv.org/abs/2612.04412) is adjacent classical Ramsey formalization, not the strong-Ramsey pair. Original conjecture: Chartrand–Zhang, EJM 11 (2026), [DOI 10.47443/ejm.2026.027](https://doi.org/10.47443/ejm.2026.027). See project priority audit. |
| [Tanaka — linear arboricity of graph products](papers/tanaka-linear-arboricity-products/PRIORITY.md) | Mathematics: 🟡 provisional first proof only for `Pₙ ⊠ T`, `n ≥ 4`, `Δ(T) ∈ {3,5,7}`; Problem 4.1 reduces to `K₂ₘ`, Cartesian/direct cases are prior or follow from low-degeneracy theorems, and `n=2` strong products are prior. Lean: 🟡 provisional first formalization of the residual strong-product family; the complete-graph theorem underlying Problem 4.1 already has a public Lean formalization. The supplied English Docs draft has an obsolete false Lemma 2.1; canonical TeX/PDF are correct. |
| [Chau–Gosselin Conjecture 4.1.3 — circulant metric dimension](papers/chau-gosselin-circulant-metric-dimension/PRIORITY.md) | Mathematics: 🟡 provisional first proof for the open scope $t\geq4$ even, $k\geq2$; the $t=2$ specialization is prior. Lean: 🟡 provisional first public formalization located; the existing Vetrík formalization proves a different lower bound. The 2017 conjecture and 2025 restatement remain the relevant open-problem record; the 2026 Lu–Xiong article is retracted and concerns other residue classes. |
| [Benakli et al. Conjecture 3.7](papers/benakli-threshold-strong-dimension/) | Mathematics: provisional first disproof and bandwidth upper bound; Lean: provisional first formalization. [Original arXiv:2008.04282](https://arxiv.org/abs/2008.04282), [2021 journal paper](https://doi.org/10.1016/j.disc.2021.112402), and [2021 survey](https://doi.org/10.1007/978-3-030-77983-2_4) credited. Original authors already give τ(G_n)=2. Source ZIP is authoritative; Google Doc transcription has incorrect coordinates. |
| [Chartrand–Hallas–Zhang tree proper mean index](papers/tree-proper-mean-index/) | Provisional; no earlier general-tree proof found in the first-publication review. Special-tree cases and the $P_4$ color-5 sharpness are already in Chartrand–Hallas–Zhang / Hallas–Zhang 2020 |
| [Ghalavand–Ashrafi–Dimitrov (2023) IAG irregularity](papers/ghalavand-ashrafi-dimitrov-2023-iag-irregularity-disproof/) | Provisional; no earlier public disproof found in the first-publication review. Related work on other irregularity indices is distinct |
| [You–Shen (2013) Conjecture 5.3 on sign pattern bases](papers/you-shen-2013-conjecture-5-3-disproof/) | Provisional; the cycle-with-loops family appears in Chen–You (2009); Proposition 5.2 is due to You–Shen (2013). A 5-arc 3-vertex counterexample found in review is not in the manuscript |
| [f-exclusive K₁,₂ extremal bounds](papers/edge-mappings-p3/) | Provisional; definitions and original star bounds credited |
| [Unconditional Linear-Edge Perfectly Pebblable Graphs](papers/sparse-perfect-pebbling/) | Provisional for these unconditional results; the pebbling framework, complete-graph result, ASH-based sparse existence, and ASH-based block-wheel result are credited to Csernák–Soukup ([2604.22341](https://arxiv.org/abs/2604.22341), [2610.09650](https://arxiv.org/abs/2610.09650), Theorems 6.9, 6.11, 6.13) |
| [Samuel–Joseph upper domatic conjecture disproof](papers/samuel-joseph-upper-domatic/) | Provisional for recognition and infinite family; Samuel–Joseph Figure 8(a) and prior clique-order bound credited |
| [Osborn–Zhang 2026 Problem 2.8 — cylindrical PTDS](papers/osborn-zhang-cylindrical-ptds/PRIORITY.md) | Mathematics: 🟡 provisional first complete resolution; Problem 2.8 was open in JCMCC 129 (2026), and the same authors still described the odd-$n\geq5$ cylindrical characterization as unknown on 2026-06-27. Lean: 🟡 provisional first public formalization; exact-identifier public GitHub searches found no equivalent implementation. See the project priority note. |

### Discrete optimization

| Paper | Recorded priority and prior work |
| --- | --- |
| [Capacity-c Bridge and Torch](papers/bridge-torch-capacity/) | Provisional; Ern–Sayson capacity-three results and earlier algorithmic work credited |

### Combinatorics

| Paper | Recorded priority and prior work |
| --- | --- |
| [Brunner–Hanusa zigzag shellability](papers/brunner-hanusa-zigzag-shellability/) | Proof priority provisional; core alcove Lean priority provisional, not an end-to-end formalization. Original [Conjectures 29, 31](https://arxiv.org/html/2406.20048v2); earlier [PR #109424](https://github.com/lefttosolve2/open-math-agents/pull/109424) states Conjecture 31 with `sorry`; related general alcove-shelling and swap-statistic results predate this work. |
| [Alanazi et al. Conjecture 10.3 (Part 1) and Remark 10.4](papers/alanazi-parity-partitions-conjecture-10-3-part1/) | Mathematics: provisional first proof of the full even range and stronger bound; Lean: provisional first complete formalization (Gemini-reported successful build). [Original conjecture, Remark 10.4, Proposition 10.5 and Remark 10.6](https://arxiv.org/html/2611.38934v1#S10) credited for finite checks, the transfer injection and asymptotic result; [Part 2](papers/alanazi-parity-partitions-conjecture-10-3-part2/) is a different BW inequality. Independent Python checks passed. |
| [Alanazi et al. Conjecture 10.3 (Part 2)](papers/alanazi-parity-partitions-conjecture-10-3-part2/) | Mathematics: provisional first proof of exact BW range; Lean: provisional first complete formalization (Gemini reports successful build). [Original conjecture and Remark 10.6](https://arxiv.org/html/2611.38934v1#S10); [Bringmann–Craig–Nazaroglu](https://arxiv.org/abs/2403.00635) credited for eventual inequality. |
| [Brualdi–Cao–Goldwasser permutation forcing Conjecture 3.1](papers/brualdi-cao-goldwasser-permutation-forcing-disproof/) | Provisional; no earlier public disproof found in the first-publication review. The conjecture is due to Brualdi, Cao, and Goldwasser ([AJC 95(2) (2026)](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p201.pdf)). A manuscript remark on sharpness of the range $n\ge k+2$ is stronger than the arguments establish and does not affect the Conjecture 3.1 disproof |
| [Complete graphs maximize modularity edit distance](papers/modularity-edit-distance/) | Provisional (mathematical proof and Lean formalization); [McDiarmid–Skerman](https://doi.org/10.37236/12644) Theorem 1, Proposition 2, Theorem 3, complete and complete multipartite zero modularity, Lemma 7 and the equation (1.2)/Lemma 13 update credited |
| [Production matrix characterization of Sprugnoli arrays](papers/sprugnoli-production-matrix/) | Provisional for the sufficiency of Conjecture 38, the first-obstruction formula, the characteristic-free characterization, and the division-free inversion; Barry's definitions, the two-striped form, Proposition 35 (necessity over characteristic 0), and Example 37 / OEIS A055879 are credited |
| [Enumerative chromatic choosability](papers/enumerative-chromatic-choosability/) | Provisional for the complete $k\ge 4$ resolution and the exact $G_k$ count; the $k=2$ and $k=3$ existence results and Gravier–Maffray choosability are credited |
| [Maximal hyperplane stability](papers/maximal-hyperplane-stability/) | Provisional; Clifton–Huang's LYM framework, Das et al.'s weight-one characterization and general $1/n$ gap, and the sharpness examples credited |
| [Metallic-mean Beatty minimality](papers/metallic-beatty-minimality/) | Provisional for the full $c\ge 1$ theorem; Ashburn's $c=1$ Conjecture 15 (trureturing PR #14808, 2026-10-09) and Noppakaew–Kanwarunyu–Wanitchatchawan 2023 credited |
| [Higher-order Fibonacci walk parities and discriminant-scaled self-convolutions](papers/higher-order-fib-convolutions/) | Provisional; Slavík's m=2 parity case and m=2–5 convolution formulas credited |
| [Odd-power displacement sums](papers/odd-power-perm-max/) | Provisional; definitions, candidate sum, and the $27/256$ asymptotic credited to Pain |
| [Flatten P-position enumeration](papers/flatten-ppositions/) | Provisional for Q1a–Q1e and their Lean formalization; Hida's P-position criterion (Theorem 1) and the $k=2$ limit (Corollary 2) are credited to Hida, *INTEGERS* 26 (2026) #G6 |
| [Full character spectra of projective systems](papers/rfcs-projective-systems/) | Provisional (mathematical proof and Lean formalization); finite-field sufficiency, Alderson's r=1 theorem, and the original special and conditional cases credited |

| [MO 484461 — Coxeter polynomial of bouncing Dyck paths](papers/mo484461-coxeter-polynomial-bouncing-dyck-paths/) | Mathematics: 🟡 provisional first elementary determinant proof of the recurrence/cofactor identity; the geometric-sum polynomial and recurrence statement are already in Zaimi's 2018 MO answer, while the displayed entrywise matrix formula fails at $D=[2,2,2,1]$. MO 484461 had no posted answer in the checked snapshot. Lean: 🟡 provisional first complete proof formalization; by14's earlier [PR #166017](https://github.com/lefttosolve2/open-math-agents/pull/166017) is a statement-only submission and explicitly says no local Lean check was run. |

| [Blecher–Knopfmacher reservoir bijections](papers/blecher-knopfmacher-reservoirs-bijections/PRIORITY.md) | Mathematics: 🟡 provisional first explicit bijections for both open questions in Remarks 2.2 and 3.1; Hiveley–Zeilberger (Nov. 2026) gives weight enumerators, not these bijections. Lean: 🟡 provisional first public Lean formalization; targeted exact-title and theorem-identifier searches found no equivalent source. Supplied Lean 4.36.0 build report accepted under the intake rule; independent CI added. |

### Number theory

| Paper | Recorded priority and prior work |
| --- | --- |
| [Aliabadi — vertical cancellable fractions](papers/aliabadi-vertical-cancellations/) | Mathematics: 🟡 provisional first global disproof of Conjecture 5.1 / Problem 5.4. Adjacent p_H-CN constructions were already established by Aliabadi–Manheim–Nategh–Shahmohamad (2017); Manheim–Shahmohamad (2019) studied cancellation slopes; their 2020 limit theorems fix the reduced rational and cancellation data. Aliabadi (2026) explicitly explains why those pointwise fixed-rational limits do not yield the needed uniform global estimate. No earlier global recurrence or limsup disproof found. Lean: 🟡 provisional first complete formalization; public GitHub searches found no equivalent implementation. Pure Lean 4.36.0, zero Mathlib; Gemini-reported build pass accepted under intake rules. |
| [Off-line Artin holomorphy, CM-core rigidity, and $\mathrm{PSL}_2(\mathbb{F}_q)$ zero multiplicities](papers/erh-off-line-artin-monomial-cones/) | Provisional (no prior proof found); Alpöge–Claude (2026), Axiom Math (`2611.01389v1`), Baiying Liu (`2611.01371`), Foote–Murty (1989), Foote–Wales (1990), Rhoades (1993), Booker (2006), Ginsberg (2011, 2013), and Foote–Ginsberg–Murty (2015) credited; AI-assisted research |
| [Linear-algebraic obstructions, Hadamard–inertia defects, and two-cutoff reductions for non-CM ERH](papers/erh-non-cm-obstructions-reductions/) | Provisional (no prior proof found); Alpöge–Claude (2026), Axiom Math (`2611.01389v1`, §6.4), Baiying Liu (`2611.01371v3`), Weil (1956), Fischer (1908), Deligne (1979), Stark (1974), Lagarias–Odlyzko (1977), Heath-Brown (1995), and Landau (1905) credited; AI-assisted research |
| [CM-coset collapse, signature-squaring, and unconditional zero-exclusion for non-CM number fields](papers/erh-non-cm-coset-collapse-zero-exclusion/) | Provisional (no prior proof found); Alpöge–Claude (2026), Axiom Math (`2611.01389v1`), Baiying Liu (`2611.01371v3`, `2611.00741v1`), Pearce-Crump (`2609.39706v2`), Cossaboom (`2609.27715v1`), Goldmakher–Louvel (2013), Soundararajan (2009), Heath-Brown (1995), and Jutila (1987) credited; AI-assisted research |
| [Breaking the CM-core critical-line ceiling and sharp distinct-zero proportions for non-CM Dedekind zeta functions and $\mathrm{GL}_2$ $L$-functions](papers/erh-non-cm-critical-line-distinct-zeros/) | Provisional (no prior equivalent proof or certificate found); Alpöge–Claude (2026), Rubinstein (2026), Axiom Math (`2611.01389v1`), Baiying Liu (`2611.01371v3`), Andersen–Thorner (*Forum Math.* 33, 2021), Bernard (2015), Blomer–Harcos (2010 + 2013 Erratum), Blomer–Milićević (2015), Conrey (1989), Young (2010), Rezvyakova (2025), Alpöge–Furman (`arXiv:2608.13637v2`), Rudnick–Sarnak (1996), Luo–Rudnick–Sarnak (1999), Jacquet–Shalika (1981), and Kim (2003) credited; AI-assisted research |
| [Breaking the abstract Weil sharpness barrier on $\mathrm{GL}_m$: clipped-energy distinct-zero bounds, unconditional multiplicity–critical-line rigidity, degree-weighted non-CM Dedekind records, and truncation barriers](papers/erh-non-cm-clipped-energy-gl-m-rigidity/) | Provisional (no earlier equivalent $m$-weighted clipped Gram proof, $\mathrm{GL}_m$ rigidity theorem, or exact-certified bound beating Paper 4's sharpness ceiling found); Alpöge–Claude (2026), Axiom Math (`2611.01389v1`), Baiying Liu (`2611.01371v3`, `2611.00741v1`), Boyang Hu (`2610.00216v2`), XinHang Ji (`2611.16665v2`), Alpöge–Furman (`2608.13637v2`), Lamzouri (`2609.02882v2`), Knausgård (`2609.33043v2`, `2610.08965v1`), Kintali (2026), Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh (2024), Jacquet–Shalika (1981), Shahidi (1981), Luo–Rudnick–Sarnak (1999), Gallagher (1970), Heath-Brown (1996), Blomer–Harcos (2010), and Papers 1–4 credited; AI-assisted research |

### Scoped extensions and quantitative improvements

| Paper | Recorded priority and prior work |
| --- | --- |
| [N21 — Subspace POVM steering bounds](papers/n21-povm-subspace-bounds/) | Provisional for improved analytic bounds |
| [q-commutator — parameter-uniform counterexamples](papers/q-commutator-parameter-counterexamples/) | Provisional for extensions; original disproofs prior |
| [Coronel–Huancas power-exponential boundary obstruction](papers/power-exponential-boundary-obstruction/) | Provisional for boundary obstruction; earlier counterexamples credited |
| [Gamma-ratio boundary convexity](papers/gamma-ratio-boundary-convexity/) | Provisional boundary theorem; original refutation prior |
| [M14 — equality in the (4,3) refined BMV inequality](papers/m14-43-equality/) | Provisional for equality refinement; original inequality and Lean prior |
| [Powers of two tiles — exponential counting lower bound](papers/powers-of-two-tiles-counting/) | Provisional quantitative bound; size spectrum prior |
| [Erdős #879 — uniform elementary bound](papers/erdos-879-uniform-elementary-bound/) | Provisional all-n elementary bound; Part II refutation prior |

## November 30 research imports

These projects had no separate priority column in the previous root index; the following scope notes are preserved without adding a priority claim. See each project for its detailed assessment.

| Paper | Recorded scope |
| --- | --- |
| [E24 — 158-qubit LC₃/LC₂ separation](papers/e24-lc3-graph-states/) | Claimed improved upper bound c(3) ≤ 158; exact value open |
| [M17 — Amoeba upper bound](papers/m17-amoeba-upper-bound/) | Upper bound and restricted convergence; general M17 open |
| [Erdős #1110](papers/erdos-1110/) | Partial parameter classification and nonrepresentability results |
| [OEIS A382837 — Constellations](papers/oeis-a382837-constellations/) | Strengthened finite-constellation results; earlier original conjecture proof credited |

## Independent formalizations

| Formalization | Mathematical priority | Lean priority |
| [MO 495803 — cyclic-subgroup kernel avoidance](formalizations/mo495803-irreducible-kernel-cyclic-subgroup/) | Not first: Caprace–Janssens–Thilmany (2026), [arXiv:2601.15266](https://arxiv.org/abs/2601.15266), Theorem 1.2 and Corollary 1.3 imply the result | 🟡 Provisional first Lean formalization; targeted GitHub and Mathlib searches found no equivalent artifact |
| --- | --- | --- |
| [Vetrík circulant metric dimension](formalizations/vetrik-circulant-metric-dimension/) | Not first: [Knor–Škrekovski–Vetrík (2025), 10(1), 79–98](https://doi.org/10.22049/cco.2023.28792.1725) | Provisional candidate; searches 2026-12-03 |
| [A379458](formalizations/oeis-a379458/) | Prior mathematical result | Provisional candidate |
| [A371798](formalizations/oeis-a371798/) | Prior mathematical result | Provisional candidate |
| [A383410](formalizations/oeis-a383410/) | Prior mathematical result | Provisional candidate |
| [F12 — Reversible correlating dynamics](formalizations/f12-reversible-correlating/) | Prior mathematical results credited; catalogue scope caveat | Provisional candidate |
| [Lucky Spots in Parking Functions](formalizations/lucky-spots-parking-functions/) | Prior mathematical results; additional novelty unconfirmed | Provisional candidate |
| [Mizzi unstable asymmetric graph cycles](formalizations/mizzi-unstable-asymmetric-graph-cycles/) | Prior mathematical proof: [trureturing #24285](https://github.com/the-omega-institute/trureturing/issues/24285) (2026-10-30) | Provisional candidate |
| [Rivera kth-roots parity (Conjecture 1.4)](formalizations/rivera-kth-roots-parity/) | Prior mathematical theorem: Krattenthaler–Müller 2015, Corollary 4, [arXiv:1412.7014](https://arxiv.org/abs/1412.7014) | Provisional candidate |
| [A326602](formalizations/oeis-a326602/) | Prior mathematical proof | Not established |
| [TxGraffiti Conjecture 1](formalizations/txgraffiti-conjecture-1/) | Prior mathematical proof | Not established |


### MO 495803 — irreducible representation with kernel avoiding a cyclic subgroup

- Original question: [MathOverflow 495803](https://mathoverflow.net/questions/495803/irreducible-representation-with-kernel-avoiding-given-cyclic-subgroup), asked by Geoffrey Janssens on 2025-06-06. The page had no posted answers in the 2026-12-05 review snapshot; that does not establish mathematical priority.
- **Mathematical priority: not first.** Caprace, Janssens and Thilmany, [*Center-preserving irreducible representations of finite groups*](https://arxiv.org/abs/2601.15266) (2026-01-21), Theorem 1.2 and Corollary 1.3 show that any subgroup with a faithful irreducible representation has an irreducible representation of every containing finite group whose restriction is faithful and center-preserving. A cyclic subgroup has a faithful irreducible representation over every cross-characteristic field (see their Theorem 2.1).
- For noncentral cyclic H, the center-preserving condition rules out a one-dimensional representation, so the prior theorem already gives degree at least two and trivial kernel intersection with H. If H is central and the supplied representation is one-dimensional, it gives a faithful linear character λ on H. Take any nonlinear irreducible τ; for each prime p dividing |H|, choose k ≡ 0 mod p if the central character of τ is nontrivial on the order-p subgroup, and k ≡ 1 mod p otherwise. Galois conjugacy makes this choice uniform across the constituents after scalar extension; the Chinese remainder theorem gives k. Then λ^k ⊗ τ remains nonlinear irreducible and is faithful on H. Thus the stronger all-g theorem is also a consequence of the prior result.
- **Lean priority: provisional first.** Targeted public GitHub searches for MO495803, center-preserving irreducible representations, and faithful irreducible finite-group representations, plus a Mathlib search, found no equivalent Lean formalization as of 2026-12-05. This is a provisional priority assessment, not a proof of global absence.
- The imported source archive contains six Lean files (3,100 lines; 193 theorem declarations), with no `sorry`, `admit` or custom `axiom` declarations. The supplied report states that Lean 4.36.0 `lake clean && lake build` passed; the collection CI added here independently replays the build and audits the main theorem declarations. The original Python verifier was run during review and all checks passed.
- [Formalization artifact](formalizations/mo495803-irreducible-kernel-cyclic-subgroup/). Original Drive folder and source artifacts are linked from its README.
## Maintenance

Update this register when adding a paper or formalization, revising a priority assessment, or documenting new prior work. Preserve citations and scope distinctions; record mathematical and Lean priority separately whenever assessed. Keep the root README focused on results, releases, and verification.


### Bartier et al. Question 4.1 — deterministic zombies

- Original question: [Bartier et al. (2021), arXiv:2008.03587](https://arxiv.org/abs/2008.03587).
- Mathematical priority: not first resolution; [Graph-Theory-LLM-Proofs, 2008.03587__00](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/verification_astra/SUMMARY.md) records a prior computationally verified 59-vertex counterexample. The present 10-vertex base graph is a smaller witness; global priority and minimality of the smaller witness are not claimed.
- Lean priority: provisional first complete formalization, as of 2026-12-01; no earlier equivalent Lean proof identified. The supplied source defines the full geodesic-choice game and states the connected-graph counterexample. Gemini reports successful Lean 4.36.0 compilation; collection CI replay is separate. [Artifact](formalizations/bartier-deterministic-zombies-pendant/).


### Celano–Sieger–Spiro Conjecture 6.4

- Mathematical priority: not first. [Shivam Patel's earlier MathDB proof](https://mathdb.com/p/359927/the-multipartite-orientation-conjecture-for-the-multiplicity) establishes the same theorem and exact 2-adic valuation (posted approximately August/September 2026).
- Lean priority: provisional, no equivalent earlier formalization found in targeted GitHub and literature searches on 2026-12-02. trureturing's IntegerRoots.lean addresses Question 6.5, not Conjecture 6.4.
- [Artifact](formalizations/celano-sieger-spiro-conjecture-6-4/).


### Provisional research imports (2026-12-03)

| Paper | Mathematical priority | Lean priority and scope |
| --- | --- | --- |
| [MO 338730](papers/mo338730-helfgott-words-ranks/) | Problem 2 unified counting proof candidate: provisional; Problem 1 previously solved; Fiedler–Markham 1987 and Traldi 2009 credited | Not claimed; global dual-tree counting injection unformalized |
| [Howard conjecture](papers/howard-taylor-goldstein/) | General finite-interval stable-stratification decay theorem: provisional; prior special-flow work credited | Not claimed; finite algebra/variational core only; continuous equation, compactness and Bessel exclusion pending |


### Akbari–Ekim–Ghodrati–Zare Conjecture 4.1 (review 2026-12-03)

[Formalization](formalizations/akbari-well-indumatched-girth11/). Mathematics: not first; Finbow, Hartnell and Plummer, Discrete Applied Mathematics 321 (2022), 261–271, [DOI 10.1016/j.dam.2022.06.041](https://doi.org/10.1016/j.dam.2022.06.041) settled the girth-11 conjecture as part of the classification for girth at least 8. [Büyükçolak–Gözüpek–Özkan (2025)](https://doi.org/10.1016/j.dam.2024.09.018) explicitly acknowledges this prior result. Lean: provisional priority, no equivalent earlier public formalization identified by literature and GitHub searches for well-indumatched, well-indumatchable, WellIndumatchedGirth11, and akbari_conjecture_4_1. Gemini reports a clean Lean 4.36.0 build (12/12 jobs); CI replay pending. Eight original source files verified by Git blob SHA.


### MO 512552 — Normal subgroup densities (2026-12-03)

[Paper](papers/mo512552-normal-subgroup-density/). Proof priority: provisional first full resolution of [MathOverflow 512552](https://mathoverflow.net/questions/512552/which-reals-in-0-1-can-be-attained-as-a-density-of-normal-subgroups-in-an-infi?r=31); the question page showed no answers. Ahearn, Huber and Sherman (1999), [DOI 10.1080/00927879908826477](https://doi.org/10.1080/00927879908826477), concerns finite groups, not the infinite-group limit. No equivalent prior proof or Lean formalization found in targeted public literature and GitHub searches. Lean priority: provisional; source ZIP includes all eight modules and project metadata; Gemini reports Lean 4.36.0, zero sorry, core axioms only. The formal main theorem states infinite and residually finite; countable/metabelian are mathematical construction properties, not explicit conjuncts of the main theorem. CI replay pending.


### Blidia–Ikhlef Eschouf–Maffray Conjecture 4.4 — extremal graph classification (2026-12-03)

[Paper](papers/blidia-bchromatic-conjecture44/). **Original disproof is not first:** [ProbXiv, 2026-08-17](https://probxiv.com/problems/b-coloring-of-some-bipartite-graphs) already published the K₂,₃ counterexample. **Provisional mathematical priority** is restricted to the exact all-vertex equality classification (12 isomorphism classes at n=4,5; none for n≥6). Earlier [2009 single-vertex extremal characterization](https://www.academia.edu/128070226/Bounds_for_the_b_chromatic_number_of_vertex_deleted_subgraphs_and_the_extremal_graphs), [2013 bounds](https://doi.org/10.1016/j.dam.2011.08.022), and [2022 lower bounds](https://arxiv.org/abs/1904.01600) were located; no equivalent complete all-vertex classification was found in the consulted sources. Lean: provisional first public formalization of the counterexamples and all-order exclusion theorem; GitHub searches for BlidiaBChromatic and no_extremal_graph_ge_6 returned no results. Gemini reports Lean 4.36.0 build 12/12, zero sorry/native_decide; independent CI pending. The 12-class enumeration is verified by Python (also independently reproduced), not fully formalized in Lean.


### Ikhlef Eschouf–Blidia Problems 4.13 and 4.14 (2026-12-03)

[Paper](papers/ikhlef-eschouf-blidia-bplus-critical/). Provisional mathematical and Lean priority for the simultaneous C₉(1,3) counterexample, infinite join family and general edge-critical join theorem. [2015 original](https://doi.org/10.7494/OpMath.2015.35.2.171), Prop. 3.5 already proves vertex-critical join closure; Lemma 2.2 is prior join additivity. Independent exhaustive Python enumeration confirms the finite result; manuscript finite case analysis has errors noted in project README. Gemini reports complete Lean 4.36.0, 10/10, zero sorry/native_decide; CI pending.


### Four archived research imports (2026-12-03)

| Paper | Recorded priority and scope |
| --- | --- |
| [Clow–Kim–Stacho degenerate induced subgraphs](papers/clow-kim-stacho-degenerate-disproof/) | Original conjecture: [E-JC 33(2), #P2.41](https://doi.org/10.37236/14959), [arXiv:2511.13693v2](https://arxiv.org/abs/2511.13693). Prior review independently checked the construction and strict inequality and found no equivalent proof or formalization. The threshold at 2d+1 follows from the original Theorem 1. Global priority is provisional. Gemini reported 12/12 and 0 sorry; universal disproof and direct negation formalized. Minimality witness is formalized, but the full minimality assertion is not established by that witness alone. Independent CI replay pending. |
| [Burger–de Villiers–van Vuuren secure domination stability](papers/burger-secure-domination-stability/) | Original conjecture: [Burger–de Villiers–van Vuuren (2015), Conjecture 2](https://doi.org/10.46298/dmtcs.2120). K_{3,3,3} is prior work. The t≥400 family and its Lean formalization were not found in the prior search; both priorities are provisional. Gemini reported 10/10, 0 sorry and standard axioms; the main disproof and graph definitions are present. Independent CI replay pending. The Google Doc's Case 2(b) typo is corrected in the original ZIP and TeX. |
| [Barry–Hall–Wayne weighted vortex instability (2012)](papers/barry-hall-wayne-vortex-instability/) | Original problem [arXiv:1012.1002](https://arxiv.org/abs/1012.1002); weighted extension [arXiv:1508.07520](https://arxiv.org/abs/1508.07520). Classical circle Riesz-energy minimization [DOI](https://doi.org/10.1016/S0021-9045(03)00031-5), [arXiv:0808.1291](https://arxiv.org/abs/0808.1291) yields the equal-weight conclusion. Prior review found no identical explicit weighted trace bound; scoped priority remains provisional. Partial: Gemini reported 14/14 and 0 sorry. Abstract algebraic/trace inequalities only; sharp geometric chord-sum bound, actual potential differentiation and dynamical stability bridge remain outside the formalization. CI checks only the stated algebraic core. |
| [Roberts four-vortex symmetric kite stability (2018)](papers/roberts-kite-four-vortex-stability/) | Provisional first located proof of the full symmetric-kite stability classification and the nonlinear C1 interval including its Hamiltonian–Hopf endpoint. [Roberts §5](https://arxiv.org/abs/1709.01242) posed the direction, [Pérez-Chavela–Santoprete–Tamayo](https://doi.org/10.1007/s12346-020-00350-z) treated existence and bifurcation, and [Menezes–Roberts](https://arxiv.org/abs/1704.08647) treated the collinear case. Equal-circulation centered-triangle instability was already reported by [Novikov–Sedov](https://www.jetp.ras.ru/cgi-bin/dn/e_048_03_0440.pdf). [Kurakin–Ostrovskaya (2021)](https://doi.org/10.1134/S1560354721050051) previously analyzed the centered quadrupole and established stability of the reduced fourth-order truncation for negative central circulation in (-3,0). [Kurakin–Ostrovskaya–Sokolovskiy (2016)](https://doi.org/10.1134/S1560354716030059) examined zero-total-intensity cases. The new scoped Lean development verifies the real vortex ODE conservation laws, virial, and kite balance equations. End-to-end Lean stability and its priority remain open. |


### MO 464808 — Tao's Lie algebra relations (2026-12-04)

[Formalization](formalizations/mo464808-tao-lie-algebra/). **Mathematical priority: not first.** Qiyuan Ma, *The relations of a Lie subalgebra considered by Tao: a complete presentation*, Hexagon [2611.00542v1](https://hexagonmath.org/pdf/2611.00542v1), dated 2026-11-16, proves the same injectivity theorem (Theorem 1.1) and the same YCor freeness corollary (Corollary 1.2(2)); both predate this 2026-12-03 package. **Lean priority: provisional first complete proof located.** The upstream Lean statement was merged in [Left to Solve PR #123331](https://github.com/lefttosolve2/open-math-agents/pull/123331) on 2026-12-02; its canonical proof file remains a `sorry` stub. The [Left to Solve activity page](https://lefttosolve.com/p/mo-464808) records a separate proof submission by `@qma951654-ctrl` roughly 13 hours before this package was created, but the submission is still unverified and no public merged proof source is visible. Targeted public GitHub searches found no earlier accepted/merged complete Lean proof. Therefore Lean priority is contested and remains 🟡; do not claim global first until that earlier submission is resolved. The submitted archive reports Lean 4.36.0, zero `sorry`, zero custom axioms, and a clean build; Gemini's reported pass is accepted, with independent collection CI replay passed in [GitHub Actions run 47250179742](https://github.com/vexpaer/justsomepaper/actions/runs/47250179742); all six audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`, and the exact-rational Python checks passed.

**Scope qualification:** the manuscript calls `ModelG` a faithful model, but the formal development proves injectivity of the composite on the presented subalgebra `h`; it does not prove that `ModelG.ofTaoG` is injective on all of `g`. The general injectivity theorem for `Φ` and the freeness theorem are the formalized main results. The Python program supplies finite exact computational checks, not a proof of the infinite theorem.


### A14 — Graph isomorphism in BQP (2026-12-04)

[Formalization](formalizations/a14-graph-isomorphism-hsp/). **Mathematical priority: not first.** The rigid-graph reduction to HSP over \(S_n \wr S_2\), with trivial versus order-two involution hidden subgroup, is already explicit in [A. Sen's 2006 lecture slides](https://qipconference.org/2006/slides/sen.pdf) and later quantum-algorithm lecture material. The pair \(C_4 \sqcup K_1\), \(K_{1,4}\) is a classical smallest cospectral pair ([Waterloo notes, §12.1](https://www.math.uwaterloo.ca/~cgodsil/quagmire/Fields24/pdfs/LA2.pdf)); six vertices is the minimum order of a nontrivial asymmetric graph ([reference](https://algorithm.tamnd.com/asymmetric-graph/)). Degree and walk-trace invariance are standard consequences of graph isomorphism.

**Lean priority: provisional first formalization.** Targeted public GitHub searches found no equivalent formalization of the wreath-product involution-HSP dichotomy. Mathlib's [SimpleGraph maps and isomorphisms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Maps.html) and Atlas Lean's [GraphIsomorphism sigma protocol](https://github.com/facebookresearch/atlas-lean/blob/main/CSLibExt/Crypto/Identification/GraphIsomorphism.lean) are related but do not cover this HSP construction. The manuscript reports Lean 4.36.0 build success, 0 sorry and no custom axioms; collection CI replays the build and axiom audit. Python verification passed locally.

**Scope:** A14 remains Sharp · Open. The Lean source proves the finite-permutation graph action, automorphism coset result, wreath-product action/HSP dichotomy, degree and walk invariance, explicit trace/non-isomorphism certificates, and rigidity of the displayed six-vertex graph. It does not formalize the full minimality claims, the 1-WL procedure, or the characteristic-polynomial bridge from the five initial walk traces. No complete A14 resolution is claimed.


### A12 — Approximate average-case hardness for BosonSampling (2026-12-04)

[Formalization](formalizations/a12-bosonsampling-permanent/). **Mathematical priority: not first.** The permanent identities, row-multilinearity, finite-difference polynomial annihilation and Lipton/Aaronson–Arkhipov self-reduction are established mathematics. The official [A12 entry](https://openquantumproblems.com/p/A12) remains Sharp · Improved; approximate average-case hardness of complex-Gaussian permanents and the robust approximate-sampling reduction remain open. Prior sources include [Aaronson–Arkhipov (2013)](https://arxiv.org/abs/1011.3245), [Lipton self-reducibility notes](https://people.csail.mit.edu/madhu/ST05/scribe/lect13.pdf), and the general-dimensional field-valued permanent formalization of [Romanowicz–Grabowski (2006)](https://doi.org/10.2478/v10037-006-0003-2).

**Lean priority: 🟡 provisional first formalization located for the all-dimension, arbitrary-commutative-ring subset-mixing polynomial expansion and forward-difference self-reduction.** Related Lean precedents include [Eriksson (2026-11-25)](https://airr.science/papers/ARR-2026-16BTPH7EP28MCT91/) (fixed-dimensional permanent, characteristic-two, Ryser and BosonSampling certificates) and [OpenAI Math's four-row permanent formalization](https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/Permanent); neither contains the same all-n, arbitrary-ring finite-difference theorem. No global Lean priority is certified.

**Formalization boundary:** the package proves the recursive permanent identities, subset-mixing expansion, lower-degree forward-difference annihilation, the resulting Lipton self-reduction, the all-dimensional mod-2 collapse over Z, HOM/Hadamard certificates and the universal 2×2 Glynn identity. The general binomial closed form is only proved at order two; the Glynn n=3 check is Python-only; the custom CRing structure has a supplied concrete Z instance. No PGC, complex-Gaussian approximate-hardness theorem, anticoncentration theorem, or complete A12 resolution is claimed.



### A13 — Approximate hardness of random-circuit sampling (2026-12-05)

[Formalization](formalizations/a13-random-circuit-sampling/). **Mathematical priority: not first.** The rational Cayley path and RCS interpolation framework are prior work by [Movassagh](https://arxiv.org/abs/1909.06210), building on the polynomial interpolation framework of [Bouland–Fefferman–Nirkhe–Vazirani](https://arxiv.org/abs/1803.04402). Matrix-product degree closure and LXEB collision-variance algebra are standard. The general polynomial forward-difference annihilation theorem is already in [Mathlib's ForwardDiff.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/ForwardDiff.lean). No new mathematical proof priority is claimed.

**Lean priority: 🟡 provisional first integrated A13-specific formalization found.** Targeted searches of Mathlib4, lean-quantum, Google DeepMind's formal quantum computation library, and this repository found no equivalent integrated A13 package for the Cayley/RCS/LXEB statements. The forward-difference component is prior Lean work and is not claimed as new. Global precedence is not certified.

**Scope and corrections:** The official [A13 entry](https://openquantumproblems.com/p/A13) remains Sharp · Open. The Lean file proves selected algebraic identities and finite certificates, not the approximate average-case hardness or the sampling reduction. The involutory polynomial representative has norm factor (1+t²)²; it becomes unitary after normalization by 1+t² for real t. The two-layer degree-eight certificate is for an unnormalized squared-amplitude polynomial, not a normalized output probability. The Lean source contains three concrete cert_ theorem declarations; its introductory comment's “four certificates” wording is inaccurate. Gemini reported Lean 4.36.0 compilation success; repository CI replays the build and audits 14 named declarations. The independent standard-library Python verifier passed locally.
### MO 504074 — sharp nilpotent-product bound (2026-12-04)

[Paper and formalization archive](papers/mo504074-sharp-nilpotent-products/). **Mathematical priority: 🟡 provisional first.** MathOverflow 504074 was asked on 2025-11-19 and had no answers in the checked snapshot. Targeted searches for the exact title, problem number, formula \(d(k+1)-1\), and matching public code found no equivalent result. [Left to Solve](https://lefttosolve.com/p/mo-504074) still listed the problem as open and without a Lean statement. Lipman–Sathaye (1981) is credited for the regular-ring Briançon–Skoda upper-bound tool; the new contribution is the exact extremal value and recursive nonvanishing cascade.

**Lean priority: 🟡 provisional first for the constructive lower bound and Q2.** The Lean source has no sorry, admit, or custom axiom declarations and reports a successful Lean 4.36.0 build. It proves the all-\(k,d\) lower-bound construction, the strict Q2 improvement, and the concrete \(k=1,d=2\) witness. It does not instantiate the abstract HasBrianconSkoda assumption for \(\mathbb Z[x_1,\ldots,x_k]\), so the exact Q1 upper bound is not fully formalized. Do not describe the package as a complete Lean verification of the exact maximum.


### MO 495690 — Frobenius embedding obstruction (2026-12-04)

[Paper and formalization archive](papers/mo495690-frobenius-embedding/). **Mathematical priority: 🟡 provisional first disproof of the current edited Question 1.** The [MathOverflow question](https://mathoverflow.net/questions/495690) currently has no answers. Richard Lyons and Derek Holt posted comments on 2025-06-04 describing a (7^{1+2}:3) example with a complement of order 6. The question was edited on 2025-06-05 to restrict (C) to the Hall (pi)-subgroup with (pi={rinpi(q^d-1):rge p}). For (p=3,q=7), this restriction gives (|C|=3), not 6, so the earlier comment does not settle the current version. The new family applies to (p=3), every prime (qequiv1pmod3) with ((q-1)_{2'}>3), beginning with (q=19) and (q=31). [Left to Solve](https://lefttosolve.com/p/mo-495690) still reports the problem open, without a Lean statement or activity. Gross (1968), [Some Remarks on Groups Admitting a Fixed-Point-Free Automorphism](https://doi.org/10.4153/CJM-1968-128-5), is relevant background on fixed-point-free automorphisms of class-2 exponent-(p) groups, but does not give this exponent-(q^2) automorphism-order obstruction.

**Lean priority: 🟡 provisional first formalization of the core obstruction.** The Left to Solve catalogue says the problem has not yet been formalized, and targeted GitHub searches for the problem ID and theorem identifiers found no prior public Lean source. The supplied Lean 4.36.0 project has 3,364 lines and 233 theorem declarations, with no sorry/admit or custom axiom declarations; Gemini reports lake build passed. It formalizes the group law and commutator/power identities, the induced automorphism of the alternating algebra, the rank-locus decomposition, the cofactor/Jordan centralizer bound, the fixed-point-free order-3 action, and concrete (q=19,31) counterexamples. The general lifted-root existence, explicit semidirect-product construction, and final faithful-action/embedding reduction are not stated as standalone Lean theorems, so the Lean result is not recorded as a complete end-to-end formalization of the original group-embedding statement.

**Erratum:** the original instance table listed incorrect lifts for (q=37,43,61). The repository copy corrects them to (787pmod{1369}), (1425pmod{1849}), and (1660pmod{3721}), respectively; the Python verifier now checks the corrected values. Question 2 of MathOverflow 495690 is not addressed.


### A10 — Quantum search-to-decision reductions (2026-12-04)

[Scoped Lean-only formalization](formalizations/a10-qma-search-to-decision/). **Mathematical priority: ❌ not first.** The deliverable does not prove or disprove the unrelativized QMA-search-to-QMA-decision reduction. Its classical prefix-fixing self-reduction and dyadic binary search are standard; the prefix-probability construction follows the state-synthesis framework of [Aaronson (2016)](https://arxiv.org/abs/1607.05256); the QMA search-to-decision boundary was studied by [Irani et al. (CCC 2022)](https://doi.org/10.4230/LIPIcs.CCC.2022.5); and [Weggemans (2024)](https://arxiv.org/abs/2408.03986) already constructs local reduced-density-matrix approximations of near-optimal QMA witnesses. The Bell-pair phase/marginal example is standard quantum information. The official [A10 entry](https://openquantumproblems.com/p/A10) remains Sharp · Open.

**Lean priority: 🟡 provisional first formalization of the exact arbitrary-commutative-ring prefix-weight-tree and cleared-denominator telescoping package.** Targeted public GitHub code searches for `A10_QMA_Search_To_Decision`, `treeWeight_telescope`, and `bell_ground_states` found no exact matching artifact. Related Lean projects already formalize quantum states, tensor products, density operators, partial traces and Bell-related structures: [QHilbert](https://github.com/jam-khan/QHilbert), [QICLean](https://github.com/LionSR/QICLean), and [lean-quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum). The claim is restricted to the specific arbitrary-ring prefix-tree identity; no first-ever quantum-information or Bell-state formalization is claimed.

**Scope correction:** `rdmA` is the unnormalized partial trace, so it returns `I₂` for the unnormalized vectors used here; normalized Bell states over `ℂ` have reduced density matrix `I₂/2`. Over characteristic two, `Φ⁺=Φ⁻`; over `ℤ`, their span is an index-two sublattice of the full kernel. The equality of their span with the full two-dimensional kernel requires `2` to be a unit. The theorem `bell_ground_states` proves only that both vectors lie in the kernel. The repository Lean copy corrects the overbroad source comments; the original Drive manuscript is retained unchanged. The package does not formalize QMA verifiers, coherent decision-oracle queries, promise gaps or a witness-synthesis algorithm.

### A27 — Random circuits as pseudorandom unitaries (2026-12-04)

[Scoped Lean-only formalization](formalizations/a27-pseudorandom-unitaries/). **Mathematical priority: ❌ not first.** The single-qubit Pauli 1-design twirl and its failure to be a 2-design are standard results; the frame-potential diagonal cardinality bound for exact unitary designs is established; and the permutation/diagonal semidirect-product identity is the standard monomial-matrix relation. See the [unitary-design cardinality derivation](https://harris-junseo-lee.github.io/assets/pdf/QLCT/QLCT_Lec2.pdf#page=33) and the [2024 monomial-matrix treatment](https://papers.nips.cc/paper_files/paper/2024/file/577cd5863ec73be4e6871340be0936ae-Paper-Conference.pdf#page=4). The official [A27 entry](https://openquantumproblems.com/p/A27) remains Sharp · Open; this work proves no PRU indistinguishability statement.

**Lean priority: 🟡 provisional first formalization of the arbitrary-`StarCRing` finite-list twirl-composition, diagonal frame-potential lower-bound and permutation–phase matrix package.** The Pauli twirl identity is not first: [QudeLeap/Lean-QuantumAlg, `Haar.lean`](https://github.com/QudeLeap/Lean-QuantumAlg/blob/61a6ce5b3818d4c23c1e928d4869f0c6692f0a8b/QuantumAlg/Analysis/Haar.lean) already proves `pauliTwirl_eq` and finite-group twirl properties in a commit dated 2026-10-19. Targeted public Lean-code searches did not locate the same arbitrary-ring / arbitrary finite-list package; the claim is restricted to those additional statements and is not global novelty certification.

**Scope correction:** the manuscript's circuit-count corollary (M \le G^m) omits the choice of qubit pair at each two-qubit gate. With (G) gate choices and (inom n2) possible pairs, the description-count bound is ((G\binom n2)^m). The frame-potential theorem applies to exact designs and does not itself establish computational pseudorandomness. The Python script passed its finite checks, but it does not independently test the Hilbert–Schmidt conjugation-invariance theorem.

