# Complete Resolution of Duchi's $m=4$ Noncommutative AM–GM Conjecture under the Squared Frobenius Norm

**Author:** Ximing Wang  
**Status:** Provisional original research preprint (`paper.tex`, `pdflatex` 0 errors); **未形式化 (not formalized in Lean 4; no CI badge)**.  
**O.W.L. Rating:** 🐈 **E** (provisional 87) — see [RATING.md](RATING.md).

## Main Results

We completely resolve Duchi's norm-inside-expectation noncommutative AM–GM conjecture (COLT 2012; Israel–Krahmer–Ward *Linear Algebra Appl.* 2016; Georgiev–Gómez-Serrano–Tao–Wagner `arXiv:2511.02864v3` Sec. 28) at order $m = 4$ under the squared Frobenius (Hilbert–Schmidt) norm $\|\cdot\|_F^2$ for **all tuple lengths $n \ge 4$**, **all matrix dimensions $d \ge 1$**, and **all general (arbitrary-rank) complex positive semidefinite matrices** $A_1,\dots,A_n \in \mathbb{C}^{d \times d}$:

1. **Theorem 1.1 (All $n \ge 5$, General Complex Hermitian Matrices):** For every $n \ge 5$, every $d \ge 1$, and all complex **Hermitian** matrices $A_1,\dots,A_n \in \mathbb{C}^{d \times d}$ (positivity is completely unnecessary),
   $$(n-1)(n-2)(n-3)\sum_{a,b,c,e=1}^{n} \|A_a A_b A_c A_e\|_F^2 \;\ge\; n^3 \sum_{\substack{a,b,c,e=1 \\ \text{distinct}}}^{n} \|A_a A_b A_c A_e\|_F^2.$$
   Proved via an explicit, zero-slack, dimension-free degree-4 trace ncSOS identity across 8 $S_n$-isotypic Hermitian/skew-Hermitian blocks with explicit rational $n$-parametric Gram matrices $G_b(n) \in \mathbb{Q}(n)^{m_b \times m_b}$, certified by exact rational Sylvester minors at $n = 5$ and exact Sturm real-root isolation ($r_{\max} \approx 5.944552 < 6$) for all $n \ge 6$.

2. **Theorem 1.2 ($n = 4$, General Full-Rank Complex PSD Matrices):** For $n = 4$, every $d \ge 1$, and all complex PSD matrices $A_1,A_2,A_3,A_4 \succeq 0$, $6 S_{\mathrm{all}}(A) \ge 64 S_{\mathrm{dist}}(A)$ holds via an explicit, zero-slack, dimension-free PSD-weighted degree-4 trace ncSOS identity combining 14 degree-4 blocks (max size 4) with just 4 scalar $1 \times 1$ PSD-sandwich terms ($\frac{1}{4}, 13, \frac{21}{4}, 109$) of the form $\|A_i^{1/2} F_3(A) A_i^{1/2}\|_F^2$, with exact rational entries (max denominator $576$) certified by exact rational Sylvester minors.

3. **Theorem 1.4 (Sharp $n = 4$ Positivity Dichotomy):** At $n = 4, d = 3$, the entrywise-nonnegative real symmetric indefinite matrices $A_1 = E_{12}+E_{21}$, $A_2 = E_{13}+E_{31}$, $A_3 = E_{23}+E_{32}$, $A_4 = \sqrt{2/3}\,I_3$ yield $S_{\mathrm{all}} = 4096/27$, $S_{\mathrm{dist}} = 16$, and exact relative violation $(6 S_{\mathrm{all}} - 64 S_{\mathrm{dist}})/(64 S_{\mathrm{dist}}) = -1/9 < 0$, proving positivity is strictly necessary at $n = 4$ yet unnecessary for all $n \ge 5$.

## All-order local extension (December 18)

For every sampling length `m ≥ 2`, the squared-Frobenius inequality holds in an explicit, dimension-free neighborhood of a common positive definite mean. At a scalar mean, relative operator-norm radius `1/(5m)` suffices. The exact quadratic term is nonnegative even at indefinite means; for invertible means its flat directions have an explicit nonnegative quartic term.

Cycle-edge matrices supply indefinite counterexamples at `n = m ≥ 3` and `n = m + 1, m ≥ 9`; they do not give PSD counterexamples. See Section 6 and the [independent exact replay](verify_local_orders.py).

## Global all-order spin-factor extension (December 18)

For every `n ≥ m ≥ 2`, the inequality holds globally for orthogonal Clifford generators with individual PSD parameters, and for equicorrelated Clifford generators with arbitrary nonnegative scales. The latter includes negative correlations down to `−1/(n−1)` and singular inputs. The proof uses cone positivity to control the contribution of each repeated label, even when the two-state recurrence itself has a negative entry. See Section 7 and the [exact spin-factor replay](verify_clifford_orders.py).

## Unequal-boost spin factors with nonconstant correlations

Section 8 proves the all-order inequality for ordered unequal boosts and nonnegative Gram profiles with genuinely nonconstant pairwise correlations. A separated expansion of the spin recurrence reduces the proof to nested suffix sampling. The inequality is strict if a nonzero spin term has profile norm below one. See the [exact ordered-profile replay](verify_ordered_profiles.py).


## All-order backtracking loss for general PSD families (December 24)

The [supplement](backtracking-losses/paper.pdf) derives a dimension-free nonlinear recurrence for distinct-index squared-Frobenius sums using the minimum positive squared eigenvalue, the sum of squared operator norms, and the extremal eigenvalues of the sum of squares. It provides a closed sufficient test for noncommuting, singular, weighted, full-rank, tight and nontight tuples. For arbitrary tight self-adjoint projection families of average rank at most half the ambient dimension it proves order five for all tuple lengths at least seven; at average rank at most one third it proves orders five and six for all admissible lengths. The proof uses a two-step return-to-support Cauchy–Schwarz estimate and an exact concave ratio optimization. [LaTeX](backtracking-losses/paper.tex) · [independent exact verifier](backtracking-losses/verify.py) (7,038 ratio/multiplier cases, 32 PSD tuples, 32,320 distinct words, 160 order controls). The original unsquared-norm conjecture and arbitrary PSD orders above four remain open.


## Order five for all unit-norm tight frames (December 24)

[PDF](order-five-tight-frames/paper.pdf) · [TeX](order-five-tight-frames/paper.tex) · [exact replay](order-five-tight-frames/verify.py). The two previously missing rank-one tight-frame cases in complex dimension two, n=5 and 6, follow from the Bloch Gram rank-three moment bound, a cubic entry estimate and exact simple-path identities. Strict bounds S5<=275145/38912<15/2 and S5<=65872/1875<45, respectively. Combined with the backtracking theorem, every finite complex unit-norm tight frame satisfies the squared-Frobenius comparison at order five for all admissible lengths. The proof does not establish arbitrary PSD order five or the unsquared problem. 301 exact examples, 234475 distinct words and 5618 arithmetic checks. Lean pending.

## Independent Replay

```bash
python3 verify_all.py
python3 verify_local_orders.py
python3 verify_clifford_orders.py
python3 verify_ordered_profiles.py
```

Requires only `sympy` and `numpy` (zero external solver or data files). The original three suites verify the symbolic trace identities, rational Sylvester/Sturm certificates, and the indefinite counterexample. The all-order audit additionally checks 96 exact matrix-polynomial recurrences, 18,125 scalar kernel cases, 231 cycle cases, and 25 small noncommuting tuples. The spin-factor audit checks 16,800 exact words, 120 complete weighted sampling comparisons, and 11,208 direct integer Clifford matrix products. The ordered-profile replay adds 57 complete cases with nonconstant correlations and 54,756 exact words.

## Scope & Open Directions

- **Not formalized in Lean 4** (`未形式化`); no Lean CI workflow or badge is claimed.
- General Schatten $p$-norms ($p \ne 2$), operator norm at $m = 4$, and arbitrary PSD tuples at $m \ge 5$ outside the proved local, spin-factor and backtracking sufficient regimes remain open.


## Sixth-order tight frames and arbitrary-order large redundancy (December 24)

[PDF](order-six-tight-frames/paper.pdf) · [LaTeX proof](order-six-tight-frames/paper.tex) · [finite interval certificate](order-six-tight-frames/verify_small.js) · [tail polynomial](order-six-tight-frames/verify_tail.js) · [independent identity replay](order-six-tight-frames/verify_identities.js). Explicit sufficient large frame length for every fixed order and dimension, plus sixth-order comparison for every complex qubit unit-norm tight frame with n≥8. The previous theorem handles dimension≥3, leaving only qubit n=6,7 in order six. Two simultaneous return losses with optimized cubic bound and rational partition into 7,168 intervals close n=8–14, and a loop-free collision polynomial proves n≥15. 25 exact Bloch cases and 1,530,420 partial words confirm the path identities. Squared Frobenius only; arbitrary PSD and the unsquared problem still open. Lean pending; PDF compiled.

## Order six: the seven-vector qubit case (December 25)

[PDF](order-six-seven-vector/paper.pdf) · [TeX](order-six-seven-vector/paper.tex) · [continuous moment certificate](order-six-seven-vector/verify_seven.js) · [independent path identity replay](order-six-seven-vector/verify_identities.js). Exact five-position partition-lattice formula, tighter trace and weighted-triangle moment bounds, and 32,768 outward rational boxes prove $S_6<145<157.5$ for every complex qubit unit-norm tight frame with seven vectors. The independent replay checks 9 quotient patterns, 214 integer matrices, and 1,239,840 simple paths. At this stage the only remaining unit-norm tight-frame case at order six was dimension two, length six; general PSD higher orders and the unsquared norm are not resolved. No Lean formalization.

## Complete order-six tight-frame sampling (December 25)

[PDF](order-six-triple-partition/paper.pdf) · [TeX](order-six-triple-partition/paper.tex) · [exact replay](order-six-triple-partition/verify.py). A direct triple-partition bound applies to every symmetric zero-diagonal weighted regular matrix with entries in [0,1]. Sharp six-vertex row-sum-two bound S6≤12, equality precisely the unit six-cycle; qubit overlap matrices cannot attain it. Thus the last qubit n=6 case satisfies S6<12<22.5, and n=7 improves to 7875/64. Together with prior supplements this proves the squared-Frobenius order-six comparison for **all complex unit-norm tight frames**. General PSD higher orders and unsquared comparison remain open. 431 exact scaled matrices, 14,350,320 ordered sextuples; Lean pending.


## Seventh-order tight frames, two remaining qubit lengths (December 25)

[PDF](order-seven-alternating-path/paper.pdf) · [TeX](order-seven-alternating-path/paper.tex) · [exact polytope/tail](order-seven-alternating-path/verify.py) · [dyadic collision certificate](order-seven-alternating-path/refine.cpp) · [independent audit](order-seven-alternating-path/audit.py). At that stage on December 25, order seven was proved for all complex unit-norm tight frames except qubit lengths 11 and 12; all dimensions >=3. Order eight proved for d>=4 and d=3 at lengths 8,9 and >=42. New 3x4 alternating weighted Hamiltonian path bound via Motzkin-Straus outer polytope (38,760 active sets, 39 vertices, 59,319 triples, max 288), convex projection cut moments (8 Bernstein boxes), refined collision diagonal/crossing moment bounds (109,746+2,083+901+447+303+176+113 outward dyadic boxes, sanitizer clean), exact 15-box spectral and shifted tail polynomials. Independent 40 exact Bloch frames, 23,105 matrix/partition identities, 320 cycle paths. Prior order-six triple partition, backtracking and collision tail credited. No general PSD higher-order or unsquared conjecture, no O gate or formalization.

## Complete seventh-order squared-Frobenius tight frames (December 25)

[PDF](order-seven-complete/paper.pdf) · [TeX](order-seven-complete/paper.tex) · [exact finite verifier](order-seven-complete/verify.py) · [lattice control path bound](order-seven-complete/grid.cpp) · [third-intersection dyadic certificate](order-seven-complete/triple.cpp) · [independent exact graph audit](order-seven-complete/audit.py). Both previously remaining qubit lengths 11 and 12 are now proved. For n=11 a 3,410-control lattice convexification in 192 orbits proves alternating path constant 0.0381 and squared comparison ratio ≤5847842/5859375<1. For n=12 three integer collision certificates over all 203 partitions combine pair upper moments with rank-three homomorphism lower bounds; all 609 constraints pass, 43,205 outward interval boxes cover the full eigenvalue simplex, and 136 exact graph sums independently pass. Hence order seven is complete for **all complex unit-norm tight frames**. Earlier eighth-order partial regimes unchanged. No arbitrary PSD higher-order or unsquared claim, no Lean; provisional E/87 retained.

## Eighth-order qubit tight frames at n≥18 (December 25)

[PDF](order-eight-qubit-tail/paper.pdf) · [TeX](order-eight-qubit-tail/paper.tex) · [exact partition verifier](order-eight-qubit-tail/verify8.py) · [spectral intervals](order-eight-qubit-tail/order8.cpp) · [tail polynomials](order-eight-qubit-tail/tail8.py) · [independent graph audit](order-eight-qubit-tail/audit8.py). Proves every complex dimension-two unit-norm tight frame of length ≥18 at order eight. In n=18–30, 18,417 exact partition inequalities and 125,401 dyadic boxes cover the full Bloch simplex; 31–41 exact 22 Bernstein intervals, n≥42 positive shifted polynomial. New five-vertex quotient graph lower bounds independently replayed via 156 exact integer sums. Remaining qubit n=8–17 and d=3 n=10–41; earlier d≥4 and d3 n8,9,≥42 hold. E/87 retained, arbitrary PSD and unsquared scope not resolved, Lean pending.

## Eighth-order qutrit tight frames at n≥17 (December 25)

[PDF](order-eight-qutrit-tail/paper.pdf) · [TeX](order-eight-qutrit-tail/paper.tex) · [exact partition and rational verifier](order-eight-qutrit-tail/verify.py) · [fixed coefficient arrays](order-eight-qutrit-tail/certs.txt) · [independent graph audit](order-eight-qutrit-tail/audit.py). New local spectral return bounds, pointwise tight-frame overlap lower bound, sharpened affine pair and quotient-cycle lower bounds eliminate spectrum parameters by nonnegative trace coefficients. 10,524 exact partition inequalities cover n=17–28, positive shifted polynomial n≥29; independent 1,737 pair upper bounds and 156 graph sums. Every dimension-three unit-norm tight frame at n≥17 is now covered. Eighth-order unsolved tight-frame cases at this stage: dimension three lengths 10–16 and dimension two 8–17. Not arbitrary PSD or unsquared. E/87 retained; Lean pending.

## Eighth-order qutrit tight-frame lengths 14–16 (December 25)

[PDF](order-eight-qutrit-short/paper.pdf) · [TeX](order-eight-qutrit-short/paper.tex) · [exact verifier](order-eight-qutrit-short/verify_short.py) · [rational bisection certificates](order-eight-qutrit-short/short_certs.json) · [independent frame audit](order-eight-qutrit-short/audit_short.py). Fixing local spectral mass at the constant eigenvector and eliminating the -q mass gives two-sided return bounds from divided differences. Variance and extremal-eigenvalue moment bounds close the three lengths with 21 certified boxes, 18,417 exact word inequalities, and 1,737 independent pair checks on rational tight frames. At this stage all qutrit lengths ≥14 and 8,9 hold. No arbitrary PSD or unsquared claim; E/87 retained, Lean pending.

## Eighth-order qutrit tight-frame length 13 (December 25)

[PDF](order-eight-qutrit-thirteen/paper.pdf) · [TeX](order-eight-qutrit-thirteen/paper.tex) · [exact verifier](order-eight-qutrit-thirteen/verify13.py) · [integer certificates](order-eight-qutrit-thirteen/cert13.json) · [exact row optimizer](order-eight-qutrit-thirteen/rowbounds.py) · [independent audit](order-eight-qutrit-thirteen/audit13.py). Traceless rank-one qutrit covariance restricts every spectral deviation by sqrt(27/35) times T; exact capped row-cubic bounds, diagonal spectral coupling and signed trace moment intervals close n=13. 62 boxes and 54,374 integer word inequalities, minimum gap >19/10^6. 984 exact pair checks, 61,533 mesh row checks and 1,680 traceless fourth-power identities. All qutrit lengths ≥13 and 8,9 now hold; remaining d3 lengths 10–12 and d2 lengths 8–17. E/87 retained, no arbitrary PSD or unsquared claim; Lean pending.

## Eighth-order qubit tight-frame length 17 (December 25)

[PDF](order-eight-qubit-seventeen/paper.pdf) · [TeX](order-eight-qubit-seventeen/paper.tex) · [exact replay](order-eight-qubit-seventeen/replay17.py) · [compressed certificate](order-eight-qubit-seventeen/cert17aff.jsonl.gz) · [independent frame audit](order-eight-qubit-seventeen/audit17_frame.py). A weighted Bessel restriction on the symmetric trace-free Bloch third tensor, anisotropic crossing bounds, higher quotient graph intersections and dependency-preserving dyadic affine arithmetic close n=17. 138 full-domain nonempty spectral boxes, 121,026 integer word inequalities, min gap >50349/10^9; 52,052 independent exact event comparisons on 14 frames and 64,274 affine arithmetic controls. Eighth-order range now d≥4, d3 lengths 8,9 and ≥13, d2 lengths ≥17; remaining d3 n=10–12 and d2 n=8–16. E/87 retained, no arbitrary PSD higher-order, unsquared, Lean or external acceptance claim.

## Eighth-order qubit tight-frame length 8 (December 25)

[PDF](order-eight-qubit-eight/paper.pdf) · [TeX](order-eight-qubit-eight/paper.tex) · [exact directed enumeration](order-eight-qubit-eight/directed_bound.cpp) · [independent DP audit](order-eight-qubit-eight/audit_directed.cpp). Sharp reciprocity-penalized directed Hamiltonian path inequality S+12R≤368 for all loop-free 8×8 real matrices with row sums 3 and entries in [0,1]. The proof uses separate row affinity, 1,944,735 symmetry-reduced six-row prefixes, 974,306,944 partial paths, and exact optimization of the final two rows. Independent 367,500 DP comparisons and sanitizer replay PASS. Symmetric row-regular path sum ≤2144/7<315; qubit Bloch covariance improves to ≤288<315, closing n=8. Order-eight d2 n=8 and ≥17, d3 n=8,9 and ≥13, d≥4. Remaining d2 n=9–16, d3 n=10–12. E/87 retained, no general PSD higher-order, unsquared, Lean or external acceptance claim.

## Eighth-order qubit tight-frame length 9 (December 25)

[PDF](order-eight-qubit-nine/paper.pdf) · [TeX](order-eight-qubit-nine/paper.tex) · [mixed-degree enumeration](order-eight-qubit-nine/mixed_bound.cpp) · [exact maxima](order-eight-qubit-nine/mixed_certificate.json) · [Bernstein expectation verifier](order-eight-qubit-nine/mix_expect.py) · [full replay](order-eight-qubit-nine/replay.sh). Mixed integral degree 2/3/4 directed reciprocity penalty with 15 exact maxima, monotone upper table, and independently rounded degree-mixture bound over 240 exact rational Bernstein cases. 79,147,227 accepted canonical prefixes, 37,149,734,590 partial paths, 640,332 independent exact DP comparisons. Largest Bernstein coefficient 295642/625<474; induced-submatrix sum gives S8≤2754<2835. Eighth-order d2 lengths 8,9 and ≥17, d3 lengths 8,9 and ≥13, and d≥4. Remaining d2 n=10–16 and d3 n=10–12. E/87 retained; no arbitrary PSD higher-order, unsquared, Lean or external acceptance claim.


## Eighth-order qubit tight-frame length 10 (December 25)

[PDF](order-eight-qubit-ten/paper.pdf) · [source](order-eight-qubit-ten/paper.tex) · [exact table](order-eight-qubit-ten/triangle_certificate.json) · [Bernstein verification](order-eight-qubit-ten/ten_expect.py) · [independent DP audit](order-eight-qubit-ten/audit_tri.cpp). December 25 qubit length ten proved via directed triangle and reciprocity penalty, exact 45-maxima table, 142101850 canonical prefixes, 61523498372 partial paths, 813 Bernstein boxes (minimum 167/20), and 640332 independent DP completions. Strict bound 13940<14175. Remaining d2 n11–16, d3 n10–12. Six components re-evaluated and retained 22/22/15/15/8/5, E/87. No unrestricted PSD higher-order or unsquared claim, Lean pending.


## Eighth-order qubit length eleven: covariance criterion (December 25)

[PDF](order-eight-qubit-eleven-covariance/paper.pdf) · [exact maxima](order-eight-qubit-eleven-covariance/exact5_certificate.json) · [finite verifier](order-eight-qubit-eleven-covariance/cert11smaller.cpp). Eleven-vector qubit eighth-order conditional theorem: F=tr(M²)≥2461/50 gives mean distinct eight-path bound 714651413/2268750<315. Five-degree directed triangle/reciprocity envelope verified with 324 exact maxima, 495 upper degree profiles, 337752680 canonical prefixes, 191118655242 partial paths, 1601565 independent DP checks, 824 Bernstein boxes and 3374344 exact dyadic boxes. Small-covariance n11 remains open; E/87, Lean pending.


## Eighth-order qubit length eleven complete, length twelve high covariance (December 25)

[PDF](order-eight-qubit-eleven-complete/paper.pdf) · [exact profile certificate](order-eight-qubit-eleven-complete/g2_certificate.json) · [finite verifier](order-eight-qubit-eleven-complete/g2cert.cpp) · [independent signed DP audit](order-eight-qubit-eleven-complete/audit_g2.cpp). Complete eleven-vector eighth-order qubit sampling via new separately affine directed imbalance penalty. Corrected signed last-row optimizer: 57 exact degree maxima, 169782534 canonical prefixes and 71757440420 partial paths, 1601565 independent DP checks. 495 rigorous upper table entries via exact row deletion/addition and monotone hull; 837 Bernstein boxes and 929488 exact dyadic boxes, 3960 independent subset moment checks; S8 mean <=84659/270<315. Extended triangle envelope to s<=4 (3824200 exact boxes), also proving twelve-vector qubit case for covariance F>=95, mean bound 1247011/3960<315. Remaining d2 n12 low-covariance and n13–16, d3 n10–12. E/87 retained; no general PSD higher-order, unsquared, Lean or external acceptance.

## Eighth-order twelve-vector qubit: improved covariance criterion (December 25)

[PDF](order-eight-qubit-twelve-covariance/paper.pdf) · [exact Bernstein replay](order-eight-qubit-twelve-covariance/small.py) · [finite interval certificate](order-eight-qubit-twelve-covariance/cert.cpp) · [global rational check](order-eight-qubit-twelve-covariance/verify_global.py). New exact quadratic envelope J'≤273+20s²+5s⁴; strict n12 squared-Frobenius sampling for F>87.3633107… (exact root in PDF), improving F≥95. 820 Bernstein terminal boxes, 773630 exact dyadic boxes, zero failures, rational global identity. No full n12 or general PSD/unsquared claim. E/87 and six components retained; Lean pending.

## Eighth-order twelve-vector qubit: near-isotropic covariance interval (December 25)

[PDF](order-eight-qubit-twelve-near-isotropic/paper.pdf) · [exact normal forms](order-eight-qubit-twelve-near-isotropic/normal_forms.json) · [pointwise proof checks](order-eight-qubit-twelve-near-isotropic/pointwise.py) · [independent DP audit](order-eight-qubit-twelve-near-isotropic/audit_grouped.py). Exact colored quotient reduction with 877 surviving partitions, 106 nonzero normal forms, signed triangle/loop grouping and independent direct DP verification proves the distinct-eight path bound 33037037698627711/212336640000<155925 for 48≤F≤41667/800 (52.08375) at qubit length twelve. 46,368 rational mesh checks and 171,673 mapped assignments on each of six rational frames. Complements high F>87.3633107…, middle remains. E/87 retained, no general PSD/unsquared, Lean or external claim.

## Eighth-order qubit lengths 13–16: near-isotropic intervals (December 25)

[PDF](order-eight-qubit-near-isotropic-13-16/paper.pdf) · [exact reducer](order-eight-qubit-near-isotropic-13-16/general_colored.py) · [normal forms](order-eight-qubit-near-isotropic-13-16/general_normal_forms.json) · [independent audit](order-eight-qubit-near-isotropic-13-16/audit_general.py). General-length colored quotient algebra proves strict squared-Frobenius eighth-order qubit sampling in four low-covariance intervals: n13 F≤141761/2400, n14 F≤10889/150, n15 F≤177/2, n16 F≤63521/600, each with F≥n²/3. Exact 106 forms per length, 2,788,144 mapped core assignments and 13,536 independent multiplication identities on eight rational frames; all strict certificates pass. Higher covariance in those lengths remains. E/87 unchanged, no unrestricted PSD/unsquared, Lean, external recognition.

## Eighth-order qubit length 16: adaptive spectral center (December 25)

[PDF](order-eight-qubit-sixteen-adaptive-center/paper.pdf) · [exact reducer](order-eight-qubit-sixteen-adaptive-center/adaptive_center.py) · [independent DP audit](order-eight-qubit-sixteen-adaptive-center/audit_adaptive.py). Adaptive-center spectral algebra proves n16 strict eighth-order squared-Frobenius sampling whenever lambda_max(M)≤847/100, with exact bound 65323983570707596811737/16128000000000000<4054050. 106 exact normal forms; independent four-frame direct DP replay with 1,937,284 mapped assignments and 8,192 identities. This covers additional spectra beyond the low-covariance interval; unrestricted n16 remains open. E/87 retained, Lean pending.

## Eighth-order qubit lengths 12–16: signed colored graphs and bipolar bounds (December 25)

[PDF](order-eight-qubit-signed-bipolar/paper.pdf) · [TeX](order-eight-qubit-signed-bipolar/paper.tex) · [exact verifier](order-eight-qubit-signed-bipolar/verify.py) · [certificates](order-eight-qubit-signed-bipolar/certificate.txt) · [independent frame audit](order-eight-qubit-signed-bipolar/audit_new.py). Signed Bernstein grouping of 106 colored normal forms (62 positive-color polynomial groups), spectral/trace/cycle-forest bounds, and independent high-eigenvalue sign-block matching prove expanded strict eighth-order qubit sampling intervals. F caps n12–16: 2643/50, 41369/600, 268/3, 225/2, 418/3. Low maximum-eigenvalue caps n13–16: 27/4, 35/4, 52/5, 239/20; high thresholds 2289/200, 7628/625, 332/25, 70729/5000. Exact 20 spectral-shell certificates, five covariance cases and four high thresholds; nine grouped frames, 2,959,817 mapped assignments, 14,688 kernel checks and four high-spectrum direct DP audits. Intermediate spectra, unrestricted PSD and unsquared claims remain open. No Lean or external acceptance. E/87 retained.


## Eighth-order qutrit lengths 10–12: entry-capped spectral regimes (December 25)

[PDF](order-eight-qutrit-entry-capped/paper.pdf) · [TeX](order-eight-qutrit-entry-capped/paper.tex) · [exact certificate](order-eight-qutrit-entry-capped/verify.py) · [independent path audit](order-eight-qutrit-entry-capped/audit.py). December 25: complementary PSD Gram entry cap C_ij≤min(1,H(1−2/n)−1/3) and entry-scaled signed colored quotient grouping prove new independent strict order-eight qutrit regimes at n10–12. For V=tr(S−nI/12)^2 the caps are 5/54, 1369/6750, 289/750; for h=lambda_max(S) the caps are 23/25, 53/50, 131/100. Six rational certificates, 937,365 independent mapped assignments and 11,362 matrix-product identities. Intermediate and high spectra remain unresolved; no general PSD or unsquared claim, Lean or external acceptance. Six axes re-evaluated (22/22/15/15/8/5), provisional E/87 retained.


## Eighth-order qutrit length 12: high covariance (December 25)

[PDF](order-eight-qutrit-high-covariance/paper.pdf) · [exact arithmetic](order-eight-qutrit-high-covariance/verify.py) · [48-frame DP](order-eight-qutrit-high-covariance/audit.py). December 25: a principal-eigenmatrix variance identity forces a near 4+8 block split for qutrit n12 when h≥38341/10000. Cross fidelity W≤32277/20000, first-crossing coefficient K=2472279732/456533, and the already verified directed eight-vertex bound imply S8≤2969923421063/326095000<246400/27. Independent exact DP across 48 high-spectrum tight frames validates crossing and noncrossing counts. Also universal h≤28/9 and h≤31/9 for lengths 10 and 11 via fractional mass variance. New high-spectrum case only; intermediate spectra remain, no unrestricted PSD/unsquared or Lean claim. Six evidence axes re-evaluated, 22/22/15/15/8/5 unchanged, E/87 provisional.


## Eighth-order qutrit lengths 10–12: refined high-spectrum bounds (December 25)

[PDF](order-eight-qutrit-refined-high-spectrum/paper.pdf) · [TeX](order-eight-qutrit-refined-high-spectrum/paper.tex) · [exact interval certificate](order-eight-qutrit-refined-high-spectrum/verify.py) · [independent DP](order-eight-qutrit-refined-high-spectrum/audit.py). Refined high-spectrum qutrit sampling: the strict squared-Frobenius eighth-order inequality holds when n/3−h≤19/80, 533/2000, 189/1000 at n10,11,12 respectively; universal h≤n/3−(2n+1)/(9n) for n not divisible by 3. An explicit eleven-vector tight frame has h≥2299/675. Exact off-diagonal cancellation and prefix-aware first-crossing bounds, 33,317 retained rational intervals, 25,385 excluded intervals, 29 exact matrix DP controls and 1,051,688 weighted transitions. Intermediate spectra and unrestricted PSD/unsquared remain open; no Lean or external acceptance claim. Six dimensions reassessed 22/22/15/15/8/5, provisional E/87 retained.

## Eighth-order qubit lengths 13–16: anchored paths (December 25)

[PDF](order-eight-qubit-anchored-path/paper.pdf) · [TeX](order-eight-qubit-anchored-path/paper.tex) · [certificate](order-eight-qubit-anchored-path/verify.py) · [audit](order-eight-qubit-anchored-path/audit.py). Principal-axis row caps and anchored path bounds prove expanded strict high-covariance eighth-order qubit regions for n13–16: h≥10.930248, 12.05445, 12.72, 14.017672, respectively, strictly improving 11.445, 12.2048, 13.28, 14.1458. Nonempty new intervals witnessed by exact tight frames. Exact rational recursion with 75,456 cached states and 13,124 matching choices; 16 independent matrices and 11,446,292 exact weighted transitions. Middle regions still open; no unrestricted PSD, unsquared, Lean or global priority claim. Six scores remain 22/22/15/15/8/5, provisional E/87.
