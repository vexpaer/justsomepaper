# O.W.L. reassessment — 2026-12-18

**Current:** 🐈 **E** / 87 (provisional; see latest reassessment)  
**Previous O / 92:** preserved in [prior ratings](https://github.com/vexpaer/justsomepaper/blob/b60e36a8a1ba1f7c804b40eb4677d824600dfaf5/ratings.json).

Current component scores (difficulty / originality / importance / reach / history / method): **22 / 22 / 15 / 15 / 8 / 5**.

The dimension-free order-four theorem remains the main contribution. The all-order local neighborhood, its exact quadratic and flat-direction quartic formulas, the indefinite cycle obstruction, and a global proof for orthogonal and equicorrelated spin families add genuine scope, but do not resolve arbitrary PSD tuples for orders five and higher or other Schatten norms. The evidence supports the existing E grade rather than O: the specialist difficulty, the original certificates, and theoretical reach remain substantial, whereas the general problem's importance and history cannot be transferred to these restricted classes. The new spin-factor proof covers singular and negatively correlated inputs, but does not change the unrestricted scope or the established evidence gates. The ordered-profile theorem further removes a common spectrum and constant pairwise correlations in an explicit nonnegative chamber, via separated spin coefficients and nested suffix sampling. Its [exact replay](verify_ordered_profiles.py) covers 54,756 words. The project remains E/85, as the unrestricted PSD problem and evidence gates are unchanged. These supplements do not enlarge the original ncSOS claims. The [m=4 replay](verify_all.py), [local-order replay](verify_local_orders.py), and [spin-factor replay](verify_clifford_orders.py) were independently run. No Lean formalization or external publication is claimed.

See the [historical cross-project audit](../../docs/owl-rerating-2026-12-13.md) and [current manuscript](paper.tex).


## Reassessment — 2026-12-24

The [backtracking supplement](backtracking-losses/paper.tex) proves a dimension-free recurrence for general PSD distinct-product sums, giving new higher-order sufficient regimes and complete order-five/six coverage for specified tight projection families. Exact 32-tuple replay and ratio optimization checks support the new claims. The original proof remains intact. The specialist E gate remains satisfied; the unrestricted order-five-plus squared variant and actual unsquared-norm conjecture remain unresolved. The restricted extension does not reach the independent O significance gate. Reassessment retains all six component scores (22/22/15/13/8/5), total E/85. No Lean or external publication is claimed.


## Reassessment — completing order-five tight frames

Exact rank-one qubit treatment closes n=5,6 and establishes the squared comparison for every unit-norm tight frame. The new analytic moment bound adds meaningful scope to the backtracking theorem but does not establish arbitrary PSD order five, so six component scores remain 22/22/15/13/8/5, E/85 provisional. [Proof](order-five-tight-frames/paper.tex) · [replay](order-five-tight-frames/verify.py). No Lean or external publication claim.


## Reassessment — order six and all-order large redundancy

**Provisional E / 86** (22 difficulty, 22 originality, 15 importance, 14 reach, 8 history, 5 methodology). Reach +1: the new all-order guarantee for arbitrary fixed order and dimension at sufficient redundancy, and order-six proof for qubit lengths at least eight, genuinely extend the completed fifth-order scope. The two small qubit lengths remain open, as do arbitrary PSD higher orders and the unsquared conjecture. No O gate, Lean or new PDF claim. [Proof](order-six-tight-frames/paper.tex) · [exact certificate](order-six-tight-frames/verify_small.js) · [tail](order-six-tight-frames/verify_tail.js).

## Reassessment — seven-vector qubit closure (December 25)

The [seven-vector supplement](order-six-seven-vector/paper.pdf) closes one of the two residual order-six cases using the exact five-path identity and a 32,768-box rational certificate. The six-dimensional score vector remains 22/22/15/14/8/5, provisional E/86: this strengthens the restricted sixth-order tight-frame theorem without settling general higher-order PSD or the unsquared problem. Both sixth-order supplements have now been compiled and their first-page authorship and render checked. No Lean or external acceptance claim.

## Reassessment — complete sixth-order tight frames (December 25)

**Provisional E / 87**, component scores 22/22/15/15/8/5. Reach +1 for completion of the sixth-order unit-norm tight-frame theorem across all admissible dimensions and lengths and the reusable sharp weighted path bound; no O-gate increase since arbitrary PSD higher orders and the unsquared conjecture remain unresolved. Proof and 431 exact matrix replays verified. [New PDF](order-six-triple-partition/paper.pdf). No Lean or external acceptance.


## Reassessment — near-complete seventh-order tight frames (December 25)

Reassessed after verifying the new [seventh-order supplement](order-seven-alternating-path/paper.pdf). The alternating-path polytope and refined collision moments extend the scope to every seventh-order tight frame except qubit lengths eleven and twelve, and specified eighth-order regimes. The six evidence scores remain 22/22/15/15/8/5, provisional E/87. Substantive additional scope within existing reach and method calibration, not evidence beyond the anchors or of an O-level resolution. No general PSD higher-order, unsquared, Lean, or external acceptance claim.

## Reassessment — complete seventh-order tight frames (December 25)

The [completion supplement](order-seven-complete/paper.pdf) proves the final two qubit lengths by exact lattice control and positive rank-three collision bounds, giving all complex unit-norm tight frames at order seven. The 609 exact word-partition inequalities and 43,205 full-simplex intervals are independently checked; no general PSD higher-order or unsquared solution has been established. Reassessed against current policy: scores remain 22/22/15/15/8/5, provisional **E/87**. No Lean or external acceptance claim.

## Reassessment — eighth-order qubit lengths ≥18 (December 25)

The [eighth-order qubit supplement](order-eight-qubit-tail/paper.pdf) closes an infinite new length range with exact 18,417 partition inequalities, 125,401 spectral boxes, 156 independent graph sums and a shifted tail polynomial. Remaining eighth-order qubit small lengths and d=3 intermediate lengths, arbitrary PSD higher orders, and the unsquared conjecture not resolved. The six scores remain 22/22/15/15/8/5, provisional **E/87**. Lean pending; no new O gate or external claim.

## Reassessment — eighth-order qutrit lengths ≥17 (December 25)

The [qutrit supplement](order-eight-qutrit-tail/paper.pdf) extends the dimension-three range with exact nonnegative trace coefficients and 10,524 partition constraints, independently checked graph sums and a positive tail polynomial. Remaining tight-frame small-length cases, arbitrary PSD higher orders and unsquared remain unresolved. Six evidence scores re-evaluated, unchanged 22/22/15/15/8/5, provisional **E/87**. No Lean/external acceptance claim.

The [qutrit short-length supplement](order-eight-qutrit-short/paper.pdf) proves n=14–16 by fixed spectral mass elimination and exact variance/maximum boxes. 18,417 exact word inequalities and 1,737 independent pair checks. Remaining qutrit 10–13, qubit 8–17. All six scores re-evaluated and retained, E/87, no extra points for the overlapping extension. No unrestricted PSD, unsquared or Lean assertion.

The [length-thirteen supplement](order-eight-qutrit-thirteen/paper.pdf) proves a new qutrit covariance deviation restriction and exact row-cubic envelope, with signed trace intervals and 54,374 verified inequalities. Only qutrit 10–12 and qubit 8–17 remain. Reassessed six scores unchanged 22/22/15/15/8/5, E/87; no additional grade points for overlapping progress. No arbitrary PSD/unsquared or Lean claim.

The [qubit length-seventeen supplement](order-eight-qubit-seventeen/paper.pdf) closes n=17 with anisotropic harmonic third-tensor Bessel constraints, higher intersection bounds and exact affine spectral replay: 138 nonempty leaves, 121,026 word inequalities, 52,052 independent exact graph comparisons and 64,274 affine arithmetic controls. Only qubit 8–16 and qutrit 10–12 now remain at order eight for unit-norm tight frames. Six evidence components re-evaluated and retained 22/22/15/15/8/5, provisional E/87; no unrestricted PSD, unsquared, Lean or external acceptance claim.

The [length-eight qubit supplement](order-eight-qubit-eight/paper.pdf) establishes a sharp reusable directed reciprocity-penalty inequality S+12R≤368 and proves the eight-vector qubit eighth-order case with S≤288<315. 1,944,735 canonical prefixes, 974,306,944 partial paths and 367,500 independent exact DP checks; sanitizer clean. Remaining d2 lengths 9–16 and d3 lengths 10–12. Re-evaluated six components 22/22/15/15/8/5, provisional E/87 retained; no unrestricted PSD/unsquared, Lean or external acceptance claim.

The [length-nine qubit supplement](order-eight-qubit-nine/paper.pdf) proves n=9 via mixed-degree reciprocity penalties, exact 15-maxima table and symmetric multiaffine degree-mixture expectations over induced eight-vertex submatrices. All 79,147,227 canonical prefixes, 240 exact Bernstein cases and 640,332 independent DP completions checked; bound 2754<2835. Remaining d2 lengths 10–16, d3 lengths 10–12. Six evidence axes re-evaluated 22/22/15/15/8/5 and E/87 retained; no general PSD higher-order or unsquared solution, Lean or external acceptance.


The [length-ten qubit supplement](order-eight-qubit-ten/paper.pdf): December 25 qubit length ten proved via directed triangle and reciprocity penalty, exact 45-maxima table, 142101850 canonical prefixes, 61523498372 partial paths, 813 Bernstein boxes (minimum 167/20), and 640332 independent DP completions. Strict bound 13940<14175. Remaining d2 n11–16, d3 n10–12. Six components re-evaluated and retained 22/22/15/15/8/5, E/87. No unrestricted PSD higher-order or unsquared claim, Lean pending.


[Eleven-vector covariance criterion](order-eight-qubit-eleven-covariance/paper.pdf): Eleven-vector qubit eighth-order conditional theorem: F=tr(M²)≥2461/50 gives mean distinct eight-path bound 714651413/2268750<315. Five-degree directed triangle/reciprocity envelope verified with 324 exact maxima, 495 upper degree profiles, 337752680 canonical prefixes, 191118655242 partial paths, 1601565 independent DP checks, 824 Bernstein boxes and 3374344 exact dyadic boxes. Small-covariance n11 remains open; E/87, Lean pending. Six evidence components re-evaluated unchanged, 22/22/15/15/8/5. No unrestricted PSD, unsquared or external acceptance claim.


[Complete qubit length-eleven supplement](order-eight-qubit-eleven-complete/paper.pdf): Complete eleven-vector eighth-order qubit sampling via new separately affine directed imbalance penalty. Corrected signed last-row optimizer: 57 exact degree maxima, 169782534 canonical prefixes and 71757440420 partial paths, 1601565 independent DP checks. 495 rigorous upper table entries via exact row deletion/addition and monotone hull; 837 Bernstein boxes and 929488 exact dyadic boxes, 3960 independent subset moment checks; S8 mean <=84659/270<315. Extended triangle envelope to s<=4 (3824200 exact boxes), also proving twelve-vector qubit case for covariance F>=95, mean bound 1247011/3960<315. Remaining d2 n12 low-covariance and n13–16, d3 n10–12. E/87 retained; no general PSD higher-order, unsquared, Lean or external acceptance. Six evidence axes re-evaluated and retained 22/22/15/15/8/5, provisional E/87. No higher O gate or external recognition.

[Improved twelve-vector covariance criterion](order-eight-qubit-twelve-covariance/paper.pdf): New exact quadratic envelope J'≤273+20s²+5s⁴; strict n12 squared-Frobenius sampling for F>87.3633107… (exact root in PDF), improving F≥95. 820 Bernstein terminal boxes, 773630 exact dyadic boxes, zero failures, rational global identity. No full n12 or general PSD/unsquared claim. E/87 and six components retained; Lean pending. Reassessed difficulty/originality/importance/reach/history/methodology 22/22/15/15/8/5 unchanged, provisional E/87. No O gate.

[Near-isotropic twelve-vector criterion](order-eight-qubit-twelve-near-isotropic/paper.pdf): Exact colored quotient reduction with 877 surviving partitions, 106 nonzero normal forms, signed triangle/loop grouping and independent direct DP verification proves the distinct-eight path bound 33037037698627711/212336640000<155925 for 48≤F≤41667/800 (52.08375) at qubit length twelve. 46,368 rational mesh checks and 171,673 mapped assignments on each of six rational frames. Complements high F>87.3633107…, middle remains. E/87 retained, no general PSD/unsquared, Lean or external claim. All six dimensions re-evaluated unchanged 22/22/15/15/8/5, E/87. Separate low-covariance interval and reusable exact colored reduction; neither full length twelve nor O gate.

[Qubit lengths 13–16 near-isotropic intervals](order-eight-qubit-near-isotropic-13-16/paper.pdf): General-length colored quotient algebra proves strict squared-Frobenius eighth-order qubit sampling in four low-covariance intervals: n13 F≤141761/2400, n14 F≤10889/150, n15 F≤177/2, n16 F≤63521/600, each with F≥n²/3. Exact 106 forms per length, 2,788,144 mapped core assignments and 13,536 independent multiplication identities on eight rational frames; all strict certificates pass. Higher covariance in those lengths remains. E/87 unchanged, no unrestricted PSD/unsquared, Lean, external recognition. Six axes re-evaluated 22/22/15/15/8/5, provisional E/87; no duplicate points for overlapping scope.

[Adaptive-center length-sixteen criterion](order-eight-qubit-sixteen-adaptive-center/paper.pdf): Adaptive-center spectral algebra proves n16 strict eighth-order squared-Frobenius sampling whenever lambda_max(M)≤847/100, with exact bound 65323983570707596811737/16128000000000000<4054050. 106 exact normal forms; independent four-frame direct DP replay with 1,937,284 mapped assignments and 8,192 identities. This covers additional spectra beyond the low-covariance interval; unrestricted n16 remains open. E/87 retained, Lean pending. Six scores re-evaluated 22/22/15/15/8/5, E/87 unchanged; no O gate.

[Signed colored-graph and bipolar supplement](order-eight-qubit-signed-bipolar/paper.pdf): Signed Bernstein grouping of 106 colored normal forms (62 positive-color polynomial groups), spectral/trace/cycle-forest bounds, and independent high-eigenvalue sign-block matching prove expanded strict eighth-order qubit sampling intervals. F caps n12–16: 2643/50, 41369/600, 268/3, 225/2, 418/3. Low maximum-eigenvalue caps n13–16: 27/4, 35/4, 52/5, 239/20; high thresholds 2289/200, 7628/625, 332/25, 70729/5000. Exact 20 spectral-shell certificates, five covariance cases and four high thresholds; nine grouped frames, 2,959,817 mapped assignments, 14,688 kernel checks and four high-spectrum direct DP audits. Intermediate spectra, unrestricted PSD and unsquared claims remain open. No Lean or external acceptance. Six axes independently reassessed at difficulty 22, originality 22, importance 15, reach 15, history 8, methodology 5; provisional E/87, substantial partial advances within existing calibration, no separate O-gate or duplicate points for correlated extensions.


The [entry-capped qutrit supplement](order-eight-qutrit-entry-capped/paper.pdf) establishes six new strict spectral ranges at the three remaining qutrit lengths, with exact recomposition, entry-scaled Bernstein coefficients and complementary Gram positivity. 937,365 independent path assignments and 11,362 matrix-product controls. Reassessed under the current policy: the reusable technique and additional restricted scope justify retaining all six scores 22/22/15/15/8/5, **E/87**; no O significance gate or unrestricted higher-order PSD or unsquared solution. Lean pending.


The [high-covariance supplement](order-eight-qutrit-high-covariance/paper.pdf) adds an independent n12 high-eigenvalue regime and sharper eigenvalue ceilings at n10,11, via the exact top-eigenmatrix variance and first-crossing count. Existing directed bound credited. 48 high-spectrum frames checked; no complete new length. All six scores remain 22/22/15/15/8/5, **E/87**; no O gate, Lean or external acceptance.


[Refined high-spectrum qutrit supplement](order-eight-qutrit-refined-high-spectrum/paper.pdf): Refined high-spectrum qutrit sampling: the strict squared-Frobenius eighth-order inequality holds when n/3−h≤19/80, 533/2000, 189/1000 at n10,11,12 respectively; universal h≤n/3−(2n+1)/(9n) for n not divisible by 3. An explicit eleven-vector tight frame has h≥2299/675. Exact off-diagonal cancellation and prefix-aware first-crossing bounds, 33,317 retained rational intervals, 25,385 excluded intervals, 29 exact matrix DP controls and 1,051,688 weighted transitions. Intermediate spectra and unrestricted PSD/unsquared remain open; no Lean or external acceptance claim. Difficulty/originality/importance/reach/history/methodology reassessed 22/22/15/15/8/5; E/87 retained. Additional restricted regimes are meaningful but are not complete new lengths or an independent O gate; no grade inflation.
