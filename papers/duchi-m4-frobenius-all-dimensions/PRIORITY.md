# Priority and Prior-Work Assessment

**Project:** `papers/duchi-m4-frobenius-all-dimensions`  
**Assessment date:** 2026-12-12  
**Mathematical priority:** 🟡 Provisional first complete all-dimensional ($d \ge 1$), arbitrary-rank resolution of Duchi's $m = 4$ norm-inside-expectation noncommutative AM–GM conjecture under the squared Frobenius norm $\|\cdot\|_F^2$ for all $n \ge 4$ (including the stronger general-Hermitian theorem for all $n \ge 5$ and the sharp $n = 4, d = 3$ indefinite counterexample with exact $-1/9$ violation).  
**Lean priority:** None — **未形式化 (not formalized in Lean 4)**.

## Prior Work Credited

- **B. Recht & C. Ré (COLT 2012):** Formulated the noncommutative AM–GM conjectures motivated by random-reshuffling SGD; introduced Duchi's norm-inside-expectation formulation.
- **A. Israel, F. Krahmer & R. Ward (*Linear Algebra Appl.* 488 (2016), 1–12, `arXiv:1411.0333`):** Proved Duchi's conjecture for $m \le 3$ and all unitarily invariant norms; explicitly posed $m \ge 4$ as open (*"'Loopy' terms such as $\||A_1 A_2 A_3 A_2\||$ start to appear at $m = 4$"*).
- **S. Sra (*Linear Algebra Appl.* 498 (2016), 63–73, `arXiv:1411.5058`):** Independently proved $m = 3$ for all unitarily invariant norms.
- **Z. Lai & L.-H. Lim (ICML 2020, `arXiv:2006.03510`):** Disproved Recht–Ré's norm-outside-expectation conjecture at $n = 5$ and analyzed Recht–Ré at $n=4,5$; did not resolve Duchi's norm-inside-expectation conjecture.
- **B. Georgiev, J. Gómez-Serrano, T. Tao & A. Z. Wagner (`arXiv:2511.02864v3`, 2025, Sec. 28 / Problem 6.47):** Explicitly recorded $m \ge 4$ as open.
- **M. Patel (*IJRST* 16(4), Oct. 2026, pp. 22–27, DOI `10.37648/ijrst.v16i04.003`):** Proved only the rank-1, $n = m = 4$ special case using 4,096 Bernstein certificates.
- **Palomar Registry (`PALOMAR-2026-11-19-000002`, Nov. 2026):** Formalizes the asymptotic Recht–Ré (norm-outside-expectation) threshold $n \ge 2\lceil m/2\rceil^2$, which is distinct from Duchi's norm-inside-expectation conjecture.

## Multi-Channel Novelty Search (2026-12-12)

Searched arXiv, Google Scholar, MathOverflow, Zenodo, viXra, Cambridge Open Engage, GitHub, `mathdb.com`, `trureturing.org`, and Palomar Registry for Duchi's $m=4$ norm-inside-expectation conjecture under Frobenius / Hilbert–Schmidt norms (`2024..2026`). No prior proof for general (arbitrary-rank, all-dimensional) PSD or Hermitian matrices at $m = 4$ was found.

The December 18 ordered-profile theorem is a separate all-order restricted result: positive spin interactions have ordered nonnegative Gram profiles and the boosts obey a shared ordering. A targeted search found no identical result; no unrestricted or independently established priority is asserted for this supplement.


December 24: the [backtracking-loss theorem](backtracking-losses/paper.tex) is separate from the order-four ncSOS, local and spin-factor regimes. Recht–Ré (2012) Section 3.3 already used harmonic tight frames as fixed-order examples; Georgiev et al. arXiv:2511.02864v3 Section 28 records the unsquared-norm problem. Targeted searches for Duchi, squared Frobenius and tight projection/frame without-replacement bounds found no identical ratio recurrence or these higher-order sufficient ranges. This is scoped provisional novelty, not an exclusive first-priority claim or resolution of Problem 6.47. The proof uses ordinary trace order and Cauchy–Schwarz; exact integer replay is corroboration only.


December 24: [order-six and large-redundancy supplement](order-six-tight-frames/paper.tex), scoped provisional novelty; see [its priority note](order-six-tight-frames/PRIORITY.md).

December 25: [seven-vector qubit case](order-six-seven-vector/paper.tex) uses a partition-lattice formula and tighter moment estimates, not a new formulation of the unsquared parent conjecture. See [scoped priority assessment](order-six-seven-vector/PRIORITY.md). Both sixth-order manuscripts were typeset and verified; no Lean or external submission.


December 25: [ten-vector qubit extension](order-eight-qubit-ten/PRIORITY.md), scoped priority; triangle/reciprocity penalty beyond the nine-vector proof, no global claim.


December 25: [eleven-vector covariance criterion](order-eight-qubit-eleven-covariance/PRIORITY.md), restricted new five-degree envelope and strict high-covariance regime, no full n11 claim.


December 25: [complete eleven-vector supplement](order-eight-qubit-eleven-complete/PRIORITY.md) extends earlier covariance result by directed imbalance penalty, with a conditional twelve-vector result. Scoped original contribution and provisional priority only.

December 25: [sharper twelve-vector covariance criterion](order-eight-qubit-twelve-covariance/PRIORITY.md) improves the prior conditional threshold; original scope and credits preserved.

December 25: [near-isotropic twelve-vector colored quotient reduction](order-eight-qubit-twelve-near-isotropic/PRIORITY.md). Scoped low-covariance result, distinct from high-covariance envelope; standard inversion and prior sampling problem credited.

December 25: [general-length colored covariance reduction](order-eight-qubit-near-isotropic-13-16/PRIORITY.md) extends the prior n12 algebra to four additional explicit intervals, without claiming full lengths or global priority.

December 25: [adaptive-center criterion](order-eight-qubit-sixteen-adaptive-center/PRIORITY.md): broad new spectral cap at n16, not whole length.

December 25: [signed colored-graph and bipolar bounds](order-eight-qubit-signed-bipolar/PRIORITY.md), larger low-covariance and low/high spectral regions, no global priority or full length claim.

December 25: [entry-capped qutrit regimes](order-eight-qutrit-entry-capped/PRIORITY.md), complementary Gram minors and entry-scaled quotient graph expansion; provisional restricted novelty, no full lengths.

December 25: [high-covariance qutrit n12](order-eight-qutrit-high-covariance/PRIORITY.md), variance split and first-crossing enumeration with the earlier directed bound, restricted high spectrum only.


December 25: [refined high-spectrum qutrit bounds](order-eight-qutrit-refined-high-spectrum/PRIORITY.md), off-diagonal cancellation and prefix-aware crossing counts; earlier directed and high-covariance results explicitly credited. Restricted theorem, provisional priority only.

December 25: [principal-axis anchored paths](order-eight-qubit-anchored-path/PRIORITY.md), four strictly expanded high-covariance intervals; prior signed-bipolar bounds credited. No unrestricted or global priority claim.
