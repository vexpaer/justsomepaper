# Exact zero-error entanglement cost of isotropic states

**Ximing Wang · v2.10.0 · 2026-12-11**

- **Every dimension and fidelity:** the regularized cost of exact LOCC preparation is \(\log_2\max\{1,dF\}\). The same formula was previously known for PPT-preserving operations. The separate vanishing-error cost is not addressed by this theorem.
- **Finite qubit products with unequal fidelities:** the exact whole-Bell-pair cost is \(\lceil\sum_i\log_2\max\{1,2F_i\}\rceil\). The construction also gives exact tests at divisible budgets, and at most one extra Bell pair over the rounded lower bound for arbitrary mixed dimensions.
- **Exact coherence:** the regularized cost of \((1-r)I/d+rJ/d\) is \(\log_2(1+(d-1)r)\). A size-tilted monotone coupling on coordinate subgroups gives an analytic proof and replaces the earlier separate power-of-two certificates.
- **Correlated dephasing:** multiplicative downset bounds for general mask laws; exact rates for associated and exchangeable masks; an unbounded exact LOCC–PPT gap for antichain masks.
- **All coherence-number-two states:** exact regularized cost equals the log Perron radius of the diagonally normalized entrywise absolute matrix; all finite power-of-two budgets are exact. Includes complex phases and nonuniform diagonals. Gaugeable bipartite supports are equivalent to qubits at every integer rank.
- **Fourier-complement projectors:** exactly log₂(r+1) ebits per channel use when r contiguous Fourier modes are removed (any r modes in prime dimension), with half-diamond distance r/d to free dephasing. All finite Schmidt ranks and an unbounded separation from ordinary LOCC and exact PPT costs.
- **Finite exact PPT:** least resource rank for every Schur channel is the ceiling of its entrywise-absolute Perron radius (before rounding, radii multiply across uses). Flagged isotropic products have an exact positive-tail formula, which distinguishes erasure channels from unflagged isotropic products at finite block length.
- **Noncovariant separation:** near-complete-dephasing Schur channels can have vanishing ordinary LOCC cost and an exact LOCC–PPT gap of leading order log₂ d. The proof does not rely on covariance or on Choi teleportation simulation.
- **Two qutrit copies:** the sharp rank-five boundary is \((t+4)/(3\sqrt{t^2+4})\), \(t=3\sqrt2/2-1\), below the product Bell-fidelity bound. The rank-seven boundary is \((3+\sqrt5)/6\), completing the entire staircase.
- **Every block length, three-quarter rank:** for \(n\ge2\) equal qubit factors, the exact threshold at Schmidt number \(3\cdot2^{n-2}\) is \(F_n=(1+t_n)^{-1}\), where \(\sqrt{2O_n(t_n)}+\sqrt{E_n(t_n)}=1\) for the odd and nonidentity even binomial moments. All minimal-rank boundary ensembles have the same Schmidt spectrum. The first new case has \(F_3\approx0.901579069978\) at rank six. This analytic section is not Lean-formalized; run the supporting rational checks with `python3 verify_parity_threshold.py`.
- **Next to full rank:** at \(2^n-2\), the root of \(\sum_{j=1}^{n-1}\sqrt{\binom nj\binom{n-1}j}\,r^j=1\) gives the fidelity threshold to every algebraic order. The residual gap has matching superexponentially small upper and lower orders; finite thresholds are bracketed, not claimed exact.
- **Unequal qubit fidelities:** the exact three-quarter threshold holds on an open neighborhood of equal slopes at every \(n\ge3\). For \(n=3\), three two-site shadow inequalities characterize exactly when the parity bound is sharp; a second witness gives the exact rank-six threshold on the entire odds-ratio slice \(1:1:c\), \(0<c\le1\). These additions are analytic and not Lean-formalized; the rational finite checks are in `verify_penultimate.py`.
- **Arbitrary three-factor rank six:** the exact criterion for any three qubit isotropic fidelities is a fixed convex program over twelve Pauli profiles. The proof couples a constructive ensemble to a converse covering arbitrary quantum kernels. The boundary has Schmidt number six. Includes six rational asymmetric brackets and explicit scalar phases for both ways two fidelities can agree. This does not classify ranks three and five, and the new proof is not Lean-formalized. Run the vertex census and endpoint checks with `python3 verify_general_rank_six.py`.
- **Exact five-sparse threshold at every block length:** the factor-width-five cutoff is the unique parity-equation root for \(n\ge4\), with an explicit length-by-length decomposition and cubic asymptotic correction. At \(n=3\) the exact algebraic endpoint has \(F=0.84910250446498\ldots\). The construction gives a quantum Schmidt-number-five boundary point, not the quantum cutoff. The unrestricted three-copy rank-three and rank-five cutoffs are separately bracketed. Replay: `python3 verify_rank_five_all.py`. Not Lean-formalized.
- Earlier results include the exact two-copy rank-three threshold \((2+\sqrt2)/4\), the full-Schmidt-number transition in arbitrary isotropic products, and a strict gap between coherence and Schmidt-number thresholds at rank 3 for three qubit copies. Finite intermediate ranks are not generally classified.

- **Complete unrestricted rank-six cutoff:** for every equal-qubit block with four or more copies it is exactly the joint fidelity bound `(2F)^n <= 6`; the exact three-copy result is prior in this project. The four-copy construction also works on a certified neighborhood of unequal fidelities. The four-copy diagonal cutoff is strictly smaller.
- **Complete factor-width-seven cutoff:** a parity root for every n≥5, with exact exceptional four-copy and earlier three-copy values. Four copies already have unrestricted Schmidt number seven at F=0.812, above the diagonal cutoff. This is not an exact unrestricted rank-seven cutoff. New finite certificates are exact arithmetic, not Lean.

- **Exact unrestricted odd-rank cutoffs:** the joint Bell bound is attained at rank 3 for at least 5 copies, rank 5 for at least 5 copies (including the new five- and six-copy proof below), and rank 7 for at least 34 copies. The exact cutoffs persist locally for unequal fidelities. These are guaranteed length ranges, not minimum-length claims; the rank-five four-copy case remains open. Exact finite arithmetic is replayed by `rank3global.py`, `odd_global.py` and `rank-five-exact-five-six/verifyendpoint.py`; these new results are not Lean-formalized.
- **Full-mask interior:** the diagonal parity surfaces at ranks 3, 5 and 7 extend locally to unequal fidelities. At every parity-saturated equal-copy endpoint, there are unrestricted preparations strictly above the diagonal threshold.

- **Four-copy near-Bell rank-three bracket (2026-12-28 supplement):** exact lower fidelity 0.65803603703 and upper 3^(1/4)/2, gap below 9.7×10⁻⁷. Two explicitly certified unequal products lie outside diagonal factor width three. [Proof and exact replay](four-copy-rank-three-near-bell/README.md); no exact unrestricted four-copy cutoff or new Lean verification.

- **Rank-five finite brackets for four to six copies (2026-12-28 supplement):** exact lower fidelities 0.7466605390, 0.6896791071, 0.6538152260, with gaps below 0.001013852, 0.000185724, 0.000015018 to the joint Bell upper bounds, respectively. All three exceed their diagonal factor-width-five cutoffs and have certified unequal-product neighborhoods. [Proof and replay](rank-five-four-to-six/README.md); no exact unrestricted cutoff or new Lean verification.
- **Improved rank-five Gram-factor certificates (2026-12-29 supplement):** exact lower fidelities 0.7473, 0.6898, 0.65382, gaps below 0.000374391, 0.000064832, 0.0000102441, and unequal-product boxes of radius 10^-16. [Proof and exact replay](rank-five-gram-factor-improvement/README.md). The four-copy endpoint remains open; the five- and six-copy endpoints are resolved in the following supplement. No new Lean verification.
- **Exact rank-five Bell endpoints at five and six copies (2026-12-29):** $F_{5,5}=5^{1/5}/2$ and $F_{6,5}=5^{1/6}/2$, extending the exact rank-five threshold to every $n\ge5$. Rank-five orthogonal projectors and exact positive algebraic weights give the endpoint mixtures. The exact local unequal-product condition is $\prod_i(2F_i)\le5$ in radius $10^{-16}$. [Proof and exact replay](rank-five-exact-five-six/README.md). Four copies remain open; no new Lean verification.
- **Sharper four-copy rank-five bracket (2026-12-29):** exact achievable fidelity 0.747363, gap less than 0.000311391 to the joint Bell bound; exact unequal box of radius 10^-11. [Proof and exact replay](rank-five-four-copy-sharper/README.md). The endpoint remains open; no new Lean verification.
- **Continuous heterogeneous rank-five thresholds (2026-12-29):** exact one-distinguished-fidelity threshold F=5/(2ⁿqⁿ⁻¹) for q∈[0.684,0.696] (n=5) and q∈[0.651,0.6568] (n=6). Full all-coordinate product-five cubes of radii 3.57e−5 and 9.8e−6, respectively; four-copy unequal box radius 1.1e−8 and equal lower .74736312 (gap <.000311271). [Proof and exact Bernstein replay](rank-five-continuous-heterogeneous/README.md), no new Lean; four-copy endpoint remains open.

[Paper](isotropic-zero-error-schmidt.pdf) · [TeX](isotropic-zero-error-schmidt.tex) · [Priority and scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)

The newest factor-width proof combines analytic bounds with exact rational finite checks. Supporting exact replays include `verify_finite_ppt.py`, `verify_qutrit.py`, `verify_correlated.py`, `verify_spectral.py`, `verify_projectors.py`. Run python3 verify_transport.py and compare its output to transport-replay.log. The SHA256SUMS manifest verifies the release source snapshot. Previous exact checks are retained for the independent rank-threshold results. A [standalone Lean 4.33.1 formalization](lean/README.md) (11 library modules / 13 `.lean` files, 7,114 lines, 261 formally proved theorems/lemmas, 97/97 axiom-audited main theorems, 0 `sorry`, 0 `native_decide`, 0 custom axioms; see [`lean/lake_build.log`](lean/lake_build.log)) machine-verifies the complete ordered-field algebraic, combinatorial, spectral-SOS, Sylvester-minor, semidefinite, and rational-certificate proofs through v2.4.0 (Theorems 1–17, Corollary 4, and §§5–6, §16.2) (while finite-dimensional operator-norm/Kraus-channel Hilbert-space steps, asymptotic log-density limits, and external Python numerical replay remain outside the Lean kernel).

## Zenodo archive

- Version 2.10.0: [10.5281/zenodo.25126037](https://doi.org/10.5281/zenodo.25126037) — Revised mathematical manuscript and exact replay. Earlier Zenodo v2.4.0: [10.5281/zenodo.25058529](https://doi.org/10.5281/zenodo.25058529). The separate Lean release is not included in this deposit.
- Concept DOI: [10.5281/zenodo.25058528](https://doi.org/10.5281/zenodo.25058528).
- Author: Ximing Wang.

## December 29 — Full independent-parameter rank-five Bell boxes

[PDF](rank-five-full-heterogeneous-boxes/paper.pdf) · [TeX](rank-five-full-heterogeneous-boxes/paper.tex) · [Exact verification](rank-five-full-heterogeneous-boxes/). For n=5,6, all n−1 nondistinguished fidelities independently range in [0.684,0.696], [0.651,0.6568] respectively; exact rank-five threshold F≤5/(2ⁿ product of rest), F≥1/4. Entire boxes I_n^n yield SN=5 iff Bell product≤5; symmetric cubes radii .0058/.0028 (>162×/>285× prior). 36 rational tensor-Bernstein representatives certify 324 coefficients, no new frames or Lean. Four-copy endpoint still open. O/91 unchanged.

## December 29 — Four-copy independent heterogeneous preparation surfaces

[Paper and exact certificates](rank-five-four-copy-heterogeneous-surfaces/). Three nondistinguished fidelities independently vary about .74735/.74736/.7473632 by .0028/.0015/.0005, with fourth fidelity at most (2f)^4/(2∏ other 2Fi). Schmidt number exactly five above Bell product 4. Equal lower .7473632; Bell endpoint still open. No new Lean.


## December 29 — External four-copy rank-three endpoint update

Y. Sultan Abylkairov subsequently reported a strict four-copy rank-three Bell-endpoint exclusion and bracket 0.658036656 ≤ F* < 0.6580366801, accepted by Physics Commons as AI-checked Grade A on 2026-12-29 ([PC-91289 solution #12347](https://github.com/OpenRSI-Foundation/physics-commons/issues/12347)). The official entry credits Ximing Wang as proposer, the earlier lower bound, and the prior projector-reduction/stability scheme. An independent internal replay of the frozen [external verification package](https://github.com/sultan11th/physics-commons-research/tree/fba62a7e4884c8b930919c933d942ce79ccce4cc/pc-91289) passed all five numbered checks and controls on 2026-12-29. External expert review is pending; this result is not claimed as Wang's own theorem. The precise cutoff inside the new interval remains open.

## December 29 — Sharp nested Bell witnesses and an exact heterogeneous rank-six region

[Paper and exact checks](nested-bell-fidelity-witnesses/). For arbitrary block dimensions and every Schmidt rank, the nonnegative first-Bell/joint-Bell support function is an explicit 2×2 eigenvalue; sharp curved high-fidelity boundary and equality relation for the other marginal exclude attainment by block products. Four-copy products with F1∈[.98,.993] and F2,F3,F4 independently in [.67,.68] have exactly Schmidt number six despite 16·product(Fi)<5, by the new analytic 75F1+56·product(Fi)≤90 rank-five witness and the prior three-copy rank-three construction. 44,608 exact supporting checks. This does not close the equal four-copy rank-five cutoff. O/91 unchanged; no new Lean.

## December 29 — Complete two-factor Bell-saturation criterion

[Paper and exact tests](two-factor-bell-saturation/). For any pair of dimensions and any integer Schmidt rank k on the joint Bell slice ad·qp=k, saturation is equivalent to domination by a convex mixture of k-cell Ferrers marginals. Ky Fan support reduction plus cyclic balancing gives necessity and actual preparation sufficiency. Qubit–qudit criterion simplifies to an explicit trapezoid (for odd k≤d: q≤k/(k+1); for even k≤d: q≤1 on q≥1/2). In four qubit copies at joint 5/16, F1>5/6 is therefore impossible at rank five; grouped sufficiency is not independent-three-qubit sufficiency. 820,860 exact checks; O/91 unchanged, no new Lean.

## December 29 — Exact positive Bell-marginal grid witnesses

[Proof and exact replay](positive-bell-grid-witnesses/). General complementary-block nonnegative support is an exact finite grid-downset Perron formula, extending the earlier two-block reduction with explicit attribution to Costa Rico–Wolf. At grouped dimensions 4×4, rank five implies q+p+2b≤1+√3/2; rational targets pass every two-coordinate nonnegative witness for these three grouped moments yet violate the full witness. Exact SN six throughout F1∈[.51000,.51001], F2∈[.6371,.6372], F3,F4∈[.96693,.96695], and at a further three-copy point, despite joint Bell lower bound five. 37,108 exact checks. Equal four-copy rank-five cutoff still open; O/91 unchanged, no new Lean.

## December 29 — Exact odd-sector projector geometry and rank-five class obstructions

[Paper and exact verification](odd-sector-projector-geometry/). On every odd n≥3 qubits, the joint attainable one-body and total odd-sector lengths for rank-three and complementary-rank projectors are exactly o=2^(n−1)+2ⁿs², 0≤b≤(n−2)(1+2s)²+2, 0≤s≤1. The full three-qubit flat-spectrum sector region follows. For four-copy rank-five Bell saturation a signed Pauli functional excludes pure-local-factor projectors, projectors classical on three sites, and those classical on two sites with an empty joint outcome. Any hypothetical endpoint decomposition must have mean three-site off-block coherence >496/20592 and >19.4% weight outside the three-classical-site class. 6,794 exact assertions including 27 dual-certificate orbits. Equal endpoint remains open; O/91 unchanged, no new Lean.

## December 29 — All-rank odd-sector geometry and parity coherence

[Paper and exact audit](fixed-rank-odd-sector-parity/). For n≥3 of either parity and every projector rank, the one-body range at fixed spin-flip sine list is exactly the interval from zero to a weighted antipodal-cube maximum. Closed sharp formulas for four qubits through rank five; both target odd moments are attainable, so odd-sector-only separation is impossible. Universal sharp odd-rank product-parity inequality A_n+2δ≥1 implies any four-copy Bell-endpoint ensemble must have >67.5708% weight outside projectors commuting with any full-weight product parity and mean coherence >0.337854 for every component-dependent choice. 14,262 exact assertions. Equal endpoint remains open, no new Lean, O/91 unchanged.

## December 30 — Joint Bloch constraint and all two-classical-site exclusion

[Paper and exact verification](joint-bloch-two-classical-exclusion/). For arbitrary rank-two and pure/complementary rank-three two-qubit projectors, the new analytic mixed-sector inequality is y²≤(4−b_P)(2−b_Q/2−x²/4). It closes the missing all-nonzero rank pattern and certifies the signed witness ≤21531.12 for every four-qubit rank-five projector classical on any two sites. At the Bell endpoint any ensemble needs >16/221 weight outside that class and mean two-site pinching coherence >160/20592 (aligned axes >160/18400). 83,919 exact assertions; unrestricted endpoint open, O/91 unchanged, no new Lean.


## December 30 — Exact spin-flip cross-sector supports and all single-classical-site exclusion

[Paper and exact verification](even-spin-flip-single-classical-exclusion/). All-rank, all-qubit-count exact separate even/odd cross-sector intervals at fixed spin-flip lists; for equal ranks their maxima are simultaneous, with sharp signed support for nonnegative even weight and arbitrary odd weight. At four-copy rank-five Bell saturation the integer witness 20A1−24A3−107A4 has target >548 while every projector classical on any one site has value <546. Any putative endpoint ensemble needs >1/87 weight outside the single-classical-site class, and mean one-site pinching coherence >1/1016 (aligned axes >1/856). 404,654 exact assertions/entries; unrestricted endpoint open, O/91 unchanged, no new Lean.

## December 30 — Joint overlap regions and stronger single-site coherence witnesses

[Paper and exact verification](joint-spin-flip-overlap-regions/). All-rank joint overlaps fill a square (truncated for odd equal ranks in the quaternionic structure), explicit pointwise construction. With the second projector fixed, the full even/odd support is an exact Ky Fan spectral formula; first list unrestricted. Original single-site witness improves from <546 to ≤82036/151; two new integer witnesses require outside weight >1/27 and arbitrary-axis pinching coherence >1/274 (aligned >1/225). 5,584 exact assertions. Unrestricted four-copy rank-five Bell endpoint still open; no Lean, new release or external submission. O/91 unchanged.

## December 30 — Parity-conditioned one-body rigidity

[Paper and exact checks](parity-conditioned-one-body-rigidity/). Exact three-piece diagonal magnetization envelope at fixed product parity; actual projection row equations and transverse trace cancellation strengthen it in locally aligned axes. Universal bound A1≤103/3+(101/100)√A4+(49/50)A4, and new signed witness requires >1/22 weight outside every single-site-classical union (previous >1/27). 79,936 exact certificate assertions plus 1,500 aligned rational projector checks. General four-copy rank-five endpoint remains open; O/91 unchanged, no new Lean or release.

## December 30 — Branch-resolved parity rigidity

[Paper and exact checks](branch-parity-projector-rigidity/). Improved universal A1≤856/25+(32/25)√A4+(18/25)A4. Star branch (m1≤m3+m4) obeys A1≤27+7A4/4, weight <3/16 at the Bell target; double branch >13/16, conditional mean largest magnetization >18/5. More than 1/26 of whole ensemble must be double-branch and nonclassical on every individual site; total outside the single-site-classical union >9/196. 15,759 new exact assertions; [PC-91399](https://github.com/OpenRSI-Foundation/physics-commons/issues/13865) accepted as an open problem, not solved. O/91 unchanged; no Lean or release.

## December 30 — Principal-angle coherence rigidity

[Paper and exact checks](principal-angle-coherence-rigidity/). Exact independent rounding deficit: any local basis with rank≤1 offdiagonal block satisfies the classical-site witness bound. In aligned axes, if nonleading squared singular values sum to at most 1/41 of the largest, the witness is strictly below this bound. Thus >9/196 total ensemble weight and >1/26 double-branch weight must have genuine multi-angle coherence on every site. 60,672 exact checks including full rank-five rounding examples. PC-91399 remains open, O/91 unchanged, no new Lean or release.

## December 30 — Transition-sector variance and spin-flip rigidity

[Paper and exact checks](transition-sector-angle-rigidity/). Sharp one-body Pauli transition length ≤3; leading-row spectral variance sharpens aligned nonleading/leading squared-singular-value thresholds to 1/21, 1/28, 1/31 and 1/33 for ranks 2–5, respectively. Rank-two coherence with weighted spin-flip overlap ≥19/20 in arbitrary axes or ≥15/16 in aligned axes independently excluded, including equal-angle examples. The required ensemble fractions >9/196 overall and >1/26 double-branch must satisfy all stronger restrictions. 47,650 exact assertions; PC-91399 remains open, O/91 unchanged, no new Lean or release.

## December 30 — External PC-91399 partial result

[曹皓玮 (gitchw), OpenRSI #14740](https://github.com/OpenRSI-Foundation/physics-commons/issues/14740), posted 05:19 UTC, reports an algebraic rank-five seed with equal fidelity 0.74736336186027887816... and a matching threshold for seeds with three sites in paired local bases, plus local optimality on an open neighborhood of that class. The pinned [external materials](https://github.com/gitchw/physics-commons-contributions/tree/d66e64e188e340dbff3809836e0b0799e6c4494b/pc91399) were independently replayed: all exact root, 504 rank allocations, 256 Pauli words, 259 transverse Hessian directions and five negative controls passed. The issue was accepted AI-checked at 08:34 UTC on December 30; not an expert-reviewed full solution. It explicitly credits Wang's earlier 0.7473632 preparation, PC-91399 proposal and restricted projector work. This is the external contributor's lower-bound improvement; the unrestricted endpoint and earlier unequal-fidelity surfaces are distinct.

## December 30 — Two-sided subspace and resolvent witness

[Paper and exact audit](two-sided-resolvent-witness/). Exact positive compressed witness reduction and Schur-complement leakage criterion for arbitrary complex rank-five row/column supports, without Bell-bound saturation. At F≥0.7476 any rank-at-most-five decomposition must have >61/500 probability on rank-five seeds whose both support projections fail the certificate, with A3<25/2 and A4<123/50 on both. 35,300 exact checks. Rational witness choice motivated by Cao #14740, not an attribution of that external threshold. General PC-91399 open, no new Lean or release; O/91 unchanged.


## December 30 — Spin-flip rank clipping and stronger support bounds

[Paper and exact audit](spin-flip-rank-clipping/). General multiqubit projector odd-sector rank-clipping inequality, exact trace-five diagonal A1−A3≤34, and combined A1−βA3−γA4≤33.08 via two independent complete dyadic interval certificates (606,601 and 3,801,087 nodes). Improved two-sided probability obstruction >13.58% at F≥0.7476, >16.20% at 0.74765, >17.25% at 0.74767. PC-91399 unrestricted endpoint open; O/91 unchanged, no new Lean or release.

## December 30 — Arbitrary shifted spin-flip spectral certificates

[Paper and exact audit](shifted-spin-flip-spectral-certificates/). General arbitrary-reference spectral clipping O−A1≥G(y)−||y−m||², convex profile certificates for every reference vector. Exact signed-profile bound 32.0001 rather than 33.08 via three complete interval covers (499, 637 and 1,903,917 nodes). Necessary two-sided support-test failure mass >15.04% at F≥0.7476, >17.93% at 0.74765 and >19.09% at 0.74767. General PC-91399 open; O/91 unchanged, no Lean or release.

## December 30 — Physics Commons review and exact recombination

Physics Commons' [public verification report](https://openrsi.foundation/openrsi-physics/data/commons/p/4569.json) for PC-091399/#14740 (AI-checked B) explicitly notes that Wang's already public factors 49,51,58,59 in cert.json at 62f1d3e1e870ddc3b12fd09d726397660f5806b5, site-symmetrized with a separable F=1/4 product, certify F≥0.747363352. Independent exact recombination checks that value and 0.747363352581466195 using the same four zero-based factors. All four Gram factors full rank, 1,024 exact Pauli-word amplitudes independently agree with partial traces, five symmetrized moment equations and positive rational weights at both targets. This is a current derived certificate from prior public data, not a claim that the sharper numerical bound was already published before Cao. Cao's stronger 0.74736336186027887816 result and exact block-class threshold remain distinct and credited. General endpoint open. [Independent verifier and log](rank-five-four-copy-heterogeneous-surfaces/).

## Rank-four corner compression (December 30)

[Paper and exact certificates](rank-five-corner-compression/): rank-one residual of the joint two-site corner yields new four-body lower bound; universal signed profile upper 31.73. Two complete interval proofs, 574891/815739 nodes. Necessary mass >15.45%, >18.43%, >19.62% at the three stated fidelities; no endpoint solution.

## December 30 — Parity-resolved corner error and intrinsic residual Bloch bounds

[Paper and exact certificates](rank-five-parity-resolved-corner/): sector-controlled single/double flips, cross-term bound, intrinsic pure residual Bloch and direct three-body constraints. Universal signed profile upper 31.38, two complete integer traversals (1,279,423/2,281,031 nodes). Necessary simultaneous failure mass >16.02%, >19.11%, >20.34% at the three fidelities. Unrestricted endpoint open.

## December 30 — Orthogonal two-body residual sectors

[Paper and exact certificates](rank-five-orthogonal-residual-sectors/): Shared Pauli axis and imbalance-sensitive cross errors: signed profile 28.90, Python 1,729,869 and C++ 3,003,265 nodes. Necessary failure mass >21.76/25.95/27.63 percent at F≥.7476/.74765/.74767. General four-copy endpoint open, O/91 unchanged, no Lean.

## December 31 — Quantitative single-bit coherence

[Paper and exact audit](rank-five-single-bit-coherence/). Universal arbitrary-complex rank-five inequality A1−A3−10A4 ≤22+B+48E1−R with B≤32E1; R is an explicit nonnegative flip-sector penalty. At the Bell endpoint every componentwise product basis requires mean E1>0.05826; marginal-aligned bases require >0.09711; all-four-active normalized commutator squared mean >0.11653. For componentwise one-party support symmetries with all four factors nonscalar, F<f−5e−6. This restricted gap is not the unrestricted endpoint. Analytic DPP variance/Parseval proof, 4,368 diagonal subsets, 120 sign-change pairs, 125,568 exact complex-projector checks and 13,824 independent DPP outcomes/moments. Distinct c=10 profile and quantitative approximate-symmetry extension; Ma #15494 exact four-active rounding credited. O/91 unchanged (23/23/18/14/8/5), no new O, no Lean or external review.


## December 31 — Positive Bell-weight transfer and symmetry gaps

[Paper and exact audit](rank-five-positive-symmetry-transfer/). December 31 positive Bell-weight transfer: direct weighted Hilbert–Schmidt Cauchy–Schwarz improves four-active restricted gap from 5e−6 to 1.7e−4; for all nonscalar product symmetries Ma #15494's credited input gives 1.9e−8 (previous 1e−10), and a new squared-norm pinching bound treats approximate invariance with the full-product spectral gap. 14,109 exact supporting assertions and 29 independent integer comparisons. Unrestricted endpoint open; no new Lean, O count, or external review. Six scores 23/23/18/14/8/5 and provisional O/91 unchanged.

## December 31 — Reweighted arbitrary-local-symmetry gap

[Paper and exact audit](rank-five-reweighted-symmetry-gap/). New reweighted profile A1−(9/8)A3−(87/20)A4 ≤ 57839/2072 for arbitrary nonscalar product-unitary support symmetry. Exact three-site parameter cover (122,031 nodes; independent unexpanded cover 114,627 nodes) and positive Bell transfer improve the all-symmetry restricted fidelity gap to F<f−1.8e−7, 180/19 times the preceding 1.9e−8. At F≥f−1e−7 mean squared spectral-pinching leakage >0.000264. Ma #15494 structural lemmas and initial symmetry theorem explicitly credited; no unrestricted endpoint proof, Lean, release, or external review. O/91 remains provisional (23/23/18/14/8/5).

## December 31 — Quantitative single-site nonattainment

[Paper and exact audit](rank-five-single-site-nonattainment/). Quantitative nonattainment strengthens the all-product-symmetry reweighted cap by 17/5000 via near-equality contradictions for single-site splits (1,4) and (2,3), propagating through the existing symmetry rounding. Restricted gap F<f−1.98e−7 (previous 1.8e−7); endpoint mean spectral-pinching leakage >0.000612; 20,418 exact comparisons. Ma #15494 and prior geometry credited; unrestricted endpoint remains open, no new Lean or external review. Provisional O/91 unchanged (23/23/18/14/8/5).


## December 31 — Joint slack and compressed parity

[Paper and exact audit](rank-five-joint-slack-parity/). Joint-slack angular cancellation and compressed parity/single-flip estimates strengthen the all-product-symmetry cap to 11149/400=27.8725, with 88 joint-budget nodes and two complete three-site exact covers of 1,305,265 and 1,227,051 nodes. Restricted fidelity gap F<f−3.44e−7 (previous 1.98e−7); endpoint mean spectral-pinching leakage >0.001060. Ma #15494 original geometry credited; unrestricted endpoint still open, no new Lean, release or external review. Provisional O/91 unchanged (23/23/18/14/8/5).



## January 2 — scoped Mathlib Lean integration
The [Lean 4.36.0 / Mathlib development](lean-mathlib/) is integrated from the exact green branch snapshot [0be949c0](https://github.com/vexpaer/justsomepaper/commit/0be949c0b7612dce81b6d95451d24f28714a5dca). [Branch CI run 53187086032](https://github.com/vexpaer/justsomepaper/actions/runs/53187086032) passed compilation and the 613-theorem audit, with no banned tokens or audit warnings and only standard axioms. It covers the scoped statements in AuditCost.lean, including exact isotropic/coherence and operational bridges, finite PPT and Schmidt-number lemmas, selected heterogeneous regions, and four-copy rank-five certificate/obstruction components. These are exact statements in the source, not a claim that all existing supplements or the PC-91399 unrestricted four-copy endpoint are fully formalized or solved. [Main CI after integration (53202379516)](https://github.com/vexpaer/justsomepaper/actions/runs/53202379516) passed with all 613 audited theorems, standard axioms, no banned tokens or audit warnings. The historical standalone Lean release and its recorded scope are unchanged.
