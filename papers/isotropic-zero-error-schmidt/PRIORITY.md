# Priority and scope (2026-12-10)

## v2.10.0: unrestricted odd-rank Bell-bound saturation

- [Terhal–Horodecki](https://arxiv.org/abs/quant-ph/9911117) give the Bell-fidelity necessary condition. This revision proves sufficiency at ranks 3, 5 and 7 in the stated block-length ranges rather than claiming a new necessary bound or resolving all small lengths.
- [Yue–Chitambar](https://arxiv.org/abs/1808.10516) pose the finite coherence-number question, give the fixed rank-two slice and establish its global-overlap lower bound in equation (18). Their coherence theory is the diagonal model, not an unrestricted Schmidt-number converse.
- [Schwemmer et al.](https://arxiv.org/abs/1410.2367) and [Tran et al.](https://arxiv.org/abs/1704.03385) establish no-correlation/anti-state constructions. Spin-flip cancellation and the existence of no-correlation states are not new here. What is new provisionally is their use with rank-constrained projectors and exact residual moment completion to attain the joint Bell bound, together with the full-mask interior argument for local heterogeneous criteria and the strict comparison with diagonal parity cutoffs. No matching fixed-rank theorem was found in the primary papers and searches checked. Exact finite arithmetic is supplied, not Lean.

## v2.9.0: rank six at every length and factor width seven

- [Terhal–Horodecki](https://arxiv.org/abs/quant-ph/9911117) give the joint Bell-fidelity necessary condition and a two-copy isotropic example. They do not give attainability of the fixed-rank-six bound for every length n≥4.
- [Yue–Chitambar](https://arxiv.org/abs/1808.10516), Theorem 1, give the coherence-number-two regime. They explicitly pose the tensor-power problem for α>√2−1 after that theorem, and equation (18) gives the general global-overlap lower bound. The new four-copy rank-six and four-/five-copy rank-seven coherence cutoffs lie in that open region. These are exact fixed-rank slices, not the complete staircase.
- The four-copy quantum construction saturates a bound that the diagonal model cannot saturate. The four-copy rank-seven quantum construction is a strict lower bound, not a quantum converse. No matching all-length theorem or four-copy gap certificate was found in the checked primary papers and public-code search; priority is provisional. The finite certificate is exact arithmetic, not Lean.

## v2.8.0: all-length factor-width-five threshold

- [Terhal–Horodecki](https://arxiv.org/abs/quant-ph/9911117) give the Schmidt-number framework, the joint Bell-fidelity obstruction and a two-copy isotropic example. [Yue–Chitambar](https://arxiv.org/abs/1808.10516) connect Schmidt/coherence number to exact resource costs and give tensor-power nonmultiplicativity. The new fixed-five threshold is strictly below the joint-fidelity ceiling and is not implied by the known rank-two or power-of-two results.
- [Chin](https://arxiv.org/abs/1702.03219) and [Ringbauer et al.](https://doi.org/10.1103/PhysRevX.8.041007) develop coherence number and its witnesses; they do not give this all-length five-sparse cutoff. [Rains](https://arxiv.org/abs/quant-ph/9611001) and [Wyderka–Gühne](https://arxiv.org/abs/1905.06928) provide Pauli/shadow tools, not the sharpened three-dimensional projection envelope used for the separate Schmidt-rank brackets.
- Searches of preprints, journal papers and public code did not locate the fixed-five parity formula, the distance-resolved five-word ensemble, or the exceptional three-copy algebraic cutoff. Priority is provisional. The new exclusion is for factor width (coherence number), not unrestricted Schmidt number; the quantum rank-three and rank-five cutoffs remain bracketed. The finite arithmetic checks are exact and reproducible, not Lean.

## v2.7.0: arbitrary three-factor rank-six criterion

- [Terhal–Horodecki (2000)](https://arxiv.org/abs/quant-ph/9911117) introduced the tensor-copy Schmidt-number question, the general joint Bell-fidelity necessary condition, and a two-copy result. [Yue–Chitambar](https://arxiv.org/abs/1808.10516) relate finite Schmidt number to exact resource costs and exhibit nonmultiplicativity, but do not give the arbitrary three-product rank-six criterion.
- [Rains](https://arxiv.org/abs/quant-ph/9611001) and [Wyderka–Gühne](https://arxiv.org/abs/1905.06928) provide the shadow and sector-length framework. The proof does not claim that the true kernel moment body is a stabilizer hull: a larger rational outer polytope is certified, and its extra vertices are shown to be irrelevant to the optimizing direction for product targets. The profile program, support lemma, and exact attainment supply the new rank test.
- Checked searches for unequal three-qubit isotropic products, rank six, weighted kernel/Pauli sectors and tensor Schmidt numbers. The [Gershuni staircase](https://github.com/elazarg/rank-r/blob/main/paper/derivation-schmidt-staircase.tex) concerns a different affine white-noise family. Earlier project versions cover the equal-fidelity slice and one two-equal family. No matching general criterion found among checked primary sources; priority is provisional. This is a complete test for one rank, not all three-copy ranks or arbitrary lengths and ranks. No new Lean claim.

## v2.6.0: penultimate-rank asymptotics and heterogeneous parity

- [Terhal–Horodecki (2000)](https://arxiv.org/abs/quant-ph/9911117) formulated the tensor-copy Schmidt-number problem and gave the joint Bell-fidelity test and a two-copy result. The exact transition to rank D−1 and the equal-qubit three-quarter slice were already in this project. The D−2 theorem is different: its explicit two-hole reference root has a residual gap with matching superexponential orders. It is not an exact finite D−2 formula.
- [Wyderka–Gühne](https://arxiv.org/abs/1905.06928), [Eltschka–Siewert](https://quantum-journal.org/papers/q-2020-02-10-229/) and [Rains](https://arxiv.org/abs/quant-ph/9611001) supply background on sector-length and shadow identities; these tools are prior. The new ingredients are the rank-two first-sector-deficit bound on the full sector, the weighted kernel converse, and the matched two-hole/full-sector preparation. The polygon criterion itself is prior ([Johnston–Russo–Sikora](https://arxiv.org/abs/2311.17047)).
- The heterogeneous extension gives a sharp parity surface near equal slopes at every length and a necessary-and-sufficient test for *sharpness of that surface* for three unequal factors. The pair-shadow inequalities are prior; their matching with the support-weighted triangle ensemble is the new part. A second weighted witness and a matching ensemble give the actual rank-six threshold on the slice with two equal larger odds, even when the first witness is not sharp.
- Checked original tensor-copy work, preprints and public code for fixed codimension two, rank fourteen, finite exact depolarizing simulation, and heterogeneous isotropic products. [Gershuni’s staircase](https://github.com/elazarg/rank-r/blob/main/paper/derivation-schmidt-staircase.tex) concerns a different affine white-noise family; [Fang](https://arxiv.org/abs/2612.03467) addresses ordinary asymptotic cost, not the finite exact simulation rank. No matching combined result found in the checked sources; priority is provisional. Neither new result is Lean-formalized.

## v2.5.0: exact three-quarter rank for every equal-qubit block length

- [Terhal–Horodecki (2000), Lemma 1 and Fig. 1](https://arxiv.org/abs/quant-ph/9911117) supply the definition, tensor-product fidelity bound and historical two-copy problem. [Zhu (2025), Section 6.3.3](https://repository.hkust.edu.hk/ir/bitstream/1783.1-152294/1/1783.1-152294.pdf#page=123) provides two-copy numerical work. The exact n=2 rank-three threshold is already in this project. For n≥3 the present rank is not a power of two, and the existing power-of-two thresholds do not answer it.
- The spin-flip and Pauli sector identities are standard; see [Rains, Quantum shadow enumerators](https://arxiv.org/abs/quant-ph/9611001) for the shadow framework. The new claims are the weighted kernel witness, the matching triangle-mixture construction at every length, and the exact boundary Schmidt spectrum. [Jonathan–Plenio](https://arxiv.org/abs/quant-ph/9903054) supplies the pure-to-ensemble majorization theorem used for the resource interpretation.
- We checked the original problem and cited thesis, and searched papers, preprints and public code for equal-qubit tensor-product Schmidt thresholds, finite exact depolarizing simulation, spin-flip/rank witnesses, and the rank-six/three-copy threshold. [Gershuni’s staircase](https://github.com/elazarg/rank-r/blob/main/paper/derivation-schmidt-staircase.tex) concerns a different two-site affine white-noise family. [Fang’s qubit-channel result](https://arxiv.org/abs/2612.03467) is about the vanishing-error asymptotic cost and minimum formation entropy of a resource for one channel use, not the minimum integer rank of an exactly simulated parallel block.
- No matching all-copy formula or rank-six exact value appeared in the checked sources. Priority is provisional; the result is a single rank slice, not the entire finite staircase. The proof is analytic; the rational replay tests explicit consequences, not proof completeness. This new section is not Lean-formalized.

## v2.4.0: finite-block exact PPT

- Wang–Wilde's one-shot channel and state SDP criteria ([channel](https://arxiv.org/abs/1809.09592), [state](https://arxiv.org/abs/2007.14270)) underlie both finite formulas. Their [errata](https://zenodo.org/records/11061473) rule out using general single-copy kappa additivity. We use neither that claim nor the regularized formula as a finite-size premise. The source already gives asymptotic PPT costs for standard dephasing, isotropic and erasure cases; our scope is the integer one-shot rank for general Schur channels and the positive-tail test for flagged isotropic products. The finite-dimensional LOCC–Choi rank correspondence is prior (see [Namiki](https://arxiv.org/abs/1307.2727)). PPT conversion of maximally entangled inputs was already studied by [Matthews–Winter](https://arxiv.org/abs/0801.4322).
- The new Schur certificate works without covariance. The flagged law gives the exact extra resource dimension for every length at integer nonconstant mean rank, and also handles noninteger isotropic branches. The noncovariant projector application uses input-uniform Hamming truncation and gives the leading-order maximal dimension-normalized gap.
- Targeted searches found the SDP criteria and asymptotic erasure formula, but no matching closed finite-block formula or noncovariant near-free separation. Priority is provisional. The analytic proofs and exact arithmetic replays are not a Lean formalization.

## v2.3.1: prior one-copy projector bound

- The one-copy bound by codimension plus one is already [Theorem 4 of Johnston–Moein–Pereira–Plosker (2022)](https://arxiv.org/abs/2205.05110). Here it is reproved by an explicit signed-minor ensemble. The exact product ranks for full-minor subspaces and their operational consequences for Fourier-complement channels are separate claims. This patch adds the citation; no rate or threshold changes.

## v2.3.0: codimension, projectors and near-free dephasing channels

- The cofactor identity is an application of the classical Cauchy–Binet formula; the all-copy support lower bound uses the standard tensor minimum-distance argument. The prime-dimensional all-subsets extension uses [Tao’s prime-order uncertainty principle](https://arxiv.org/abs/math/0308286), likewise prior. None of these algebraic tools is claimed new. The one-copy codimension bound is prior as noted above. The signed-minor construction and support argument give the exact multiplicative ranks for the specified projectors.
- This gives circulant channels at half-diamond distance r/d from complete dephasing and exact LOCC cost log₂(r+1). The exact PPT criterion and the DIO robustness formula are prior ([Wang–Wilde](https://arxiv.org/abs/1809.09592), [Regula et al.](https://arxiv.org/abs/1907.08606)); the separation uses the new exact LOCC rank formula. Approximate simulation uses standard Choi simulation and pure-state dilution, not a new general channel-assistance identity.
- Targeted searches for Fourier-projector channel costs, factor-width codimension and distance-to-entanglement-breaking examples did not identify an equivalent result. Mathematical priority remains provisional. This version has not been Lean-formalized.

## v2.2.0: all coherence-number-two states

- The width-two comparison-matrix characterization is prior: [Boman–Chen–Parekh–Toledo (2005)](https://doi.org/10.1016/j.laa.2005.03.029) and [Singh–Nechita (2022)](https://doi.org/10.1007/s00023-022-01166-0) for the complex formulation. [Yue–Chitambar (2019)](https://arxiv.org/abs/1808.10516) establish the operational exact coherence/Schmidt-number correspondence and exhibit nonmultiplicativity. Our exact tensor-power result for every width-two matrix, with arbitrary phases, uses a single balanced qubit across all components; it does not claim a new one-copy comparison criterion.
- [Zhu–Hayashi–Chen](https://arxiv.org/abs/1704.02896) connect entrywise absolute coherence to negativity and PPT cost. We distinguish the unfiltered PPT quantity from the filtered spectral quantity that exactly controls the stated LOCC class. The DIO formula of [Regula et al.](https://arxiv.org/abs/1907.08606) is prior; the IO/DIO comparison for all width-two states follows by combining it with the new absolute Perron-radius law.
- Targeted searches for the spectral formula in exact coherence and maximally correlated LOCC cost found no matching regularized result. This is provisional mathematical priority; the new proof is analytic with exact replay, not Lean-formalized. Claims are restricted to the stated width-two and phase-channel classes unless separately proved.

## v2.1.0: correlated channels and the finite two-qutrit staircase

- The correlated-mask results use the known Choi/teleportation reduction and the one-shot feasibility criterion of [Wang–Wilde](https://arxiv.org/abs/1809.09592) (see also [arXiv:2007.14270, Proposition 1](https://arxiv.org/abs/2007.14270)). The explicit antichain LOCC lower bound and the downset transport for arbitrary laws do not use any general additivity claim for PPT cost. New claims are the LOCC bounds, exact rates in the specified families and an explicit unbounded LOCC–PPT gap; not an exact formula for every mask law.
- The rank-five and rank-seven two-qutrit results close the remaining two thresholds in the two-copy staircase. Rank five sharpens the product-fidelity rank bound from Terhal–Horodecki in a finite, nondivisible case. The two-site positive Bell-moment reduction and the exact five-position witness are proved against all quantum seeds, not only diagonal candidates.
- Targeted searches of the cited foundational papers, public preprints and code found no matching correlated-mask bounds or exact two-qutrit rank-five and rank-seven formulas; priority is provisional. The new theorems are not Lean-formalized. The separate v2.0.0 Lean backbone does not cover them.

## v2.0.0: exact zero-error LOCC and coherence costs

- [Yue–Chitambar, arXiv:1808.10516, Theorem 2 and Conclusion](https://arxiv.org/pdf/1808.10516#page=7) gave near-tight bounds on the regularized zero-error coherence cost in the small-parameter regime, leaving analogous multi-copy calculations open. The exact formula here applies to every nonnegative depolarizing parameter and every dimension. The finite exact test is for divisible budgets. A separate rounding argument proves a dimension-uniform one-Bell-pair overhead at every budget; it does not classify all intermediate integer ranks.
- [Wang–Wilde, arXiv:1809.09592, Section II.2, Eqs. (28)–(29)](https://arxiv.org/abs/1809.09592) and their cited antecedents determine the same isotropic value when PPT-preserving operations are free. The new upper bound is an explicit LOCC preparation, obtained from a distribution on uniformly coherent supports and local twirling. [Wilde, arXiv:1807.11939](https://arxiv.org/abs/1807.11939) supplies the prior channel simulation reduction.
- Targeted searches for regularized zero-error isotropic LOCC cost, Yue–Chitambar's coherent family, tensor-power factor width, and subgroup incidence found no matching LOCC construction or full coherent exact rate. This is provisional mathematical priority rather than a claim of an exhaustive search. The main proof uses an elementary size-tilted monotone transport and does not require the older finite arithmetic certificates.

## Earlier results

- [Terhal–Horodecki, Phys. Rev. A 61, 040301 (2000)](https://arxiv.org/abs/quant-ph/9911117), Lemma 1 and Fig. 1: one-factor criterion, general product-fidelity lower bound, and the exact two-qubit rank-two endpoint. They explicitly gave numerical evidence for the rank-three threshold \(\sqrt{3}/2\), not a proof. The exact rank-three region here disproves that prediction.
- [Xuanran Zhu, HKUST Ph.D. thesis (2025), §6.3.3, Fig. 6.6(b), p. 110](https://repository.hkust.edu.hk/ir/bitstream/1783.1-152294/1/1783.1-152294.pdf#page=123): independent gradient-descent evidence against the predicted threshold. This numerical refutation was known. The exact endpoint, heterogeneous quarter-disk criterion, and sharp analytic witness are separate claims.
- [Yue–Chitambar, J. Math. Phys. 60, 112204 (2019)](https://arxiv.org/abs/1808.10516): general relation between Schmidt number and zero-error cost, large nonadditivity for other state families. Their Theorems 1–2 already imply the equal-qubit rank-two and corresponding regularized bounds and onset via isotropic twirling together with the Bell lower bound. The general heterogeneous, higher-dimensional, and k>2 low-rank conditions extend this prior case.
- Checked the original paper, later thesis and targeted literature/code searches for the isotropic-product Schmidt number, rank-three threshold, sharp zero-error rate, exact full-Schmidt-number threshold, and rank-deficiency Bell projection. No matching analytic result found in checked sources: provisional mathematical priority only. No Lean claim.
- [A threshold for maximal Schmidt number from spectrum](https://arxiv.org/abs/2609.34255) considers the spectrum-only absolute threshold (all eigenbases), not the fixed isotropic-product eigenbasis and its joint Bell sectors.
- The ordinary vanishing-error isotropic cost is a distinct problem. The ordinary rate and finite Schmidt numbers outside the proven thresholds are not claimed solved. The exact regularized zero-error rate at every fidelity and dimension is settled in v2.0.0.
- [Elazar Gershuni, Schmidt-number staircase](https://github.com/elazarg/rank-r/blob/main/paper/derivation-schmidt-staircase.tex) uses two-site isotropic twirls for a different affine white-noise family with a zero-fidelity factor in the seed. It is not the product-state full-rank threshold, all-factor low-rank criterion, or the two-qubit rank-three classification.

- [Johnston–Russo–Sikora, Quantum 9, 1622 (2025), Theorem 5.1](https://arxiv.org/abs/2311.17047): the square-root polygon criterion for circulant factor width is prior; [Pusey–Barrett–Rudolph (2012), Appendix A](https://arxiv.org/abs/1111.3328) is an antecedent for binary product-state exclusion. Their construction supplies the classical/Fourier sufficiency. Neither gives the converse after the isotropic twirl, the Schmidt-number boundary rigidity, or the weighted Bell-moment extremum over general coefficient matrices. The revised paper separates the prior construction from the new quantum necessity.

- v1.1.0 resolves the three-copy rank-three slice of the Yue–Chitambar coherence-rank question by an exact Hamming witness and matching construction; it shows a strict same-input difference with the isotropic Schmidt number. It brackets, but does not exactly evaluate, the quantum three-copy rank-three boundary. Targeted searches did not identify these three-copy results in the prior work above.

- v1.2.0 gives the exact rank-three coherence threshold for all copy counts, with a matched parity construction and sharp cubic asymptotic. Searches on the factor width of qubit powers, the Yue–Chitambar family, and the positive even/odd Hamming construction did not find a prior all-copy rank-three threshold. The all-copy quantum rank-three boundary remains open.

- The v1.2.0 rank-four theorem matches the Terhal–Horodecki global Bell lower bound with an explicit four-word plane ensemble at every copy length. The analogous coherence upper bound follows from the same construction.

- The v1.3.0 supplement extends exact qubit coherence and actual isotropic Schmidt thresholds to powers of two with minimum exponent or codimension at most four. The linear-code Fourier identity is standard; the exact all-length positive code mixtures and dual threshold consequences are the new contributions. Search for these specific rank thresholds and the code weight-enumerator construction did not find matching prior results. No statement is made for all intermediate ranks or all powers.


## 2026-12-28 supplement: four-copy rank-three near-Bell bracket

- [Proof and replay](four-copy-rank-three-near-bell/README.md). Terhal–Horodecki, Yue–Chitambar and the parent v2.10.0 spin-flip and parity constructions remain credited. The new nonuniform-spectrum seed and odd-mask fractional matching certify the finite lower 0.65803603703, upper 3^(1/4)/2 (gap below 9.7×10⁻⁷), two asymmetric products and a robust local box. No exact four-copy cutoff or new asymptotic result, Lean claim, release, or Zenodo record. Checked recent ordinary-cost work arXiv:2610.00187 and 2612.26557 does not give this zero-error certificate; priority provisional.


## 2026-12-28 supplement: rank-five bounds for four to six copies

- [Proof and exact replay](rank-five-four-to-six/README.md) refine the parent's qualitative quantum advantage with three explicit nonuniform rank-five preparations at fidelities 0.7466605390, 0.6896791071 and 0.6538152260, plus independently certified unequal-product neighborhoods. The prior spin-flip/Pauli, factor-width and Bell constructions are credited. New scope is finite achievable points; no exact unrestricted cutoff, new Lean or archive claim. Targeted searches did not identify matching certificates; priority remains provisional.

## 2026-12-29 supplement: improved rank-five Gram-factor certificates

- [Proof / replay](rank-five-gram-factor-improvement/README.md) establishes higher finite lower bounds 0.7473, 0.6898, 0.65382 using integral Gram factors with exact partial-trace and independent Pauli-mask replay. The earlier finite certificates, Bell witnesses, spin-flip and factor-width methods are credited. The present scope is finite achievable points with unequal-product neighborhoods, not optimal cutoffs. A targeted literature check found the parent E9 summary and single-isotropic-state witness literature but no matching multi-copy preparations; priority remains provisional. No new Lean or external submission.


## 2026-12-29 supplement: exact five- and six-copy rank-five endpoints

- [Proof and exact replay](rank-five-exact-five-six/README.md) close the two finite Bell-saturation questions, improving the parent guaranteed range from n≥7 to n≥5. The earlier exact Bell bound, rank-three/five/seven all-length construction, Pauli/twirl methods and previous Gram-factor brackets are credited. The new integer frames yield actual orthogonal rank-five projectors with positive algebraic mixtures at the exact endpoints and an exact local unequal-product criterion. Targeted literature searches for five/six-copy isotropic rank-five Bell saturation found general Schmidt witnesses and the parent E9 summary, but no matching preparation; priority remains provisional and the four-copy case remains open. No new Lean, release or external submission.


## 2026-12-29 supplement: sharper four-copy rank-five bracket

- [Proof and exact replay](rank-five-four-copy-sharper/README.md) improve the four-copy lower fidelity from 0.7473 to 0.747363 and the certified unequal neighborhood to radius 10^-11. This is an explicit finite preparation, not a full cutoff solution. Prior Bell and twirl bounds and the preceding Gram-factor construction are credited; fresh targeted searches identified general Schmidt-number witnesses but no matching four-copy certificate. Priority remains provisional; no new Lean or external submission.


## 2026-12-29 continuous heterogeneous rank-five extension
The explicit one-outlier intervals and enlarged cubes in [the Bernstein certificate](rank-five-continuous-heterogeneous/AUDIT.md) are new scope beyond the earlier rank-five local endpoint neighborhoods. The same integral frames, classical isotropic twirling and standard Bernstein identity are credited; targeted literature search found no equivalent explicit threshold intervals, not certified global priority. Four-copy equal endpoint remains open, no new Lean or external validation.

## December 29 tensor-Bernstein full boxes
The [new supplement](rank-five-full-heterogeneous-boxes/AUDIT.md) extends the preceding one-outlier curves to four/five independently varying nondistinguished fidelities through the same ranges. Prior Bell witness, eleven integral frames and one-variable Bernstein method credited. Targeted search found no equivalent full independent-parameter box, priority provisional. No four-copy endpoint claim, Lean, or external review.

## 2026-12-29 four-copy independent heterogeneous lower surfaces

The new rational Bernstein preparations extend previously certified near-equal four-copy achievability to independent three-coordinate ranges. No exact Bell endpoint or optimality claim. Targeted search of four-copy rank-five preparations and zero-error entanglement found no corresponding external result; priority remains provisional.


## 2026-12-29 external answer to PC-91289

Y. Sultan Abylkairov subsequently reported a strict four-copy rank-three Bell-endpoint exclusion and bracket 0.658036656 ≤ F* < 0.6580366801, accepted by Physics Commons as AI-checked Grade A on 2026-12-29 ([PC-91289 solution #12347](https://github.com/OpenRSI-Foundation/physics-commons/issues/12347)). The official entry credits Ximing Wang as proposer, the earlier lower bound, and the prior projector-reduction/stability scheme. An independent internal replay of the frozen [external verification package](https://github.com/sultan11th/physics-commons-research/tree/fba62a7e4884c8b930919c933d942ce79ccce4cc/pc-91289) passed all five numbered checks and controls on 2026-12-29. External expert review is pending; this result is not claimed as Wang's own theorem. The precise cutoff inside the new interval remains open.

## 2026-12-29 — Positive Bell grid witnesses

The [supplement](positive-bell-grid-witnesses/) generalizes the parent manuscript's two-block positive diagonal reduction to complementary-block moments and explicitly cites Costa Rico and Wolf, arXiv:2507.18278v1, Lemma 1, for the alternative Kronecker-sum majorization route. The actual additions are the stated all-block downset support formula, concrete strict three-moment versus pairwise separations, and certified exact heterogeneous SN-six regions. These are refinements within the parent research program, not a new independent O admission or exhaustive priority certification. No general signed/overlapping-subset support or equal four-copy rank-five endpoint is claimed.

## 2026-12-29 — Exact odd-sector projector geometry and restricted signed witness

The [supplement](odd-sector-projector-geometry/) derives the exact fixed-flat-spectrum region for rank-three and complementary-rank projectors on every odd number of qubits via antiunitary principal-angle pairing and sharp interpolating constructions. Wyderka–Gühne (arXiv:1905.06928) general-state sector geometry, earlier parent Bell-projector reduction, and Abylkairov's distinct PC-91289 answer are explicitly credited. Targeted searches did not find this exact fixed-spectrum region; priority remains provisional, not exhaustive. The signed objective is certified only on the stated three projector classes, with a coherence necessity for all hypothetical endpoint ensembles; no unrestricted rank-five endpoint proof or external recognition.

## 2026-12-29 — fixed-rank odd-sector geometry and sharp parity coherence

[Supplement](fixed-rank-odd-sector-parity/PRIORITY.md) extends the preceding rank-three odd-n theorem to every rank and both parities n≥3, derives explicit four-qubit through-rank-five regions and a sharp parity-pinching necessary condition. Classical spin-inversion, trace rearrangement, principal-angle theory and concave box arguments credited; exact projected region and Bell-endpoint application are the scoped additions. Targeted literature search found no matching fixed-spectrum formulation; priority remains provisional. No claim of solving #13865 or claiming external PC-91289.

## 2026-12-30 — Joint cross-projector Bloch constraint

[Supplement](joint-bloch-two-classical-exclusion/PRIORITY.md) derives the rank-two/pure joint local-correlation inequality and completes the prior restricted signed witness for all nine two-classical-site block patterns. Pauli algebra, Schmidt geometry, parent Bell saturation reduction and signed witness credited. Targeted literature searches located related two-qubit correlation geometry but not this joint projector inequality or application. Priority provisional; no unrestricted endpoint, new Lean or external submission.


## 2026-12-30 — Exact cross-sector intervals and single-site exclusion

[Supplement](even-spin-flip-single-classical-exclusion/PRIORITY.md) proves exact individual even/odd cross-moment regions at fixed principal-angle lists, simultaneous equal-rank maxima, and the full single-classical-site ensemble obstruction. General Pauli sector geometry, trace rearrangement, real/quaternionic canonical forms and prior parent work are credited. Targeted literature searches found no equivalent precise result; priority provisional. No unrestricted endpoint claim, new Lean or external submission.

## 2026-12-30 — Joint overlap regions and stronger integer witnesses

[Supplement](joint-spin-flip-overlap-regions/PRIORITY.md) gives pointwise joint all-rank overlap geometry and fixed-second-list spectral support, building on the prior spin-flip theory and classical rank numerical-range/Ky Fan principles. Curved support yields two sharper classical-site exclusion witnesses. Targeted searches found related classical tools but no equivalent explicit polygon and Bell application; priority provisional. No unrestricted endpoint or new Lean claim.

## 2026-12-30 — Parity-conditioned one-body rigidity

[Supplement](parity-conditioned-one-body-rigidity/PRIORITY.md) gives the exact diagonal parity envelope and offdiagonal cancellation deficit, then strengthens the universal witness upper bound. General Pauli sector/weight enumerator framework, prior resource reduction and previous restricted witness are credited. Targeted literature searches identified related theory, not this precise parity-conditioned estimate; priority provisional. No unrestricted endpoint claim or new Lean.

## 2026-12-30 — Branch-resolved parity rigidity

[Supplement](branch-parity-projector-rigidity/PRIORITY.md) subtracts actual outside-pair energy from the projector-row budget, derives a branch-resolved exact finite polytope certificate and localized ensemble necessity. Prior Pauli geometry and existing projector and witness reductions credited, priority provisional. The unrestricted endpoint PC-91399 remains open; problem-proposer acceptance is not solution acceptance.

## 2026-12-30 — Principal-angle coherence rigidity

[Supplement](principal-angle-coherence-rigidity/PRIORITY.md) proves the exact independent rounding defect and quantitative dominant-angle witness, with prior Pauli transform, principal-angle decomposition and project witness credited. Targeted search did not locate the specific inequality; priority provisional. Unrestricted PC-91399 remains open.

## 2026-12-30 — Transition-sector variance and spin-flip rigidity

[Supplement](transition-sector-angle-rigidity/PRIORITY.md) uses standard Pauli swap and spin-flip identities, Bessel and secular concavity, and the previous principal-angle witness. New quantitative rank-dependent variance and spin-flip exclusion certificates; targeted search did not locate the precise endpoint inequalities. Priority provisional; unrestricted PC-91399 remains open.

## 2026-12-30 — External PC-91399 paired-block threshold

[Issue #14740](https://github.com/OpenRSI-Foundation/physics-commons/issues/14740) by 曹皓玮 (gitchw) reports a higher equal-fidelity rank-five preparation (0.74736336186027887816...) and exact three-site paired-local-basis block threshold with an existential open neighborhood. [Pinned verifier](https://github.com/gitchw/physics-commons-contributions/tree/d66e64e188e340dbff3809836e0b0799e6c4494b/pc91399) independently replayed successfully. Platform accepted the scoped result AI-checked at 08:34 UTC; credit the external contribution separately, not to Wang. The submission explicitly credits Wang's prior proposal, 0.7473632 lower preparation and restricted projector work. Wang's unequal-fidelity surfaces and endpoint-only exclusions remain distinct; unrestricted PC-91399 is open.


## 2026-12-30 — Rank clipping and improved two-sided support certificate

[Scope and audit](spin-flip-rank-clipping/PRIORITY.md). The new odd-sector rank clipping and exact diagonal/interval profile tightening reuse classical Hermitian rearrangement, the previous branch-parity and rational resolvent witness. Cao's distinct partial #14740 accepted AI-checked at 08:34 UTC, not expert-reviewed or a general solution; separate external credit preserved. Priority provisional.

## December 30 — Shifted spin-flip spectral certificates

[Scope and audit](shifted-spin-flip-spectral-certificates/PRIORITY.md). Classical Pauli spin flip, eigenvalue rearrangement, earlier profile and resolvent bounds credited. New arbitrary-reference displacement and exact regional convex quadratic certificates; scoped provisional priority only. Cao #14740 distinct and credited, unrestricted PC-91399 open.

## December 30 — Reviewer's comparison of prior factor data

Physics Commons' [public verification report](https://openrsi.foundation/openrsi-physics/data/commons/p/4569.json) for PC-091399/#14740 (AI-checked B) explicitly notes that Wang's already public factors 49,51,58,59 in cert.json at 62f1d3e1e870ddc3b12fd09d726397660f5806b5, site-symmetrized with a separable F=1/4 product, certify F≥0.747363352. Independent exact recombination checks that value and 0.747363352581466195 using the same four zero-based factors. All four Gram factors full rank, 1,024 exact Pauli-word amplitudes independently agree with partial traces, five symmetrized moment equations and positive rational weights at both targets. This is a current derived certificate from prior public data, not a claim that the sharper numerical bound was already published before Cao. Cao's stronger 0.74736336186027887816 result and exact block-class threshold remain distinct and credited. General endpoint open. [Verifier](rank-five-four-copy-heterogeneous-surfaces/reviewer_recombination.py).

## December 30 — Actual rank-five corner compression

[Scope](rank-five-corner-compression/PRIORITY.md). Standard complementary purity and earlier clipping/resolvent credited; new rank-four approximation and rank-one residual support constraint. Distinct Cao result unchanged and credited.

## December 30 — Parity-resolved corner error

[Scope](rank-five-parity-resolved-corner/PRIORITY.md). New Pauli sector overlap control, intrinsic residual Bloch and direct three-body inequalities; prior corner compression and spectral bounds credited. Cao #14740 remains distinct, reviewed prior-factor recombination unchanged. No new fidelity threshold.

## December 30 — Orthogonal residual sectors

[Scope](rank-five-orthogonal-residual-sectors/PRIORITY.md). The two-body purity, product test and independent double-flip sector bound, coupled through an ellipse and cubic inequality, first tightened the necessary Pauli profile to 29.30. A shared product Pauli direction and imbalance-sensitive cross-error bound now improve it to 28.90; previous geometry, Cao #14740 and reviewer recombination credited, no new fidelity endpoint.

## December 31 — Quantitative single-bit coherence

[Scope](rank-five-single-bit-coherence/PRIORITY.md). Quantitative extension of Ma #15494 four-active DPP method; no duplicate priority claim.


## December 31 — Positive Bell-weight transfer and symmetry gaps

[Scope and attribution](rank-five-positive-symmetry-transfer/PRIORITY.md). Ma #15494's all-symmetry projector bound explicitly credited; positive-weight transfer, rational fidelity gaps and quadratic pinching extension are the new contributions. No unrestricted endpoint or duplicate priority claim.

## December 31 — Reweighted arbitrary-local-symmetry gap

[Scope and attribution](rank-five-reweighted-symmetry-gap/PRIORITY.md). Ma’s independently established local-symmetry theorem and geometric block estimates are credited at pinned commit 300f33e65b08db7c2a0280395b64869b9f3a7073, https://github.com/JRMark-Lab/openphysics/tree/300f33e65b08db7c2a0280395b64869b9f3a7073/PC-91399. The different Pauli coefficients, reverified weighted inequalities, two new exact scalar covers, and resulting improved fidelity/leakage bounds constitute the incremental work. No duplicate claim to Ma’s original theorem or global priority; unrestricted endpoint remains open.

## December 31 — Quantitative single-site nonattainment

[Scope and attribution](rank-five-single-site-nonattainment/PRIORITY.md). Ma’s original theorem and weighted geometry are essential prior inputs. New nonattainment proof uses integer parity and three-vertex cube-corner stability to improve the cap, with exact rational transfer; no claim of unrestricted solution.


## December 31 — Joint slack and compressed parity

[Scope and attribution](rank-five-joint-slack-parity/PRIORITY.md). Ma's independent symmetry theorem and original geometric estimates remain credited; joint slack, the cancelled quadratic term, compressed parity and exact stronger scalar covers are the new incremental work. No complete endpoint or global priority claim.

