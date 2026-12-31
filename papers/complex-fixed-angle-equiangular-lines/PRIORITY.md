# Priority and scope (2026-12-29)

## Actual contribution
Complete leading asymptotic coefficient of the fixed-angle Hermitian line cardinality across the whole interval (0<\alpha<1); weighted multiplicity with potentially dense nonnegative matrices and arbitrarily small nonzero entries; explicit Fourier–Walsh/Hadamard-core lower construction for all cluster orders; asymptotic structure and sharp bounded-length generalization. The exact eventual integer fixed-angle question remains open.

## Nearest public sources
- [Balla, Equiangular lines via matrix projection, Adv. Math. 482 (2025), 110620, arXiv:2110.15842v5](https://arxiv.org/html/2110.15842v5): Theorem 1.11 gives the previous coefficient ((1+\alpha)/\alpha) in the large-dimension upper bound. Concluding item 7 explicitly asks for the analogous exact complex high-dimensional result; only its leading asymptotic part is addressed here. The projection method and eigenvector concentration are credited.
- [Jiang–Tidor–Yao–Zhang–Zhao, Annals 194 (2021)](https://annals.math.princeton.edu/2021/194-3/p03) give the real fixed-angle classification via graph eigenvalue multiplicity. Their result is real, not the complex Hermitian-angle classification here.
- [Fraczyk–Hayes–Sudan–Zhao (2024), arXiv:2401.07165, Theorem 1.2 and Corollary 1.3](https://arxiv.org/html/2401.07165v1) establish spectral nonconcentration and absence of a top atom for connected bounded-degree weighted graphs with nonzero weights bounded away from zero. The present matrices can have growing degree and arbitrarily small entries. We use threshold local limits and a finite-component atom estimate; the general no-atom principle and unimodular methodology are prior. [Aldous–Lyons](https://arxiv.org/abs/math/0603062) is the mass-transport foundation.
- [Jedwab–Wiebe, JCTA 134 (2015), 98–102](https://arxiv.org/abs/1501.05395): Corollaries 2–3 and subsequent remark give large MUB-based line sets at a dimension-dependent cosine (1/(1+\sqrt d)). This is a different regime; no priority claim for Hadamard/MUB constructions as general tools.
- [Goucha–Gouveia, SIAM J. Appl. Algebra Geom. (2021), arXiv:1909.02417, §6.3](https://arxiv.org/abs/1909.02417): Proposition 6.12 gives the PSD phaseless rank equivalence, Proposition 6.13 treats (\alpha<1/d). This does not provide the fixed positive-angle asymptotic coefficient. The rank interpretation is prior.
- [Balla–Kučerák–Shu, Graph Laplacians and equioverlapping vectors, SampTA 2025, slide 13](https://igorballa.com/Talks/laplacians_equioverlapping.pdf) explicitly asks for linear growth of real bounded-length equioverlapping families with nonunit lengths. The new theorem gives sharp coefficients in both real and complex settings. The unrelated maximal unequal-length question is not claimed here.
- Paley's real Hadamard construction and prime number theorem in arithmetic progressions are classical.

## Search record
2026-12-28–29 targeted searches included complex/Hermitian equiangular lines, fixed angle asymptotic, fixed-angle spectral multiplicity, 4r / 1/3 / 1/5, complex Hadamard constructions, PSD phaseless rank, bounded-length equioverlapping vectors, Balla subsequent papers and public GitHub proof repositories. The sources above were inspected; no matching all-angle coefficient or bounded-length sharp classification was found. A current GitHub repository search found real fixed-angle formalization entries, not the complex formula. Existing justsomepaper README was searched across equiangular, Balla, semi-SIC and Hermitian angle; no existing project duplicate.

**Mathematical priority: 🟡 provisional, not globally certified. Lean priority: not applicable (no formalization). External recognition: none claimed.** The new result is not a proof of the full exact eventual finite-r answer, not a SIC existence theorem, and not a uniform bound when α varies with dimension.


## 2026-12-29, v1.1.0 addendum
The exact eventual fixed-Hermitian-angle question is now resolved for the interval 1/2<α<1 (N=2r−1, all sufficiently large r). The boundary α=1/2 has improved eventual bounds 3r−3≤N≤3r−1 and a sharp dependent-triple case. The exact remaining angle ranges and Zauner are not resolved. The explicit bounded-length complex problem has exact eventual maximum 2r for 1<K<2. Consult the [new targeted priority search and audit](large-cosine-exact/AUDIT.md); no matching exact formula was located, but priority remains provisional.

## 2026-12-29, v1.2.0 boundary continuation
The exact eventual cardinality at cosine 1/2 is now 3r−3 in full generality, without a dependent-triple assumption. Bounded defects and uniform killed-coordinate coercivity establish the upper bound rather than assuming that extremal configurations contain exact trines. This resolves the exact question in the closed interval [1/2,1); smaller cosines and Zauner remain open. See [targeted priority and proof audit](boundary-exact/AUDIT.md); priority remains provisional.

## 2026-12-29, v1.3.0 real bounded-length continuation
For every fixed K>1, the exact eventual real bounded-length nonunit maximum is r+1 for K<3, 2r−2 for K≥3, with equality families classified. This strengthens the Balla–Kučerák–Shu bounded-length question; not the unrelated unrestricted length problem. Weighted spectral nonconcentration by FHSZ is credited. Targeted prior-art review (including Balla–Bucić's equal-length theorem) found no equivalent bounded unequal-length theorem; priority remains provisional. [Audit](real-bounded-exact/AUDIT.md).


## 2026-12-29, v1.4.0 complex bounded-length transition
At fixed squared-norm cap K=2 the complex nonunit problem has eventual exact maximum 3r−3, even with arbitrary unequal lengths and tiny positive gaps. It is the complex analogue of the bounded-length direction in the 2025 Balla–Kučerák–Shu slides, not the general unbounded-length or lower-cosine problem. New targeted searches did not identify an equivalent result; provisional priority. [Audit](complex-bounded-two/AUDIT.md).

## 2026-12-29, v1.5.0 complex cap three
Eventual upper 4r−3 for arbitrary nonunit squared norms ≤3; equality infinitely often via classical skew conference matrices and a new small-gap anchor construction. Extremal rigidity and near-cap threshold; equal norm 3 upper 4r−6. No exact all-dimension assertion. Paley conference construction explicitly credited, targeted priority search of Balla/BKS and conference literature found no equivalent cap-three upper/embedding; provisional. [Audit](complex-bounded-three/AUDIT.md).

## v1.6.0 (2026-12-29)
Targeted searches of Balla’s complex fixed-angle question, the Balla–Kučerák–Shu bounded-length question, Jedwab–Wiebe Hadamard constructions, and fixed-angle literature found no matching moving-cap bounded-loss theorem or the specific extra-line extension. Classical Hadamard/conference structures are explicitly prior; v1.0 and v1.5 are reused. Priority remains provisional, not exhaustive.

## v1.7.0 (2026-12-29)
Targeted searches of complex fixed-angle and equioverlapping moving-cap bounds located no equivalent logarithmic loss result. Reuses v1.5/v1.6 and adds quantitative spectral moments with logarithmic-scale pair selection. No global priority certification or external peer review. [Audit](logarithmic-moving-cap/AUDIT.md).

## v1.8.0 (2026-12-29)
Fresh searches for the complex moving cap and square-root loss found no equivalent result in examined sources. This improves v1.7, not a separate open-conjecture resolution. Priority remains provisional.

## v1.10.0 (2026-12-29)
Targeted searches for Balla's complex fixed angle, cosine one-third extremizers, spherical midpoint/antipodal pairing and full-star Hadamard constructions located no matching rigidity or exact conditioned obstruction among examined work. Classical Hadamard constructions and earlier v1.5 spectral projection and finite-exception pairing are credited. The unrestricted exact maximum remains open; provisional priority only. [Audit](centroid-rigidity/AUDIT.md).

## v1.11.0 (2026-12-30)
The [cluster geometry continuation](cluster-geometry/) classifies all three-point admissible residual Grams and proves the exact local circulation-sphere manifold near every upper fixed-angle transition, with sharp odd phase energy and explicit even parity gap. Targeted searches located the Balla projection and FHSZ local-limit antecedents, not equivalent fixed-angle local-Gram geometry. Regular tournaments and classical Perron/implicit-function tools are credited. This is a local classification, not an unrestricted global realization theorem or integer-cardinality solution. Provisional priority only.

## v1.12.0 (2026-12-30)
[Global triple realization](global-triple-realization/) resolves the individual local-to-global realization question for all admissible optimal three-point shapes; classical Hadamard and prior local geometry tools credited. Targeted searches found no equivalent nonuniform fixed-angle realization. Mixed types, general cluster sizes and exact unrestricted integer cardinalities remain open; priority provisional.

## v1.13.0 (2026-12-30)
[Weighted four-point realization](weighted-four-point-realization/) proves a new weighted kernel cancellation criterion and global realizability of every real four-point type, plus exact local energy extremes near the upper transition. Targeted literature check found prior fixed-angle projection and tight-frame constructions, not the stated nonuniform realization or exact energy interval. Priority provisional, not exhaustive.

## v1.14.0 (2026-12-30)
[Paired Walsh flat-mode realization](paired-walsh-flat-mode-realization/) extends the earlier real weighted Walsh method to all finite abelian translation-invariant complex clusters and matched flat-mode pairs. The tetrahedral single-core obstruction is new within this construction framework. Classical Walsh/Hadamard and character theory credited; targeted searches found no equivalent local-to-global theorem, priority provisional.

## v1.15.0 (2026-12-30)
[Regular-deletion realization](regular-deletion-cluster-realization/) extends small nonuniform real local examples to any fixed regular defect in an expanding complete graph. Classical Boolean moments, normalized Hadamard theory, spectral graph methods and previous parent weighted criterion credited. Specific kernel-weighted degeneracy and moment-swapped local-to-global argument are scoped contributions; targeted searches found no equivalent theorem, priority remains provisional.

## v1.16.0 (2026-12-30)
[Arbitrary-defect realization](arbitrary-defect-cluster-realization/) removes regularity from the prior theorem. Classical Schur complements, Perron theory and prior weighted Walsh/moment swaps credited. Fresh targeted searches found no equivalent local-to-global statement among examined sources; provisional priority only.

## v1.17.0 (2026-12-30)
[Minimum phase energy](minimum-phase-energy/) solves the penalized fourth moment on the complete-graph circulation sphere for k≥5; k=5 computer-assisted exact rational interval localization. Transfers its equality cases to exact local phase minima, completing the minima together with prior k=3/4. Classical cycle-space projection, prior analytic manifold and Balla/JTYZZ background credited; targeted fresh search found no equivalent fan theorem. Priority provisional.

## v1.18.0 (2026-12-30)
[Sharp even-phase gap](even-phase-gap/) transfers the known Brualdi–Li tournament extremality (Drury 2012) and known Perron asymptotic (Kirkland 1996) to the new nonlinear squared-phase circulation coefficient, with exact feasible correction and rate. Classical tournament construction and spectral results credited; no matching phase theorem located in targeted fresh searches. Priority provisional.

## Unreleased continuation (2026-12-31)
[Uniform rigidity of even-phase minimizers](uniform-phase-minimizers/) introduces a feasible single-edge sphere reflection and directed multiplier propagation to strengthen the prior asymptotic rate and prove uniform structural rigidity for the nonlinear circulation minimizers. Drury, Kirkland, classical tournament properties, and preceding divergence metric credited. Targeted literature checks found no equivalent nonlinear result; priority provisional.

## Unreleased almost-regular sign continuation (2026-12-31)
[Almost-regular phase minimizers](almost-regular-phase-minimizers/) proves exact integer sign imbalance for the nonlinear objective by a joint feasible directed-path reflection and uniform multiplier asymptotics. Classical tournament Perron extremality and almost-regularity (Kirkland, Drury) and preceding divergence metric credited; the nonlinear cubic-corrected cost differs from the Perron problem. Targeted literature searches found no equivalent nonlinear theorem; priority provisional.

## Unreleased fourth-order phase cost and cycle geometry (2026-12-31)
[Fourth-order phase minimizers](fourth-order-phase-cycle-geometry/) gives the metric second correction, higher-order nonlinear cost and geometric orientation constraints. Credits prior incidence rigidity and classical tournament Perron extremality and cycle switches. Targeted fresh literature check found no equivalent nonlinear theorem; priority provisional.

## Unreleased linear edit stability and sharp next coefficient (2026-12-31)
[Continuation](linear-edit-phase-stability/) gives a weighted positive-resolvent majorization, explicit control of backward edges and self-consistent nonlinear metric correction. Drury 2012 classical Perron extremality, Kirkland limit, prior phase-divergence and exact near-regularity are credited; targeted checks found no same nonlinear stability or next term. Priority provisional.

## Unreleased weighted resolvent and second gap (2026-12-31)
[Priority](weighted-resolvent-second-gap/PRIORITY.md). Weighted skew-box minimum and second-resolvent classifications are distinct from known Perron extremality; targeted search provisional. No finite nonlinear optimizer claim.

## Unreleased eventual exact nonlinear sign classification (2026-12-31)
[Priority](exact-nonlinear-brualdi-li-classification/PRIORITY.md). Unlike classical Perron and earlier resolvent surrogate results, the new theorem identifies every global optimizer of the actual nonlinear phase cost at sufficiently large even orders. Targeted priority provisional; closed-form values and small orders remain open.

## Unreleased third exact phase-gap coefficient (2026-12-31)
[Priority](third-even-phase-gap-coefficient/PRIORITY.md), follows exact sign theorem and prior quartic expansion. Targeted priority provisional; not a finite closed-value claim.

## Unreleased regular weighted complex realization (2026-12-31)
[Priority](regular-weighted-complex-realization/PRIORITY.md). Exact new nonuniform complex interval, weighted criterion and marginal endpoint; prior flat-mode and real cases credited. Construction-specific obstruction, not unrestricted nonrealizability.

## Unreleased alternating complex diamond realization (2026-12-31)
[Priority](alternating-complex-diamond-realization/PRIORITY.md). Full continuous nonreal diamond branch via one rotated channel per weighted skew plane; prior real endpoint credited. Targeted priority provisional.

## Unreleased single-transposition complex realization (2026-12-31)
[Priority](single-transposition-complex-realization/PRIORITY.md). Distinct five-nonreal-edge branch and exact rational certificate; prior weighted channels and diamond construction credited.

## Unreleased sharp single-transposition rotation (2026-12-31)
[Priority](sharp-single-transposition-rotation/PRIORITY.md). Complete local zero-edge transposition rigidity and sharp strict feasibility threshold for every single-plane rotation; prior weighted Walsh criterion credited, no claim of global nonrealizability or exhaustive priority.

## Unreleased negative-edge mixed realization (2026-12-31)
[Priority](negative-edge-mixed-realization/PRIORITY.md). Complete local transposition classification with positive kernel and two exact mixed realization angles; prior single-channel criterion credited, scope-specific self-pair obstruction only; no exhaustive priority claim.

## Unreleased macro-constant skew cancellation (2026-12-31)
[Priority](macro-constant-skew-cancellation/PRIORITY.md). New real leading-core criterion and longer strict realization interval; prior weighted Walsh estimates credited; priority provisional.

## Unreleased common-channel fully asymmetric realization (2026-12-31)
[Priority](common-channel-asymmetric-realization/PRIORITY.md). New shared-channel criterion and open two-dimensional fully asymmetric global family; prior symmetric and triple constructions credited. Priority provisional.

## Unreleased continuously mixed asymmetric clusters (2026-12-31)
[Priority](continuously-mixed-asymmetric-clusters/PRIORITY.md). Continuous matched distinct pairs at every angle in the prior strict interval and an exact regular three-parameter mixed family. Prior common-channel and isolated mixed angles credited; provisional priority.

## Unreleased local skew landscape (2026-12-31)
[Priority](local-skew-landscape/PRIORITY.md). New uniform strict local Hessian and exact unequal-skew real-channel rank cost; standard tools and earlier matched pairs credited, priority provisional.


## Unreleased spectral real-channel rank (2026-12-31)
[Priority](spectral-real-channel-rank/PRIORITY.md). Exact spectral count formula and near-matched continuity; classical Fan–Pall and skew interlacing tools credited. Priority provisional.


## Unreleased multichannel Gaussian rank (2026-12-31)
[Priority](multichannel-gaussian-rank/PRIORITY.md). Exact multiblock one-mode real-cross rank and radical absorption formula; pure Gaussian marginal polygon credited to Eisert–Tyc–Rudolph–Sanders. Priority provisional.


## Unreleased multimode Gaussian completion (2026-12-31)
[Priority](multimode-gaussian-completion/PRIORITY.md). Exact rank-limited symplectic downdate and real-cross rank feasibility criterion for one multimode block; classical interlacing, Botero–Reznik and Eisert–Tyc–Rudolph–Sanders credited. Priority provisional.
