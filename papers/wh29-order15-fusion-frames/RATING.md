# O.W.L. assessment — 2026-12-24

**Provisional P / 64**; policy [v1.3](../../RATING_POLICY.md).

| Dimension | Score | Evidence |
| --- | ---: | --- |
| Difficulty | 17 | Specialist symplectic representation theory and certified nonlinear branch |
| Originality | 16 | Explicit scoped order-15 branch/stabilizer and nominal all-rank count; no equivalent located |
| Importance | 10 | Nontrivial higher-rank tight-frame structure, not rank-one SIC |
| Reach | 11 | All odd-dimensional symplectic linear count, affine criterion and counterexample; two certified finite branches |
| History/attention | 6 | SIC/tight-frame literature, related prior continuous families |
| Method innovation | 4 | Exact cyclotomic and interval-computational combination |
| Total | 64 | Scoped original research; no O gate |

Both independent exact and interval checkers passed. No Lean formalization. [Paper](paper.pdf), [priority](PRIORITY.md), [interval](verify_round220.py), [exact](verify_exact_algebra.py).

December 24 supplement: [parity/affine and WH(31)](parity-affine/) enlarges reach by one; no double credit for central-rank existence or the earlier dimension-29 branch. The nominal deficit is not a nonexistence proof. New Lean coverage: none.

December 24 reassessment: **provisional A / 65** (17 difficulty, 16 originality, 10 importance, 12 reach, 6 history, 4 methodology). The [torsion supplement](torsion-affine/torsion-affine.tex) extends the stabilizer restrictions to arbitrary displacement lifts, all prime divisors and all relevant rank branches, with local simple-spectrum purity bounds. Reach +1 only, not credit for known parity constructions or unrestricted SIC.

December 24 R224 reassessment: **provisional A / 69** (18 difficulty, 18 originality, 11 importance, 12 reach, 6 history, 4 methodology). The [Zak-affine note](zak-affine-cohomology/paper.tex) proves all-rank exclusion of the specified non-split anisotropic affine stabilizers in prime-square dimensions, not merely a parameter count. Exact fibre identities and projection inequalities extend earlier torsion restrictions; odd-m only, no unrestricted SIC theorem. [Independent check](zak-affine-cohomology/independent224.py). No Lean. A gates pass, E/O gates do not.


December 24 R233 independent reassessment: **provisional E / 77** (19 difficulty, 20 originality, 13 importance, 14 reach, 7 history/attention, 4 methodology). The new rank-one theorem establishes abelianity for every odd-order stabilizer subgroup in arbitrary cyclic WH dimension, cyclicity in prime powers and the stated composite two-factor range, with explicit elementary q-rank bounds. It genuinely advances the publicly documented stabilizer cyclicity question, but only for odd-order subgroups. The lower-dimensional exception, nontrivial lifted p-unipotents, and arbitrary affine lift are addressed; the exact tests support, not replace, the proof. Prime-dimensional results (Zhu 2010), Clifford representation, purity and previous project supplements credited; no certainty of absolute priority, no full conjecture, no Lean or external validation. E gates satisfied; O gate not satisfied. [Proof](odd-order-stabilizers/paper.pdf) · [exact checks](odd-order-stabilizers/verify.py) · [bibliographic review](odd-order-stabilizers/PRIORITY.md).

December 24 R234 reassessment: **provisional E / 79** (19 difficulty, 21 originality, 13 importance, 15 reach, 7 history/attention, 4 methodology). Every projective unitary symplectic stabilizer involution of a nontrivial-rank cyclic WH equichordal projector is scalar in every dimension. Exact affine signed-coset parity includes mixed CRT; centered N=2 forces odd rank and C=1/9, and for power-of-two dimension only d=8 with r=1 or 7. Rank-one SICs with nonsquare d+1 have odd-order, hence abelian, unitary projective symplectic stabilizer by R233. 87,332 affine checks and 2,268,382 support terms independently replayed. Not general SIC existence or cyclicity. [Proof](scalar-involutions/paper.pdf) · [prior work](scalar-involutions/PRIORITY.md). E gates pass, O gate not met. Lean pending.

December 24 R236 reassessment: **provisional E / 80** (19 difficulty, 21 originality, 13 importance, 16 reach, 7 history/attention, 4 methodology). One reach point for arbitrary-multiplicity non-isotypic rank restrictions beyond previous simple-spectrum and qubit conclusions. [Proof](higher-rank-eigenspace-discrepancy/paper.pdf) · [priority](higher-rank-eigenspace-discrepancy/PRIORITY.md). E gates pass, O gate not met. Lean pending.

December 24 R237 reassessment: **provisional E / 81** (20 difficulty, 21 originality, 13 importance, 16 reach, 7 history/attention, 4 methodology). One difficulty point for the nontrivial two-factor convolution/majorization purity proof and consequent infinite families beyond local restrictions; do not double-count prior R233/R236 or increase above-reference reach. [Proof](semi-local-two-factor/paper.pdf) · [priority](semi-local-two-factor/PRIORITY.md). E gates pass; O gate not met. Lean pending.


December 24 R238 reassessment: **provisional E / 82** (20 difficulty, 22 originality, 13 importance, 16 reach, 7 history/attention, 4 methodology). One originality point for the independent mod-four Klein-four obstruction and the corresponding quaternion structural restriction in square-discriminant dimensions; no separate credit for the earlier R234 odd-coset/scalar support facts or known aligned entanglement. Composite-factor purity proof and embedded quaternion subgroup argument corrected. [Proof](klein-four-rigidity/paper.pdf) · [priority](klein-four-rigidity/PRIORITY.md). E gates met; O gate not met. Lean pending.


December 24 R239 reassessment: **provisional E / 83** (20 difficulty, 23 originality, 13 importance, 16 reach, 7 history/attention, 4 methodology). One originality point for the fixed-subgroup twirl generalization and significant new infinite family and 40 additional certified dimensions, including elimination of previous rank-test exception 1890. Corrected nonsplit affine lift, prime-power scope, and finite census. No credit for previous R237 purity or multiplicity results. [Proof](fixed-weyl-twirl/paper.pdf) · [priority](fixed-weyl-twirl/PRIORITY.md). No unrestricted stabilizer theorem, E gates pass, O gate not met, Lean pending.


December 24 R240/R241 reassessment: **provisional E / 85** (20 difficulty, 24 originality, 13 importance, 17 reach, 7 history/attention, 4 methodology). One originality point for the large-three-primary cyclic 3-group regime and one reach point for the independent full-parity quaternion/2-adic obstructions, including d=63 and the strengthened free-orbit bound at d=99. Standard Weil representation, group arithmetic and earlier twirl/entanglement credited. [R240](large-three-primary/paper.pdf), [R241](full-parity-order-caps/paper.pdf). No general SIC solution, no Lean or O claim.


December 24 R242/R243/R244 reassessment: **provisional E / 86** (20 difficulty, 24 originality, 13 importance, 17 reach, 7 history, 5 methodology). One methodology point for the coprime-cyclotomic signed moment and stronger integral characteristic-polynomial obstruction beyond earlier first-moment orbit counting; the finite prime cases and known group/Galois facts do not earn overlapping points. Exact independent and original replays passed. [Proofs](cyclotomic-parity-purity/) · [prior work](cyclotomic-parity-purity/PRIORITY.md). No general SIC solution, no O claim, Lean pending.

December 24 R245 reassessment: **provisional E / 87** (20 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). Reach +1 for removing larger stabilizer/ alignment hypotheses at the simple prime factors 3 and 5, giving two infinite conditional spectral families and maximal entanglement at d=15/35 under full parity. The aligned results of Appleby et al. arXiv:1707.09911 are credited, as are earlier R242–244 moment integrality and group-specific classifications; no O gate or existence assertion. [Proof source](parity-only-cubic-rigidity/paper.md) · [exact audit](parity-only-cubic-rigidity/verify.js). Lean pending.

December 25 R249–R251 reassessment: **provisional E / 87 retained** (20 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). R249–R251 independently reviewed and corrected: all 2-subgroups at d35 have order at most four (C8 and C4×C2 excluded); at d195 all weight≥2 Q8 and weight-one active factors 3 or 5 excluded, weight-one active 13 remains; at d63 every 2-subgroup abelian order≤8, not full cyclicity. New sublattice parity obstruction for q with a prime factor ≡3 mod4 in q²(q²−2), not only q≡3 mod4; 1870 exact divisor cases and all three scripts replayed. Affine two-group centering explicit; prior full-parity R241 and aligned SIC results credited. E/87 retained, not general SIC or Lean. No additional rating points for shared mechanisms or finite subgroup classifications.

December 25 R266/R267 reassessment: **provisional E / 88** (21 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). Difficulty +1 for removing the coprime assumption in the prime-local kernel and proving the prime-power congruence/unipotent bounds, beyond previous coprime centered parity cases. No independent points for reused trace identities, Dickson or earlier R233/R234/R238. The full non-twin semiprime result is a scoped stabilizer restriction, not the general SIC/Zauner problem. [Proofs](coprime-kernel-collapse/) and both exact verifiers. E gates met, O gate not met; Lean pending.

December 25 R268 reassessment: **provisional E / 88 retained** (21 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). R268 independently corrected: for p≥5, if no complementary prime r≡±1 (mod p), global p exclusion for unitary factors, and for higher powers under (p−2)E≥2p^e. All twin primes pq>15 are automatically coprime, so R266 two-sided necessary Dickson branches become unconditional for p≥11; d35 stabilizer order divides 12. 2,744 unitary factor occurrences, 74 higher-power cases, 602 squarefree dimensions passed exact arithmetic replay. Credits R249/R266/R267 and does not recount non-twin cyclicity. E/88 retained, no general SIC or Lean. No extra points for deductions reusing existing kernel bounds.

## December 25 R269 reassessment

**Provisional E/88** (21 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). R269 independently repaired and extended: every odd coprime d=DE>15, 3≤D<E, full projective stabilizer kernel on E is trivial except E=D+2 (at most partial parity). New coupled active-support trace bound and R239 fixed-Weyl twirl remove all remaining coprimality and three-primary size conditions; corrected nonscalar coupled-pair multiplicity ceiling q+1. 14,560 factor pairs and 4,977,718 exact convolutions pass. Prior R239/R267/R268/R234 credited; no SIC existence or general stabilizer solution. E/88 retained, Lean pending. No new points beyond already broad reach; no double credit for R239, R267, R268 or R234.

## December 25 R271 reassessment

**Provisional E/88 retained** (21 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). R271 independently repaired: for odd coprime d=Dq>15 with q prime>D≥3 and q≠D+2, strict whole-order complementary kernel bounds m<(D+q)/(D−1) in split tori and m<(q+1)(D+q)/(Dq+1) in nonsplit tori. Both purity-saturation equalities excluded by diagonal projector and algebraic-integer constraints; both CRT projections injective for q≤2D−3. Exact replay 5,046 matrix powers, 37,926 torus-order tests and 3,808 non-twin semiprime pairs; 2,645 dimensions lose candidate orders. Reused R269 odd cyclicity; original even/displacement-mixed claims redundant or invalid and removed. E/88 retained, no SIC existence or Lean. No double-credit for the R269 group structure or finite candidate counts; this is a substantive complementary kernel restriction, not the full conjecture. [Proof](coprime-kernel-collapse/r271.pdf).


## December 25 R270 scope reassessment

**Provisional E/88 retained** (21 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). R270 synthesis: simultaneous squarefree reduction of full odd-dimensional unitary stabilizers is injective, with exponent-independent order divisor; R233 fills the complementary noncoupling condition at all prime exponents, and R269/R234 imply the full odd cyclic torus classification for dominant prime powers except the parity boundary. Prior R233 already proves the top-layer and dimension-nine exclusion and three-primary window; alternate derivation and corollaries not double-counted. 9,999 radical-order checks, 6,125 dominant pairs and 362,044 affine identities passed. E/88 retained; no Lean, general SIC or new local exclusion claim. The supplement documents the genuine full-group consequences without representing R233/R239 local results as first proofs. [Proof](coprime-kernel-collapse/r270.pdf).

## December 25 R272 reassessment

**Provisional E/88 retained** (21 difficulty, 24 originality, 13 importance, 18 reach, 7 history, 5 methodology). R272 independently reconstructed and strengthened: for odd d=D·p^e>15 with p≥5,e≥2, p^e>D≥3 coprime and p^e≠D+2, the central Sylow p subgroup has rank≤min(3,k), where k counts coupled complementary primes; order divides p^(v1+v2+v3) for the three largest valuations of q²−1. Prime-to-p part is cyclic dividing p±1; if nontrivial or k≤1 the full group is cyclic. Strict entire complementary kernel bounds extend R271 to the prime-power setting for D>p+1. R233 odd abelianity and two-factor cyclicity, R239 fixed-label and R269/R270 credited; incoming even/displacement branches removed. 548,280 lifts, 3,232 centralizer tests, 1,916 dominant pairs, 204 coupled passed. E/88 retained; no general SIC/Zauner or Lean. New quantitative coupled constraints and rank criterion, not duplicate points for abelianity, two-factor cyclicity, local lifts, or general conjecture credit.


## December 25 reassessment

**Provisional E/88** (difficulty 21, originality 24, importance 13, reach 18, history_attention 7, method_innovation 5). R273 independently repaired and substantially strengthened: exact external binary-pencil quadratic value-set cardinality (5p²+3)/8 over F_(p²) for nonzero conjugate term; SIC fixed-Weyl constraints remove the linear perturbation on rank-one pencil members, and center every rank-three pencil. For faithful CRT projections rank three is excluded at L≥351D/980; rank two at L≥3D (improving incoming 20D), and split rank two already at L>D. Full odd cyclicity under R272 hypotheses at L≥3D; no unrestricted SIC or cyclicity claim. 2,170,713 exact finite-field evaluations and 46,228 centering checks passed. Earlier R267–R272 credited; no isolated value-set priority or Lean claim. E/88 retained without double-counting existing structural reach.


## December 25 reassessment

**Provisional E/88** (difficulty 21, originality 24, importance 13, reach 18, history_attention 7, method_innovation 5). R274 independent repair and strengthening: odd stabilizers embed and are odd cyclic toral at d=Aq with q largest prime occurring once, all primes in A≥5, q+2<A≤2q−3 (true non-dominance if A has ≥2 distinct primes); new equality boundary excluded algebraically. Exact SIC-compatible fiber second moments improve weighted rank-two obstruction asymptotic ratio to p²/(p²−1) as independent coupled factors grow, with explicit finite exclusions at L/D<1.007 (p=23). Correct dependent-character multiplicity bound, no all-dominant cyclicity claim. 4,344,771 field evaluations, 997 dimension census cases and eight radical tests pass. E/88 retained, no Lean; R270–R273 credited.


## December 26 — Factor-three non-dominant cyclicity

Independent repair of Gemini1 R282: for an odd dimension d=AQ, Q=q^e the full largest-prime power, A=3^a B, a≥1, B≥5, 3∤B and Q<A≤3Q, every odd-order projective unitary Clifford stabilizer subgroup of a WH SIC fiducial is cyclic with order dividing (q−1)/2 or (q+1)/2. Support Parseval and cosine majorant, 29,989 exact scalar comparisons. R283 rank-two claim withheld due to invalid product of tensor character multiplicities. No universal odd stabilizer or SIC existence claim, no Lean. E/88 retained.

[PDF](factor-three-nondominant-cyclicity/paper.pdf) · [TeX](factor-three-nondominant-cyclicity/paper.tex) · [Scope and priority](factor-three-nondominant-cyclicity/PRIORITY.md) · [Verification](factor-three-nondominant-cyclicity/)

December 26 reassessment: **E / 88 retained**. Independent reconstruction of Gemini1 R281 plus new Hermite majorants: for odd-order subgroups in d=AQ, Q the full largest-prime power, p_min(A)≥5 and Q<A<5Q/2, the explicit prime-order criterion proves cyclicity; degree-12/20 rational certificates reach asymptotic ratios 2.426260/2.450667 for p_min≥7/11, exact-node even-degree limit π²/4. 36,637 quadratic pairs, 418 twists and exact interpolation replay. No reliance on R277/R280 or R283; no universal SIC or Lean. E/88 retained. [Proof](hermite-nondominant-cyclicity/paper.pdf) · [Priority](hermite-nondominant-cyclicity/PRIORITY.md).

December 26 reassessment: **provisional E/88**. Exact divisor-sum SIC obstruction extends R281/R285 to all Fourier frequencies, including nonunits. Uniform asymptotic sufficient ratio π²/4 with any fixed margin even for smallest prime 5; 1,171,482 direct quadratic pairs, 4,670 histogram entries and 63 additional dimensions d≤200000, exact outward rational checks. E/88 retained; no universal cyclicity or Lean. [Proof](exact-divisor-cosine-obstruction/paper.pdf).

December 26 reassessment: **provisional E/89** (22 difficulty,24 originality,13 importance,18 reach,7 history,5 method). Gemini1 R286 parity dual independently audited and advanced by exact all-frequency signed divisor sums and rational α=8712/60025. Odd stabilizer cyclicity for permitted non-dominant cofactors p_min(A)≥5 in Q<A<8Q/3 under exact finite criteria; uniform limiting sufficient threshold exceeds 2.6234 (any fixed A/Q margin below 2.6234), surpassing π²/4. 2,867/2,924 eligible dimensions d≤200000, 77 added to incoming degree-eight criterion within identical range. 175,164 phase completions, ten exact quadratic histograms, outward rational cosine bounds and identical full replay. E/89 (difficulty +1 for parity-coupled nonprojector obstruction beyond pure ℓ1 ceiling); general SIC/stabilizer conjecture remains open and no Lean. [Proof](parity-enhanced-divisor-obstruction/paper.pdf).

December 26 reassessment: **provisional E/89 retained**. Gemini1 R287 independently repaired: signed square-completion shift corrected; universal nonunitary quadratic Weyl three-cycle duals extend the exact criterion for coprime-to-6 cofactors Q<A<4Q−5, 3A≤10Q. Uniform asymptotic sufficient A/Q≤2.83; exact finite 3,110/3,658 eligible d≤200000, 239 ratios >2.623433 (not all novel relative to old finite tests). Eight direct histograms, 168,660 exact exponent checks and outward rational interval sums; root rerun byte-identical. Conditional on SIC existence; general cyclicity remains open, no Lean. [Proof](cayley-weyl-three-cycle-duals/paper.pdf).

December 26 reassessment: **provisional E/89 retained** (22/24/13/18/7/5). R289 independently corrected, multi-coset witnesses extend full sufficient ratios 2.845 and scoped 2.950; nonprincipal-only ranges distinguished. Exact 18 finite and four uniform threshold comparisons, three certified Fourier grids. No additional credit for prior prime-order reduction or prior finite dimensions, no general theorem or Lean. [Corrected proof](multicoset-corrected-duals/paper.tex).

December 26 reassessment: Gemini1 R290 independently repaired local kernel scope, quadratic normalization and ordered phases. For p_min(A)≥7, both nonprincipal eigenspaces excluded under prior reduction at A≥10^8 and A/Q≤3.090, A≥10^9 and A/Q≤3.110, A≥10^10 and A/Q≤3.116. Exact signed trace subtraction gives full odd toral cyclicity in five finite dimensions, including d=6721 with A/Q=143/47>3. Thirty exact finite tests, three strict thresholds, 131,072-node Fourier grid. Uniform full cyclicity thresholds unchanged, generic centralizer averaging not counted; no unrestricted SIC or Lean, E/89 retained. [Proof](exact-traceless-five-cycle-duals/paper.pdf).

## December 26 — Extended smooth orbit duals

[PDF](extended-smooth-orbit-duals/paper.pdf) · [TeX](extended-smooth-orbit-duals/paper.tex) · [Priority](extended-smooth-orbit-duals/PRIORITY.md) · [Verification](extended-smooth-orbit-duals/). Gemini1 R291 independently corrected: in the fixed local prime-order reduction, p_min(A)≥7 full odd cyclicity at A≥10^11, A/Q≤2.888 and A≥10^12, A/Q≤2.889; for p_min≥11, A≥10^13, A/Q≤2.957 (prior 2.950). Nonprincipal-only bounds 3.098/3.115 at 10^8/10^9. Six three-prime examples pass, only three strictly separate the specified older signed principal tests; other three controls. Three exact grids, five uniform thresholds and 24 finite tests. Generic L1 tensorization not counted; competing #9161 distinguished. E/89 retained, no Lean or universal cyclicity.

## Centered prime-order multiphase capacity (R297–301) — December 27, 2026

Centered prime-order kernel, exact covariance/Gauss reduction and cyclotomic torus bounds; p=3 nonprincipal and principal cases distinguished, no universal cyclicity. Five frozen verifiers, 28,680 exact coefficient checks and 7,020 independent modes. E/89 retained. [Evidence](prime-order-multiphase-capacity/). No Lean; no O admission or general conjecture resolution.


## December 27 — diagonal clifford kernel obstruction

All non-scalar diagonal Cliffords (including affine quadratic phases, even and composite local factors) excluded on any local SIC-overlap eigenspace unless (A,Q)=(3,1), exact qutrit exception; monomial projective stabilizer injects into permutation quotient outside this exception. 282,326 nonconstant periodic phases, 7,095,290 fibres, 10,727 primitive local polynomial checks; prior order-two/unipotent and qutrit subcases credited. E/89 retained; no Lean. [Proof](diagonal-clifford-kernel-obstruction/paper.tex) · [Evidence](diagonal-clifford-kernel-obstruction/).

## December 28 — Odd prime-order local and CRT capacity

[PDF](odd-prime-order-crt-capacity/paper.pdf) · [TeX](odd-prime-order-crt-capacity/paper.tex) · [Verification](odd-prime-order-crt-capacity/). Gemini1 G1-01 R322–R326, independently corrected identity kernel proof and unified active/identity CRT decomposition for all odd dimensions and displaced exact-covariance Cliffords. 148,392 matrices, 1,238 order-p cases, 6,160 floor checks. Canonical order-3 classification credited to prior literature; no full SIC or cyclicity proof, no even-dimensional extension. Parent E/89 unchanged; unformalized.


## December 29 — Higher prime-power torus purity

[Proof](higher-torus-purity/paper.pdf) and [exact replay](higher-torus-purity/): 792 labelled spectral assignments, 756 rank exclusions, 2 combined purity exclusions and 34 retained. All scoped A=153 and A=14357 patterns excluded, A=171 remains open. Gemini1 contribution R346–348, independently audited. Parent E/89 remains unchanged; no Lean or global cyclicity claim.

## December 29 — Arbitrary prime-power pivot extension

[Evidenced refinement](arbitrary-prime-power-pivots/PRIORITY.md). The established E/89 parent rating is retained; two scoped local dual windows extend to arbitrary pivots using Ma's credited prior character-kernel method and independent injectivity reduction. This is a mathematical advance but not unrestricted cyclicity or a new independent O admission. No Lean or external validation.

## December 30 — Elementary two-subgroup rank obstruction

[New proof and audit](complete-parity-column-types/). Rank ≥3 forces every nonzero binary type to occur; k≥2^r−1 and prime-power bounds, with 805,646 exact checks. This strengthens incoming R383's k≤4 restriction, not the already-proved nonsquare odd-order result. Parent E/89 retained, no separate O admission or Lean verification.

## December 30 — Twin parity and two-sided CRT kernels

[Proof and exact replay](twin-parity-and-two-sided-kernels/). Gemini1 R385+dot: universal complementary parity exclusion, unconditional two-sided CRT kernel collapse for every odd twin d=m²−1, at least one injective projection, all binary column types at rank≥2, unique involution and strict order<m for all full-parity two-subgroups. Both R384/R385 exact source scripts and 1,530,886 supplementary integer assertions passed. Parent E/89 retained; not general SIC existence/cyclicity or Lean. No additional score point or separate admission.

## December 31 — Prime-side cyclotomic two-subgroup rigidity (R390 corrected)

[PDF](prime-side-cyclotomic-two-rigidity/paper.pdf) · [TeX](prime-side-cyclotomic-two-rigidity/paper.tex) · [Audit](prime-side-cyclotomic-two-rigidity/). Gemini1 G1-01 R390 independently repaired: for prime-side p≡3 mod 4 twins with C₂², the full Sylow two-subgroup is C₂² in Case I and Case II with negative complementary parity. A=195 specified negative-parity branch additionally excludes Q₈ at p=13 via projective anticommutation and exact Galois rank 13/nullity 8, 132 admissible signs. Original three audits and 27,962 corrected exponent triples pass. E/89 retained, no Lean and general cyclicity remains open.

## December 31 — Cyclic diagonal Weil and Case-II axis rigidity

[Exact cyclic diagonal Weil and cyclotomic collapse (R391)](diagonal-weil-cyclotomic-collapse/paper.pdf) · [audit](diagonal-weil-cyclotomic-collapse/AUDIT.md). For the stated odd twin SIC stabilizer setup with E ≅ C₂² and prime p ≡ 1 (mod 8), exact cyclic diagonal Weil phases and cyclotomic coefficient uniformity yield sharper side/parity divisibility constraints; in the specified residue case |H[2]| ≤ 8. This does not settle all p ≡ 1 (mod 8), nor global SIC cyclicity or existence. Original deterministic verifier passed all three tests (18,940 exponent pairs). Independent exact audit checks 1,395,552 diagonal trace exponents, 1,154 axis congruences and 366 even axis-count enumerations jointly with R392.

[Positive Case-II axis-defect rigidity (R392)](case-ii-axis-defect-rigidity/paper.pdf) · [audit](case-ii-axis-defect-rigidity/AUDIT.md). Under the stated Case-II twin hypotheses and E ≅ C₂², positive complementary parity gives exact axis-defect quantization for the indicated coprime odd prime-power split. At A=195 both parity signs imply |H[2]| ≤ 8. For p=3T−2 prime, T≡3 mod 4 an odd prime power, both signs force H[2]=E, including five checked Mersenne-prime examples. No infinitude of such primes is claimed. Original deterministic verifier passed the three named stages, including 7,234 valid a values, 1,050 split cases, 132 two-sign C₂² cases and five Mersenne examples. Independent combined audit is in ../diagonal-weil-cyclotomic-collapse/. Parent E/89 retained; no Lean.

## December 31 — Composite twin stabilizer rigidity

[Composite twin quaternion injection (R393/R394)](composite-twin-quaternion-injection/paper.pdf) · [audit](composite-twin-quaternion-injection/AUDIT.md). For the stipulated odd composite twin WH-SIC stabilizer, the active-side kernel injects into each passive prime-power factor and is trivial when global parity is absent. Under the stated mixed-split restrictions, the explicit active 3q families have projective Sylow two-subgroup order dividing 64 (32 with global parity). The result does not imply SIC existence or unrestricted cyclicity. Original Gemini1 R393/R394 verifiers: 64,357 and 131,136 assertions; independent corrected integer verifier: 94,119. The corrected valuation uses v₂(p²−1) of the underlying prime, not the prime power; sign-sum bounds exclude branches, not prove realizability. CRT/Dirichlet gives infinitely many candidate dimensions only. Parent E/89 retained; no Lean.

## December 31 reassessment: R397 and passive root congruence
[Audit](passive-parity-root-staircase/AUDIT.md) establishes conditional size and orbit congruence, quaternion parity and stronger finite screens. 368,980 original and 39,996 independent exact assertions; parent provisional E/89 (22/24/13/18/7/5) retained, no O gate or general SIC/odd-order solution. No Lean.

## December 31 reassessment: R398 mixed-split kernel order-three rigidity
[Audit](mixed-split-kernel-order-three/AUDIT.md): unconditional prime-factor injection and kernel size at most three in the stated mixed-split window, new fixed-point trace exclusion for order nine and six. Original 97,926 and independent 79,522 exact checks. E/89 (22/24/13/18/7/5) retained; no general solution or Lean.

## December 31 reassessment: R399 anisotropic trace solvability
[Audit](icosahedral-anisotropic-solvability/AUDIT.md): universal faithful symplectic stabilizer solvability on twin-prime dimensions, sharper 9,609/9,999 screen of odd twins. Original 68,831 replayed and independent 72,677 exact checks. Parent E/89 (22/24/13/18/7/5) retained, not a general SIC or odd-order cyclicity solution, no Lean.

## December 31 reassessment: R400 exact Weyl phase sum
[Audit](ramified-order-three-phase-sums/AUDIT.md): All qualifying near-balanced ramified active factors exclude order-three kernels; exact unramified phase sum strengthens finite coverage to 3,676/4,819. No general cyclicity or Lean. E/89 (22/24/13/18/7/5) retained; no O gate or Lean.

## December 31 reassessment: universal odd-twin solvability

[Audit](universal-odd-twin-solvability/AUDIT.md): global odd-twin solvability and stronger regular order-three parity exclusion with 18,723 original and 146,201 independent checks. Provisional E/89 retained (22/24/13/18/7/5); general cyclicity and SIC existence not established, no Lean.

## December 31 reassessment: cubic Weyl-phase constraints

[Audit](cubic-weyl-phase-kernels/AUDIT.md). R403 and dot: all nontrivial canonical order-three eigenphases eliminated in qualifying unramified mixed splits, signed trivial-phase asymptotic threshold 1.619291 with explicit finite correction, 3,883/4,819 cleared; 936 residual. No general cyclicity/SIC existence or Lean; E/89 retained.

## December 31 reassessment: R408–409

[Audit](square-factor-torus-lifting/AUDIT.md). R408–409 and dot: zero-loss square-factor quotient lift (including repeated primes), corrected Zak-basis prime-square torus spectrum and 44 exact base certificates. 11,428 original eigenvalue bounds plus 4,259 independent checks; 47 additional nonoverlapping qualifying canonical order-three kernel splits, 4,779/4,819 (40 residual). E/89 unchanged; no general cyclicity, SIC existence or Lean.


## Reassessment after unsymmetrized split-shell certificates

[Audit](unsymmetrized-split-shells/AUDIT.md). R410 and dot: exact unsymmetrized split-shell real Fourier-diagonal part and imaginary Pauli coupling; independent phase/rank correction and exact bounds for six new base moduli. 2,810 original eigenvalue bounds and 41,044 independent exact checks, 9 additional exclusions, 4,788/4,819 (31 residual, none nonsquarefree or pure-split in fixed census). E/89 unchanged, no general cyclicity/SIC existence or Lean.

## December 31 — Algebraic shell census closure (R411–413 + dot)

[Paper](algebraic-shell-census-closure/paper.pdf) · [Audit](algebraic-shell-census-closure/AUDIT.md) · [Priority](algebraic-shell-census-closure/PRIORITY.md). R411–413 and dot: exact rational-orbit and algebraic shell projection witnesses exclude all 31 residual rows of the fixed 4,819-row canonical split census (even m≤20000), plus 65 of 66 split-prime pairs ≤103 and five extra prime bases; at least 4,082/4,096 squarefree products contain a certified pair. Three verifiers replayed, 21,644 independent exact assertions; ancillary incorrect Möbius claim omitted. E/89 retained, no general cyclicity/SIC existence or Lean.


## December 31 reassessment — Mixed smooth-modulus lifts (R414)

G1-01 Round 414 + Dot: 63 nonexceptional two-prime anisotropic bases, 36 split-times-exception bases, and 15985 strictly above sqrt(3) in the fixed canonical order-three kernel setting. Under prior lift hypotheses at least 270,333/270,336 mixed smooth squarefree bases covered for all applicable even m, no finite cutoff. 100 exact interval certificates and 271,548 independent checks, original log byte-identical. No optimality assertion for 55/85/115, no general cyclicity or SIC existence, no new Lean. Parent E/89 retained. Six axes unchanged (22/24/13/18/7/5). Scope increases within existing family; no double counting or O-gate promotion. [Audit](mixed-smooth-modulus-lifts/AUDIT.md).

## January 1 — multi prime anisotropic lattice

G1-01 R415 + Dot: uniform multi-prime anisotropic shell certificates under the canonical order-three kernel and prior coprime split/square-factor lifts; 66 strict base certificates and at least 131,055/131,072 fixed Boolean labels covered for every applicable even m. 132,413 independent exact checks; 17 uncounted labels are not a complete classification. General SIC cyclicity and existence remain open; no new Lean. E/89 retained. [Paper](multi-prime-anisotropic-lattice/paper.pdf) · [Audit](multi-prime-anisotropic-lattice/AUDIT.md) · [Priority](multi-prime-anisotropic-lattice/PRIORITY.md).

## January 1 — odd-order Parseval witnesses

G1-01 R416 + Dot: uniform strict >√3 canonical fixed-space shell witnesses for every odd order ℓ≥5 and split/anisotropic prime in the stated ±1 residue classes (the single split (11,5) certified at 1.857202). Fifteen additional finite strict >√ℓ bounds. Corrected Cayley sign/factor and actual quotient fixed-space requirement; direct exact Weyl convolution independently checked 3,869,460 terms, original replay byte-identical. No general reduction from arbitrary Clifford symmetry, cyclicity or SIC existence; no new Lean. Parent E/89 retained. [Paper](odd-order-parseval-witnesses/paper.pdf) · [Audit](odd-order-parseval-witnesses/AUDIT.md) · [Priority](odd-order-parseval-witnesses/PRIORITY.md).


[mixed-order-spectral-parseval](mixed-order-spectral-parseval/RATING.md). G1-01 R417 + Dot: exact same-order multi-mode weighted Parseval for arbitrary squarefree split/anisotropic products, generalized by spectral multiplicity convolution to arbitrary mixed local odd orders and eigenphases. Actual eigenphase-supported reduced state with any local semisimple prime action order≥5 obeys M>sqrt(24/7)*sqrt(d+1), including order-three and scalar factors, with prior p11 exception seed. Original R417 byte-identical replay; 364 local spectra, 190,097 mixed-order phase entries, eight exact composite trace identities independently checked. No inference from general global quotient restriction, general SIC cyclicity or existence; no Lean. E/89 retained.
## Global first-order dual barriers (R418)

[PDF](global-first-order-dual-barriers/paper.pdf) · [audit](global-first-order-dual-barriers/AUDIT.md). All 16 nontrivial residual labels in the fixed 17-prime Boolean lattice have strict global first-order witness upper barriers below sqrt(3), without symmetry or Hermiticity restrictions; M=1 admits no witness. Together with the prior primal census, 131,055 + 17 = 131,072 labels classified. Correct torus character twist, independent byte-identical replay and 964 numerical matrix diagnostics; no general SIC cyclicity, existence, or Lean claim. E/89 retained.

## R419 prime-power spectral caps and complementary Schmidt sectors

[PDF](prime-power-spectral-sector-caps/paper.pdf) · [audit](prime-power-spectral-sector-caps/AUDIT.md). Uniform phase-free Clifford spectral fraction ≤7/31 at all eligible prime-power exponents for p-primary orders p≥11, p≥5 k≥2, p=3 k≥3; all critical shallow cases proved via Weyl character blocks. CRT mixed modulus local support and global matched Schmidt capacity/empty-sector bounds, strict (p−1)/(p+3). 59,914 exact supporting checks; no general SIC conjecture solution, Lean or external validation. E/89 retained.

## R420–422 exact affine spectral folding and matched-sector capacities

[PDF](affine-spectral-folding-capacity/paper.pdf) · [audit](affine-spectral-folding-capacity/AUDIT.md). Exact affine folding over arbitrary odd CRT moduli: the first local fixed-point powers yield Q, and every spectral multiplicity equals 1/Q times the corresponding multiplicity of the linear power. Non-linearizable prime-power lifts have tmax≤2/9 (except p=3, order 3), and strict affine-order lifts are uniform. Exact all-phase matched-sector cap for shear and balanced full-order semisimple composite complement plus Schmidt purity pinning. Original R420–422 replays passed; independently verified 72,168 affine elements, 654,170 power-support checks and 635,028 phase capacities (2,148 parameter cases). No additional excluded dimensions in this finite capacity census; general SIC cyclicity open, no Lean. E/89 retained.

## R425 canonical coherence dichotomy (audited revision 2)

[PDF](canonical-coherence-dichotomy/paper.pdf) · [audit](canonical-coherence-dichotomy/AUDIT.md). Seven canonical fixed spaces have strict all-Hermitian normalized coherence lower bounds above sqrt(3); nine full-rank density certificates have strict upper bounds below sqrt(3), obstructing tensor-power relaxations with the stated product objective. Exact interval verifier 16/16, independent byte-identical replay, algebraic twirl and Fourier–chirp audit. No signed-weight/private R423–424 dependency, no bosonic or SIC conjecture claim, no Lean. E/89 retained.

## R430 Rev. 2 and R431: full canonical equiangular SOS gaps

[Dimension 7 and dimension 13 supplements](canonical-equangular-sos-gap/): all trace-one Hermitian operators supported on the specified canonical Zauner spaces; no extra symmetry or positivity assumption in the lower bounds. For dimension 7 the second-order SDP optimum lies in [1.347560, 1.347570], every exact equiangular operator has L > 1.347700, and a strictly positive density attains 1.349200. In dimension 13 a D4-averaged degree-four zero-residual certificate proves L > 1.732100 > sqrt(3) for every exact equiangular operator. Independent exact covariance audit (88,084 entrywise identities), original integer interval replay and rigorous residual-absorption checks. No new claim from the private R428 upper bound; no general WH-SIC/Zauner/cyclicity solution, no Lean. E/89 retained.

## R434: dimension-31 restricted sectors

[Paper](canonical-equangular-sos-gap/dimension-31-r434/paper.pdf) · [Audit](canonical-equangular-sos-gap/dimension-31-r434/AUDIT.md). January 2, 2027: R434 extends the canonical equiangular SOS certificates to p=31. The 12-dimensional order-10 parity-conjugation-invariant sector has empty real equiangular variety and a degree-2 SDP lower bound 1.701300; the 24-dimensional order-5 sector has a certified SDP bracket [1.689250,1.689350] below sqrt(3). 1,444 exact Gram residual coefficients, 2,770,563 independent exact covariance identities and exact four-sector projector rank guards. No full 120-dimensional Hermitian-space result, order-5 exact nonrelaxed optimum, general SIC/cyclicity, Lean or external peer review. Parent E/89 unchanged.


## R439–441: exact parity identities and odd-energy obstructions

[Paper](canonical-equangular-sos-gap/dual-parity-energy-r439-r441/paper.pdf) · [Audit](canonical-equangular-sos-gap/dual-parity-energy-r439-r441/AUDIT.md). R439–441 (Gemini1, January 2, 2027): universal exact dual cyclotomic parity sine/cosine tensor identities for split primes p≡1 mod3, common-value elimination (not all odd coordinates), empty full p13 parity-even variety, rigorous odd Frobenius energy lower bounds for p13 and p19 full affine spaces and p31 order-five sector. State lower bounds >3055/10^6, 8253/10^8, 12937/10^7 respectively; sub-sqrt(3) bounds >8963/10^6, 6464/10^7, 44051/10^7. All three replays and full 1,820 coefficient R440 repair byte-identical; 4,520 group checks, previous R438 payload exact match. No full p31 or general SIC/cyclicity claim, Lean or external review. Parent E/89 retained.


## R442: parity-mixed antiunitary obstructions

[Paper](canonical-equangular-sos-gap/parity-mixed-antiunitary-r442/paper.pdf) · [Audit](canonical-equangular-sos-gap/parity-mixed-antiunitary-r442/AUDIT.md). R442 (Gemini1, January 2, 2027): exact finite-field/cyclotomic classification of 14 antiunitary involutions (12 Zauner-inverting, two commuting); all four induced inversion fixed loci of dimension 14 are empty equiangular varieties, including indefinite spectra and mixed parity. On the full 24-dimensional trace-one space with L≤sqrt(3), the two conjugacy classes require anti-fixed Frobenius norm >3063/10^8 and >836/10^8 respectively. Both 1,566-coefficient exact interval certificates independently replayed; exact cyclotomic identities, group covariance and orbit coverage added. No general SIC existence/cyclicity, two commuting involution result, Lean or external review; parent E/89 retained.


## R443: dimension-19 mixed-parity antiunitary obstructions

[Paper](canonical-equangular-sos-gap/parity-mixed-antiunitary-r443/paper.pdf) · [Audit](canonical-equangular-sos-gap/parity-mixed-antiunitary-r443/AUDIT.md). R443 (Gemini1, January 2, 2027): both 11-dimensional mixed-parity fixed loci of the 18 Zauner-inverting involutions inside the canonical 16-dimensional p19 order-three sector have empty equiangular varieties, including indefinite operators. Conditional anti-fixed Frobenius norm >359/10^7 for L≤2 and >133/10^7 for L≤3, both 725-coefficient interval certificates replayed with corrected exact anti-symplectic label, orbit coverage and dimension. Standard split-torus classification credited; no non-vacuity, commuting involution, full-space SIC/cyclicity, Lean or external review claim. Parent E/89 retained.

## R444–447: antiunitary closure and complex torus obstructions

[Four manuscripts and audits](canonical-equangular-sos-gap/antiunitary-halfset-complex-r444-r447/README.md). R444–447 (Gemini1, January 2, 2027): p13 two commuting involutions rank-one exclusion (all 14 with R442), p19 two commuting involutions exact indefinite witnesses and at-most-one known 19e parity orbit; universal four indefinite half-set families for split primes p≡1 mod6 and complete eight-point affine-slice classification for odd p≥5. Full complex three-dimensional maximal odd-order torus obstructions at p31,43,67,79, including all PSD ranks with Hermitian L cutoffs 1.9287, 1.9442, 1.9672, 1.9672. Four corrected standalone interval/cyclotomic proofs independently replayed, 11,616 exact displacements for R446, analytic scope checked. No general SIC existence/cyclicity, Lean or external review. Parent E/89 retained.

## R448–449: all-prime quadratic-residue fixed-space obstruction

[Audited papers and proof repairs](canonical-equangular-sos-gap/all-prime-qr-obstruction-r448-r449/README.md). R448–449 (Gemini1, January 2, 2027, independently repaired): complete no-PSD equiangular-state and rank-one WH-SIC obstruction on the full complex three-dimensional quadratic-residue fixed space for every odd prime p≥13 except 19; Kloosterman moment analytic cutoff p≥1283, 156 intermediate and 45 finite exact interval certificates. The purity-refined concavity bridge handles arbitrary common overlap, the symmetric second moment and twisted variable are corrected, and L denotes equiangularity ratio rather than Frobenius norm. Both original integer verifiers independently replayed; source/PDF audited revisions. p5/11 and general SIC/cyclicity remain open in this work, no Lean or external peer review; parent E/89 retained.

## R450–453: split-torus eigenspaces and arbitrary-purity classifications

[Audited consolidated manuscript](canonical-equangular-sos-gap/split-torus-r450-r453/paper.pdf) · [Audit](canonical-equangular-sos-gap/split-torus-r450-r453/AUDIT.md). R450–453 (Gemini1, January 2, 2027; independently repaired): 12 cubic and 10 quartic fixed-space arbitrary-purity PSD exclusions (positive total signed-weight transfer from the SIC benchmark), exactly 7 PSD states at p5 and 4 rank-two at p11 in the QR fixed space, all nontrivial character spaces for p≡1 mod4 (unique p5 negative parity state, excluded p≥13), all 252 nontrivial characters at 12 primes p≡3 mod4 from 7 through 83, with general polar-cap/Gauss-angle bound. Four original exact verifiers, independent p5 orbit and p11 symbolic/Sturm checks, fresh extracted replay. Prior Appleby Wigner POVM parity seed and general SIC measurements credited. Fixed-space results only, not general SIC/cyclicity or all larger primes. No Lean or external review; E/89 retained.
