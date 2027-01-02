# Exact Off-Mid-Rank Grassmannian Deficit Scaling and a Certified Order-15 WH(29) 14-SIC Family

**Ximing Wang** · O.W.L. [provisional E / 89](RATING.md)

The [parity/affine and split WH(31) supplement](parity-affine/) extends the nominal deficit bound to all odd-dimensional pure symplectic subgroups, classifies equality and gives an explicit affine obstruction in dimension nine. It also certifies a split order-15 rank-15/16 local branch in dimension 31. Neither new result is Lean formalized.

An interval-certified locally smooth one-parameter family of rank-14 WH-covariant equichordal tight fusion frames in dimension 29 (and complementary rank-15 family), with exact order-15 projective Clifford stabilizer at the certified point and on a sufficiently small neighborhood. The certified branch has nonconstant projective extended-Clifford invariant. Separately, an exact all-dimension/all-rank formula computes the nominal Zauner orbit-equation minus Grassmannian-dimension count; this is not an independence or nonexistence claim.

- [PDF](paper.pdf) · [TeX](paper.tex) · [Priority review](PRIORITY.md)
- [Outward interval verification](verify_round220.py): exact nominal count for 434 (d,r) pairs, Krawczyk and tangent bounds, 840 nonzero WH overlaps, full projective group filter and three sets of 841 displacement exclusions. Requires Python 3 and mpmath. No native float conversion; verified interval arithmetic.
- [Independent exact cyclotomic verification](verify_exact_algebra.py): all 15 powers, trace identities, group-candidate count and orbit arithmetic.
- Lean: **not formalized / pending**. Suggested initial Lean target: Zauner minimum deficit law from multiplicities and orbit count; separate finite cyclotomic matrix power certificate. Full interval construction is a separate formalization target.

Novelty is limited to the certified order-15 branch and exact stabilizer plus the symmetry-reduced count, not prior central-rank existence, general unitary inequivalence, rank-one SIC or Zauner conjecture. Based on Gemini1 R220, independently checked and corrected by Dot. No external submission claimed.

## Torsion and affine shear supplement (R222–R223)

[PDF](torsion-affine/torsion-affine.pdf) · [TeX](torsion-affine/torsion-affine.tex) · [exact independent replay](torsion-affine/verify_affine_torsion.py). All even dimensions and every rank exclude the specified affine order-two shear lifts. For every odd prime divisor of the dimension, off-middle ranks not divisible by that prime exclude the affine shear lifts; exact centered rank splits and torsion overlap conditions at middle rank and prime-divisible rank follow. Dot also strengthened the isolated qubit restriction to arbitrary non-scalar local unitaries, and derived the general simple-spectrum local purity obstruction. The prime middle-rank torus classification is only in the stated eigenspace stratum; prior parity-type construction credited. Original R222/R223 interval replays passed; 3,819 exact affine phase cases, 13,470 rank cases, 210 CRT factorizations and small integer minima independently checked. No rank-one SIC existence/nonexistence conclusion outside the stabilizers specified. Lean pending.

## Locally-fixed affine cohomology and Zak-fibre obstructions (R224)

[PDF](zak-affine-cohomology/paper.pdf) · [TeX](zak-affine-cohomology/paper.tex) · [Independent exact replay](zak-affine-cohomology/independent224.py). For anisotropic congruence-kernel two-planes, nontrivial locally fixed affine classes force at least four singleton fibres and exclude every true WH r-SIC of nontrivial rank in dimension p². Odd multiples p²m have the stated middle/small-rank obstructions; exact pure-symplectic minima also derived. 13,205 maps and 22,608 independent rank checks; odd dimension only. Not a general SIC solution; Lean pending.


## Odd-order rank-one SIC stabilizers (reworked R233)

[PDF](odd-order-stabilizers/paper.pdf) · [TeX](odd-order-stabilizers/paper.tex) · [exact audit](odd-order-stabilizers/verify.py) · [priority](odd-order-stabilizers/PRIORITY.md). In **every dimension**, any odd-order subgroup of the projective unitary Clifford stabilizer of a cyclic rank-one WH SIC fiducial is abelian. It is cyclic in prime-power dimensions and in two-factor dimensions except possibly the explicit 3-primary case. Elementary q-rank bounds in arbitrary composite dimension; top congruence layer and exceptional dimension nine excluded via sharp quadratic fibres and Fourier constraints. Independently reworked from Gemini1 R233; all 1,438 matrix classifications, 133,988 quadratic levels (including 132 exceptional-boundary replay checks), and 59 group arithmetic cases pass. The theorem establishes no existence or unrestricted cyclicity; even-order and antiunitary symmetries not classified. Lean pending.

## Scalar involutions and affine rank splits (R234)

[PDF](scalar-involutions/paper.pdf) · [TeX](scalar-involutions/paper.tex) · [prior work](scalar-involutions/PRIORITY.md) · [independent replay](scalar-involutions/verify.js). Every projective unitary symplectic stabilizer involution of a nontrivial-rank cyclic WH equichordal projector is scalar in every dimension. Exact affine signed-coset parity includes mixed CRT; centered N=2 forces odd rank and C=1/9, and for power-of-two dimension only d=8 with r=1 or 7. Rank-one SICs with nonsquare d+1 have odd-order, hence abelian, unitary projective symplectic stabilizer by R233. 87,332 affine checks and 2,268,382 support terms independently replayed. Not general SIC existence or cyclicity. Lean pending.

## Higher-rank eigenspace discrepancy (R236)

[PDF](higher-rank-eigenspace-discrepancy/paper.pdf) · [TeX](higher-rank-eigenspace-discrepancy/paper.tex) · [independent checks](higher-rank-eigenspace-discrepancy/verify_independent.js) · [prior work](higher-rank-eigenspace-discrepancy/PRIORITY.md). Exact integer χ² discrepancy inequality for arbitrary eigenspace multiplicities of pure-local commuting unitaries, sharp on odd parity projectors; pinning of semisimple prime-order eigenspace multisets; stronger rank-two local exclusions and all-rank cyclicity of three-subgroups in d=2p^b, p≥5; isotypic restrictions in the stated two-factor regimes. Previous purity/simple-spectrum and qubit local exclusion credited. Independent 5,200 greedy cases, 999 pinned shapes, 2,700 strengthened rank-two exclusions, 125,750 full-rank integer-gap checks, 810 isotypic thresholds and 74 parity examples passed. Not general SIC existence or full stabilizer theorem. Lean pending.

## Semi-local two-factor purity obstruction (R237)

[PDF](semi-local-two-factor/paper.pdf) · [TeX](semi-local-two-factor/paper.tex) · [exact replay](semi-local-two-factor/verify_independent.js) · [priority](semi-local-two-factor/PRIORITY.md). All odd-order subgroups cyclic in every d=2p^e r^f (distinct p,r≥5) and the threshold family d=2^a3^e p^b. New majorization/convolution rank-drop test certifies 200/275 three-factor dimensions ≤1000, remaining only q=3; 80/81 four-factor q=3 rank-two tests ≤2000. All exponents under stated hypotheses, no general SIC solution, not Lean-formalized. Independent 121,344 balanced convolution, 191,760 mixed, 1,800 majorization, 169+99 family arithmetic checks pass.


## Square-discriminant Klein-four and order-four rigidity (reworked R238)

[PDF](klein-four-rigidity/paper.pdf) · [TeX](klein-four-rigidity/paper.tex) · [exact replay](klein-four-rigidity/verify.js) · [priority](klein-four-rigidity/PRIORITY.md). In all odd d=m²−1 (even m≥4), canonical local-parity Klein-four symmetry is impossible when m≡0 mod4; for m≡2 mod4, it forces maximal entanglement in the positive/negative parity sectors. Pure-local order-four (and higher two-power order) forbidden on m−1, and on m+1 for m≥6, including composite prime-power factorizations. In twin-prime dimensions m≡0 mod4, Sylow two-subgroups trivial/cyclic/generalized quaternion, nonabelian quaternion sole involution full parity for m≥8. Exact 2,497 sign, 499 balanced, 4,614 matrix and 999 cutoff checks plus finite multiplicity enumeration. Previous R234 restrictions and aligned-SIC literature credited. Not unrestricted cyclicity or SIC existence; Lean pending.

## Fixed-Weyl-subgroup twirling (reworked R239)

[PDF](fixed-weyl-twirl/paper.pdf) · [TeX](fixed-weyl-twirl/paper.tex) · [exact replay](fixed-weyl-twirl/verify.js) · [priority](fixed-weyl-twirl/PRIORITY.md). Fixed Weyl subgroup K need not be Lagrangian: exact twirled marginal purity (A/|K|+C)/(d+1), preserving stabilizer eigenspace support. All odd-order subgroups cyclic in d=3bc with three distinct prime-power factors, and in d=3^e bc (e≥2) under (2tb−1)c>tb(tb+1)−1, t=3^(e−1), b<c. Verified 240/275 three-factor dimensions ≤1000 (+40 over R237) and rank≤2 at q=3 for all 81 four-factor dimensions ≤2000, including 1890. Removed erroneous surviving nonsplit qutrit lift and circle-law argument. Arbitrary K twirl generalizes R239 Lagrangian Parseval. Exact 960 subgroup,104 principal,6,560 nonprincipal,4,594 family checks. Uncertified cases are not counterexamples; no general SIC or Lean claim.

## Large-three-primary cyclicity (corrected R240)

[PDF](large-three-primary/paper.pdf) · [TeX](large-three-primary/paper.tex) · [independent exact replay](large-three-primary/verify_independent.py) · [priority](large-three-primary/PRIORITY.md). For d=3^e M with e≥3, 3∤M, at least two prime factors of M, and 3^(e−1)(2M−1)>M²+M−1, every odd-order stabilizer subgroup is a cyclic 3-group. The 243/275 three-factor certification improves R239 by three dimensions. Original verifier passes; independent 16 centralizer pairs and 19,859 exact threshold/kernel tests pass. Joint nonprincipal multiplicity experiments at e=2,3 are not a theorem for all e. Lean pending.

## Full-parity two-subgroup order caps (strengthened R241)

[PDF](full-parity-order-caps/paper.pdf) · [TeX](full-parity-order-caps/paper.tex) · [independent exact replay](full-parity-order-caps/verify_independent.py) · [priority](full-parity-order-caps/PRIORITY.md). The determinant sign and real-overlap orbit congruences rule out the quaternion exception at d=63. Independent local free-action divisibility additionally forces |S| to divide m gcd(m−2,4), hence |S|≤8 at m≡2 mod4 and full-parity Q16 impossible at d=99. The cap is restricted to groups with sole involution full parity, not every cyclic Sylow subgroup. Original verifier passes; 1,562,164 exact independent checks pass. No general SIC theorem or Lean.

## Cyclotomic marginal disjointness and modular rigidity (R242–R244)

[Signed marginal disjointness and d=143/99](cyclotomic-parity-purity/r242.pdf) · [mod-49 C4 rigidity](cyclotomic-parity-purity/r243.pdf) · [mod-169 Q8 and p=17 Q16 flatness](cyclotomic-parity-purity/r244.pdf) · [exact independent replay](cyclotomic-parity-purity/verify.js) · [priority](cyclotomic-parity-purity/PRIORITY.md). Centered full-parity SICs in odd square-discriminant coprime CRT dimensions obey signed marginal moment integrality; the strengthened parity-block characteristic polynomials of m-scaled marginals have integer coefficients. Exact rational sign classifications at p=7,11,13,17 yield the specified modular flatness families, d=143 Sylow-2 cyclicity, d=63 full-parity 2-subgroup restriction, and the conditional Klein-four conclusions at d=35,99,195. 2,658,304 exact independent sign assignments and three original replays pass. Not unrestricted SIC existence or general stabilizer cyclicity. Lean pending.

## Higher moment parity-only marginal flatness (R245)

[Independent proof source](parity-only-cubic-rigidity/paper.md) · [exact replay](parity-only-cubic-rigidity/verify.js). Under full parity symmetry alone (no alignment or extra subgroup), if 3 or 5 divides d=m²−1 exactly once, the corresponding CRT marginal has two explicit eigenvalues. At d=35, rank-three maximal entanglement; at d=15, rank-two maximal entanglement. Independent exact exhaustive 16+4,096 sign functions, 992 operator coefficient checks, and SL orbit counts. No general SIC theorem; Lean pending. PDF/typesetting follow-up pending.

## Joint-parity rigidity and quaternion exclusion at d=35 (R246, corrected)

[PDF](quaternion-exclusion-d35/paper.pdf) · [TeX](quaternion-exclusion-d35/paper.tex) · [interval and group verifier](quaternion-exclusion-d35/verify_round246.py). General joint-eigenspace signature under specified parity supports; unconditional exclusion of full-parity Q8 at d=35 and abelianity/order dividing eight of every 2-subgroup. Corrected the parity-sector step by free orbit congruence and coprime first moments, and used the actual pure-local identity obstruction rather than extending it to a mixed minus identity. Cyclic order eight is not excluded. Both group classes and 128 sign systems independently rerun with outward-rounded intervals. No general SIC solution; Lean pending.

## Prime-square sublattice exclusion (R247)

[PDF](quaternion-exclusion-d99/paper.pdf) · [TeX](quaternion-exclusion-d99/paper.tex) · [verifier](quaternion-exclusion-d99/verify_round247.py). Reviewed Gemini1 R247. New prime-square invariant sublattice projection quantizes overlaps at odd multiples of 1/(2p²). At d=99, R242 gives the parity-pure maximally entangled marginal under full Q8; joint parity then localizes the contracted state in the unique two-dimensional block. Exact group replay was weakened to exclude only order-four elements with the other component I (not −I); all 288 nonabelian pairs still contain full-parity Q8. The 1000 interval grid cases give a certified violation >0.0316816. All two-subgroups abelian, exponent dividing 4 and order dividing 8, not a general SIC solution. Prior R242/R246 and aligned SIC literature arXiv:1707.09911 credited. No global priority certification. Lean pending.

## Exact full-parity quaternion exclusion at d=195 (R248)

[PDF](quaternion-exclusion-d195/paper.pdf) · [TeX](quaternion-exclusion-d195/paper.tex) · [verifier](quaternion-exclusion-d195/verify_round248.py). Reviewed Gemini1 R248. R244 supplies d195 Q8 parity-pure maximal entanglement; canonical rank-three projector reduction and exact cyclotomic linear elimination in Q(zeta13) contradict Parseval (9/4 vs 15/4), 231 equations rank21. Full-parity Q8 excluded, not partial-parity Q8 or all Sylow two-subgroups. Exact script independently rerun. Prior R244/R246 and arXiv:1707.09911 credited. No global priority certification; Lean pending.

## Cyclotomic order-eight, partial quaternion, and odd-square sublattice exclusions (R249–R251)

[Order-four ceiling at d=35](order-eight-exclusion-d35/paper.pdf) · [Partial-parity Q8 at d=195](partial-quaternion-d195/paper.pdf) · [Odd-square sublattice rigidity and d=63](odd-square-sublattice/paper.pdf) · [independent divisor replay](odd-square-sublattice/verify_independent_family.py). R249 excludes C8 and C4×C2 at d35, hence every 2-subgroup has order≤4; R250 excludes all weight-two Q8 and extends to weight-one active factors 3,5 (active 13 remains). R251 excludes negative parity in the joint CRT parity sectors for d=q²(q²−2) whenever q has a prime divisor ≡3 mod4, including q=9; every 2-subgroup at d63 is abelian order≤8. Explicit affine centering and corrected polynomial/Fourier signs, exact original scripts rerun and 1870 independent divisor identities. Prior R241 quaternion restriction credited, not full cyclicity or SIC existence. E/87 retained; Lean pending.


## Positive-parity sublattice and order-eight exclusion at d=63 (R252–R253)

[Positive-parity obstruction](positive-sublattice-parity/paper.pdf) · [order-eight exclusion](order-eight-exclusion-d63/paper.pdf). For d=q²(q²−2), whenever q has a prime divisor ≡3 mod4, both joint CRT parity sectors are excluded. In prime-power factors all abelian 2-subgroups are cyclic. At d=63, the rank-four marginal classification in Q(zeta9) and extreme-point Parseval rigidity exclude cyclic order eight, so every projective unitary Clifford stabilizer 2-subgroup is cyclic of order dividing four. Affine centering explicit; no assertion that the cap is attained. Exact verifier replays: 1,084 (q,p) certificates, 104 abelian subgroups, 84 order-eight label elements, 1,460 sign vectors yielding two projectors. Prior aligned SIC results credited; E/87 unchanged; Lean pending. Not general SIC existence or unrestricted cyclicity.

## Coprime and noncoprime CRT kernel collapse (R266–R267)

[Square-discriminant coprime classification](coprime-kernel-collapse/r266.pdf) · [noncoprime unipotent exclusion](coprime-kernel-collapse/r267.pdf) · [R266 exact verifier](coprime-kernel-collapse/verify_round266.py) · [R267 exact verifier](coprime-kernel-collapse/verify_round267.py) · [scope and priority](coprime-kernel-collapse/PRIORITY.md). R266/R267 independently corrected and checked: for odd d=m²−1, even m≥8, coprime two-sided kernels are at most partial parity; two-prime-power Dickson alternatives are necessary only. Without coprimality, unitary prime-factor kernel p-elements excluded for d>15; prime-power local ceiling and full non-twin semiprime embedding, odd cyclic torus subgroup via R233/R234; twin kernel≤C2. Both original exact verifiers 5/5 passed; earlier R238 and aligned SIC literature credited. No unrestricted SIC/Zauner solution. Lean pending.

## Complementary-prime exclusion and automatic coprimality (R268)

[Corrected PDF](coprime-kernel-collapse/r268.pdf) · [TeX](coprime-kernel-collapse/r268.tex) · [exact verifier](coprime-kernel-collapse/verify_r268.js) · [priority](coprime-kernel-collapse/R268-PRIORITY.md). R268 independently corrected: for p≥5, if no complementary prime r≡±1 (mod p), global p exclusion for unitary factors, and for higher powers under (p−2)E≥2p^e. All twin primes pq>15 are automatically coprime, so R266 two-sided necessary Dickson branches become unconditional for p≥11; d35 stabilizer order divides 12. 2,744 unitary factor occurrences, 74 higher-power cases, 602 squarefree dimensions passed exact arithmetic replay. Credits R249/R266/R267 and does not recount non-twin cyclicity. E/88 retained, no general SIC or Lean.

## Unconditional larger-factor kernel collapse (R269)

[PDF](coprime-kernel-collapse/r269.pdf) · [TeX](coprime-kernel-collapse/r269.tex) · [exact replay](coprime-kernel-collapse/verify_r269.js) · [priority](coprime-kernel-collapse/R269-PRIORITY.md). R269 independently repaired and extended: every odd coprime d=DE>15, 3≤D<E, full projective stabilizer kernel on E is trivial except E=D+2 (at most partial parity). New coupled active-support trace bound and R239 fixed-Weyl twirl remove all remaining coprimality and three-primary size conditions; corrected nonscalar coupled-pair multiplicity ceiling q+1. 14,560 factor pairs and 4,977,718 exact convolutions pass. Prior R239/R267/R268/R234 credited; no SIC existence or general stabilizer solution. E/88 retained, Lean pending.

## Strict whole-kernel torus order bounds (R271)

[PDF](coprime-kernel-collapse/r271.pdf) · [TeX](coprime-kernel-collapse/r271.tex) · [exact replay](coprime-kernel-collapse/verify_r271.py) · [priority](coprime-kernel-collapse/R271-PRIORITY.md). R271 independently repaired: for odd coprime d=Dq>15 with q prime>D≥3 and q≠D+2, strict whole-order complementary kernel bounds m<(D+q)/(D−1) in split tori and m<(q+1)(D+q)/(Dq+1) in nonsplit tori. Both purity-saturation equalities excluded by diagonal projector and algebraic-integer constraints; both CRT projections injective for q≤2D−3. Exact replay 5,046 matrix powers, 37,926 torus-order tests and 3,808 non-twin semiprime pairs; 2,645 dimensions lose candidate orders. Reused R269 odd cyclicity; original even/displacement-mixed claims redundant or invalid and removed. E/88 retained, no SIC existence or Lean.


## Squarefree reduction and dominant prime powers (R270 synthesis)

[PDF](coprime-kernel-collapse/r270.pdf) · [TeX](coprime-kernel-collapse/r270.tex) · [exact replay](coprime-kernel-collapse/verify_r270.py) · [priority separation](coprime-kernel-collapse/R270-PRIORITY.md). R270 synthesis: simultaneous squarefree reduction of full odd-dimensional unitary stabilizers is injective, with exponent-independent order divisor; R233 fills the complementary noncoupling condition at all prime exponents, and R269/R234 imply the full odd cyclic torus classification for dominant prime powers except the parity boundary. Prior R233 already proves the top-layer and dimension-nine exclusion and three-primary window; alternate derivation and corollaries not double-counted. 9,999 radical-order checks, 6,125 dominant pairs and 362,044 affine identities passed. E/88 retained; no Lean, general SIC or new local exclusion claim.

## Coupled dominant prime powers (R272)

[PDF](coprime-kernel-collapse/r272.pdf) · [TeX](coprime-kernel-collapse/r272.tex) · [verifier](coprime-kernel-collapse/verify_r272.py) · [priority](coprime-kernel-collapse/R272-PRIORITY.md). R272 independently reconstructed and strengthened: for odd d=D·p^e>15 with p≥5,e≥2, p^e>D≥3 coprime and p^e≠D+2, the central Sylow p subgroup has rank≤min(3,k), where k counts coupled complementary primes; order divides p^(v1+v2+v3) for the three largest valuations of q²−1. Prime-to-p part is cyclic dividing p±1; if nontrivial or k≤1 the full group is cyclic. Strict entire complementary kernel bounds extend R271 to the prime-power setting for D>p+1. R233 odd abelianity and two-factor cyclicity, R239 fixed-label and R269/R270 credited; incoming even/displacement branches removed. 548,280 lifts, 3,232 centralizer tests, 1,916 dominant pairs, 204 coupled passed. E/88 retained; no general SIC/Zauner or Lean.


## Exact quadratic value sets and fixed-Weyl obstructions

R273 independently repaired and substantially strengthened: exact external binary-pencil quadratic value-set cardinality (5p²+3)/8 over F_(p²) for nonzero conjugate term; SIC fixed-Weyl constraints remove the linear perturbation on rank-one pencil members, and center every rank-three pencil. For faithful CRT projections rank three is excluded at L≥351D/980; rank two at L≥3D (improving incoming 20D), and split rank two already at L>D. Full odd cyclicity under R272 hypotheses at L≥3D; no unrestricted SIC or cyclicity claim. 2,170,713 exact finite-field evaluations and 46,228 centering checks passed. Earlier R267–R272 credited; no isolated value-set priority or Lean claim. E/88 retained without double-counting existing structural reach.

[PDF](fixed-weyl-quadratic-value-sets/paper.pdf) · [TeX](fixed-weyl-quadratic-value-sets/paper.tex) · [Verification files](fixed-weyl-quadratic-value-sets/)


## Weighted phase-space fibers and near-unity aspect ratios

R274 independent repair and strengthening: odd stabilizers embed and are odd cyclic toral at d=Aq with q largest prime occurring once, all primes in A≥5, q+2<A≤2q−3 (true non-dominance if A has ≥2 distinct primes); new equality boundary excluded algebraically. Exact SIC-compatible fiber second moments improve weighted rank-two obstruction asymptotic ratio to p²/(p²−1) as independent coupled factors grow, with explicit finite exclusions at L/D<1.007 (p=23). Correct dependent-character multiplicity bound, no all-dominant cyclicity claim. 4,344,771 field evaluations, 997 dimension census cases and eight radical tests pass. E/88 retained, no Lean; R270–R273 credited.

[PDF](weighted-fiber-variance/paper.pdf) · [TeX](weighted-fiber-variance/paper.tex) · [Verification files](weighted-fiber-variance/)


## December 26 — Factor-three non-dominant cyclicity

Independent repair of Gemini1 R282: for an odd dimension d=AQ, Q=q^e the full largest-prime power, A=3^a B, a≥1, B≥5, 3∤B and Q<A≤3Q, every odd-order projective unitary Clifford stabilizer subgroup of a WH SIC fiducial is cyclic with order dividing (q−1)/2 or (q+1)/2. Support Parseval and cosine majorant, 29,989 exact scalar comparisons. R283 rank-two claim withheld due to invalid product of tensor character multiplicities. No universal odd stabilizer or SIC existence claim, no Lean. E/88 retained.

[PDF](factor-three-nondominant-cyclicity/paper.pdf) · [TeX](factor-three-nondominant-cyclicity/paper.tex) · [Scope and priority](factor-three-nondominant-cyclicity/PRIORITY.md) · [Verification](factor-three-nondominant-cyclicity/)

## Hermite non-dominant cyclicity (R281 and extension)

[Paper](hermite-nondominant-cyclicity/paper.pdf) · [Source](hermite-nondominant-cyclicity/paper.tex) · [Exact checks](hermite-nondominant-cyclicity/verify.log). Independent reconstruction of Gemini1 R281 plus new Hermite majorants: for odd-order subgroups in d=AQ, Q the full largest-prime power, p_min(A)≥5 and Q<A<5Q/2, the explicit prime-order criterion proves cyclicity; degree-12/20 rational certificates reach asymptotic ratios 2.426260/2.450667 for p_min≥7/11, exact-node even-degree limit π²/4. 36,637 quadratic pairs, 418 twists and exact interpolation replay. No reliance on R277/R280 or R283; no universal SIC or Lean. E/88 retained.

## December 26 — Exact all-frequency cosine obstruction

[PDF](exact-divisor-cosine-obstruction/paper.pdf) · [TeX](exact-divisor-cosine-obstruction/paper.tex) · [Priority](exact-divisor-cosine-obstruction/PRIORITY.md) · [Verification](exact-divisor-cosine-obstruction/). Exact divisor-sum SIC obstruction extends R281/R285 to all Fourier frequencies, including nonunits. Uniform asymptotic sufficient ratio π²/4 with any fixed margin even for smallest prime 5; 1,171,482 direct quadratic pairs, 4,670 histogram entries and 63 additional dimensions d≤200000, exact outward rational checks. E/88 retained; no universal cyclicity or Lean.

## December 26 — Parity-enhanced exact divisor obstruction

[PDF](parity-enhanced-divisor-obstruction/paper.pdf) · [TeX](parity-enhanced-divisor-obstruction/paper.tex) · [Priority](parity-enhanced-divisor-obstruction/PRIORITY.md) · [Verification](parity-enhanced-divisor-obstruction/). Gemini1 R286 parity dual independently audited and advanced by exact all-frequency signed divisor sums and rational α=8712/60025. Odd stabilizer cyclicity for permitted non-dominant cofactors p_min(A)≥5 in Q<A<8Q/3 under exact finite criteria; uniform limiting sufficient threshold exceeds 2.6234 (any fixed A/Q margin below 2.6234), surpassing π²/4. 2,867/2,924 eligible dimensions d≤200000, 77 added to incoming degree-eight criterion within identical range. 175,164 phase completions, ten exact quadratic histograms, outward rational cosine bounds and identical full replay. E/89 (difficulty +1 for parity-coupled nonprojector obstruction beyond pure ℓ1 ceiling); general SIC/stabilizer conjecture remains open and no Lean.

## December 26 — Cayley–Weyl three-cycle duals

[PDF](cayley-weyl-three-cycle-duals/paper.pdf) · [TeX](cayley-weyl-three-cycle-duals/paper.tex) · [Priority](cayley-weyl-three-cycle-duals/PRIORITY.md) · [Verification](cayley-weyl-three-cycle-duals/). Gemini1 R287 independently repaired: signed square-completion shift corrected; universal nonunitary quadratic Weyl three-cycle duals extend the exact criterion for coprime-to-6 cofactors Q<A<4Q−5, 3A≤10Q. Uniform asymptotic sufficient A/Q≤2.83; exact finite 3,110/3,658 eligible d≤200000, 239 ratios >2.623433 (not all novel relative to old finite tests). Eight direct histograms, 168,660 exact exponent checks and outward rational interval sums; root rerun byte-identical. Conditional on SIC existence; general cyclicity remains open, no Lean. E/89 retained.

## December 26 — Corrected multi-coset Cayley–Weyl duals

[PDF](multicoset-corrected-duals/paper.pdf) · [TeX](multicoset-corrected-duals/paper.tex) · [Priority](multicoset-corrected-duals/PRIORITY.md) · [Exact verification](multicoset-corrected-duals/verify.js). Gemini1 R289 independently reconstructed: fixed prior local kernel-reduction scope and Weyl-symbol normalization; exact grid/Fourier error gives full odd cyclic toral conclusion for A≥10^8 and A/Q≤2.845, and for p_min(A)≥11, A≥10^12, A/Q≤2.950. Nonprincipal-only exclusions reach 3.024 or 3.069 at explicit lower cutoffs, not full cyclicity. Nine finite dimensions passed both local dual tests (one earlier principal test already passed); 18 exact finite tests, three grids, four strict integer threshold comparisons. No general SIC existence or cyclicity, no Lean. Corrected PDF compiled and visually checked; original flawed PDF not admitted. E/89 retained.

## December 26 — Exact trace subtraction and five-cycle duals

[PDF](exact-traceless-five-cycle-duals/paper.pdf) · [TeX](exact-traceless-five-cycle-duals/paper.tex) · [Priority](exact-traceless-five-cycle-duals/PRIORITY.md) · [Verification](exact-traceless-five-cycle-duals/). Gemini1 R290 independently repaired local kernel scope, quadratic normalization and ordered phases. For p_min(A)≥7, both nonprincipal eigenspaces excluded under prior reduction at A≥10^8 and A/Q≤3.090, A≥10^9 and A/Q≤3.110, A≥10^10 and A/Q≤3.116. Exact signed trace subtraction gives full odd toral cyclicity in five finite dimensions, including d=6721 with A/Q=143/47>3. Thirty exact finite tests, three strict thresholds, 131,072-node Fourier grid. Uniform full cyclicity thresholds unchanged, generic centralizer averaging not counted; no unrestricted SIC or Lean, E/89 retained.

## December 26 — Extended smooth orbit duals

[PDF](extended-smooth-orbit-duals/paper.pdf) · [TeX](extended-smooth-orbit-duals/paper.tex) · [Priority](extended-smooth-orbit-duals/PRIORITY.md) · [Verification](extended-smooth-orbit-duals/). Gemini1 R291 independently corrected: in the fixed local prime-order reduction, p_min(A)≥7 full odd cyclicity at A≥10^11, A/Q≤2.888 and A≥10^12, A/Q≤2.889; for p_min≥11, A≥10^13, A/Q≤2.957 (prior 2.950). Nonprincipal-only bounds 3.098/3.115 at 10^8/10^9. Six three-prime examples pass, only three strictly separate the specified older signed principal tests; other three controls. Three exact grids, five uniform thresholds and 24 finite tests. Generic L1 tensorization not counted; competing #9161 distinguished. E/89 retained, no Lean or universal cyclicity.

## Centered prime-order multiphase capacity (R297–301) — December 27, 2026

[Manuscript](prime-order-multiphase-capacity/paper.pdf) · [TeX](prime-order-multiphase-capacity/paper.tex) · [Scope and priority](prime-order-multiphase-capacity/PRIORITY.md) · [Verification](prime-order-multiphase-capacity/).

Centered prime-order kernel, exact covariance/Gauss reduction and cyclotomic torus bounds; p=3 nonprincipal and principal cases distinguished, no universal cyclicity. Five frozen verifiers, 28,680 exact coefficient checks and 7,020 independent modes. E/89 retained. No Lean verification or general-conjecture claim.


## Finite-group projection rank and even-order capacity (R303–304) — December 27, 2026

[PDF](finite-group-rank-even-order-capacity/paper.pdf) · [TeX](finite-group-rank-even-order-capacity/paper.tex) · [Scope and verification](finite-group-rank-even-order-capacity/). E/89 retained. Coprime local fixed-point-free group rank/support restrictions; centered unipotent endpoint credited. Locally primitive even C4/C6/C8, certified limiting thresholds 4.290791, 6.579237, 9.188866 and C4 exact limiting threshold 4.364545; not general odd cyclicity, no Lean. The precise local trace hypothesis and phase normalization are explicit; prior #9452 AI-checked credited. Two exact verifier replays PASS.

## Ramified Fourier and order-six capacity (R313–314) — December 27, 2026

[PDF](ramified-fourier-order-six-capacity/paper.pdf) · [TeX](ramified-fourier-order-six-capacity/paper.tex) · [Scope and verification](ramified-fourier-order-six-capacity/). Scoped even centered Fourier checkerboard and combined C6 phase estimates, 17,297 exact cyclotomic identities and independent SOS/moment checks. Even C4 limiting necessary bounds >4.571248 / >8.605583; C6 ramified strata, no improvement of prior stronger coprime C6 or 3-divisible odd cyclicity. No Lean; E/89 retained.


## diagonal clifford kernel obstruction — December 27, 2026

[PDF](diagonal-clifford-kernel-obstruction/paper.pdf) · [TeX](diagonal-clifford-kernel-obstruction/paper.tex) · [Verification and scope](diagonal-clifford-kernel-obstruction/). All non-scalar diagonal Cliffords (including affine quadratic phases, even and composite local factors) excluded on any local SIC-overlap eigenspace unless (A,Q)=(3,1), exact qutrit exception; monomial projective stabilizer injects into permutation quotient outside this exception. 282,326 nonconstant periodic phases, 7,095,290 fibres, 10,727 primitive local polynomial checks; prior order-two/unipotent and qutrit subcases credited. E/89 retained; no Lean.

## December 28 — Odd prime-order local and CRT capacity

[PDF](odd-prime-order-crt-capacity/paper.pdf) · [TeX](odd-prime-order-crt-capacity/paper.tex) · [Verification](odd-prime-order-crt-capacity/). Gemini1 G1-01 R322–R326, independently corrected identity kernel proof and unified active/identity CRT decomposition for all odd dimensions and displaced exact-covariance Cliffords. 148,392 matrices, 1,238 order-p cases, 6,160 floor checks. Canonical order-3 classification credited to prior literature; no full SIC or cyclicity proof, no even-dimensional extension. Parent E/89 unchanged; unformalized.


## Higher prime-power torus purity (R346–348)

[PDF](higher-torus-purity/paper.pdf) · [TeX](higher-torus-purity/paper.tex) · [Audit and exact replay](higher-torus-purity/). Joint Schmidt-rank and simultaneous block/cell purity obstructions; exact all-type exclusions at A=153 and A=14357, no full cyclicity claim. Unformalized.

## Split-factor valuation staircase (corrected R364)

[PDF](split-factor-valuation-staircase/paper.pdf) · [TeX](split-factor-valuation-staircase/paper.tex) · [Independent verifier and scope](split-factor-valuation-staircase/). Gemini1 R364, independently corrected and strengthened: free-factor-only denominator bound, sign-consistent normalized lift, extra Gauss factor in the Mellin error, all-mode staircase under one sufficient threshold. 853,856 exact modular checks; local E/88, parent E/89 unchanged. Conditional, not full cyclicity or SIC existence. Unformalized.

## Arbitrary prime-power pivot cyclicity windows

[PDF](arbitrary-prime-power-pivots/paper.pdf) · [TeX](arbitrary-prime-power-pivots/paper.tex) · [audit and verification](arbitrary-prime-power-pivots/). The R289 local duals extend to an arbitrary full p^e pivot, p≥5, with complementary least prime ≥5 and D≥10^8, D/L≤2.845, or least prime ≥11 and D≥10^12, D/L≤2.950. Ma's Dec29 complementary-character argument (#13390) credited; his 2.4 arbitrary-pivot window is improved only in these stricter complementary-prime/cutoff ranges. 9,514 exact rational checks, 90 concrete dimension pairs, prior Fourier certificate replay passed. Parent E/89 unchanged, no unrestricted cyclicity or Lean.

## December 30 — Complete binary column-type obstruction (R383 independently extended)

[PDF](complete-parity-column-types/paper.pdf) · [TeX](complete-parity-column-types/paper.tex) · [audit and verification](complete-parity-column-types/). Every elementary abelian rank-r two-subgroup with r≥3 in odd A=m²−1 requires all 2^r−1 nonzero CRT types. Rank-three additionally implies P²(m+3)≤A for every prime-power factor P; excludes C₂³ for k≤6, and narrows the 1,140 eligible twin dimensions with even m≤100,000 to 308 necessary arithmetic candidates. 805,646 exact independent checks; R234's nonsquare odd-order theorem not counted again. E/89 parent retained; no Lean or general cyclicity.

## December 30 — Universal twin parity and two-sided kernel collapse (R385 strengthened)

[PDF](twin-parity-and-two-sided-kernels/paper.pdf) · [TeX](twin-parity-and-two-sided-kernels/paper.tex) · [audit and scope](twin-parity-and-two-sided-kernels/). Gemini1 R385+dot: universal complementary parity exclusion, unconditional two-sided CRT kernel collapse for every odd twin d=m²−1, at least one injective projection, all binary column types at rank≥2, unique involution and strict order<m for all full-parity two-subgroups. Both R384/R385 exact source scripts and 1,530,886 supplementary integer assertions passed. Parent E/89 retained; not general SIC existence/cyclicity or Lean.

## December 31 — Prime-side cyclotomic two-subgroup rigidity (R390 corrected)

[PDF](prime-side-cyclotomic-two-rigidity/paper.pdf) · [TeX](prime-side-cyclotomic-two-rigidity/paper.tex) · [Audit](prime-side-cyclotomic-two-rigidity/). Gemini1 G1-01 R390 independently repaired: for prime-side p≡3 mod 4 twins with C₂², the full Sylow two-subgroup is C₂² in Case I and Case II with negative complementary parity. A=195 specified negative-parity branch additionally excludes Q₈ at p=13 via projective anticommutation and exact Galois rank 13/nullity 8, 132 admissible signs. Original three audits and 27,962 corrected exponent triples pass. E/89 retained, no Lean and general cyclicity remains open.

## December 31 — Cyclic diagonal Weil and Case-II axis rigidity

[Exact cyclic diagonal Weil and cyclotomic collapse (R391)](diagonal-weil-cyclotomic-collapse/paper.pdf) · [audit](diagonal-weil-cyclotomic-collapse/AUDIT.md). For the stated odd twin SIC stabilizer setup with E ≅ C₂² and prime p ≡ 1 (mod 8), exact cyclic diagonal Weil phases and cyclotomic coefficient uniformity yield sharper side/parity divisibility constraints; in the specified residue case |H[2]| ≤ 8. This does not settle all p ≡ 1 (mod 8), nor global SIC cyclicity or existence. Original deterministic verifier passed all three tests (18,940 exponent pairs). Independent exact audit checks 1,395,552 diagonal trace exponents, 1,154 axis congruences and 366 even axis-count enumerations jointly with R392.

[Positive Case-II axis-defect rigidity (R392)](case-ii-axis-defect-rigidity/paper.pdf) · [audit](case-ii-axis-defect-rigidity/AUDIT.md). Under the stated Case-II twin hypotheses and E ≅ C₂², positive complementary parity gives exact axis-defect quantization for the indicated coprime odd prime-power split. At A=195 both parity signs imply |H[2]| ≤ 8. For p=3T−2 prime, T≡3 mod 4 an odd prime power, both signs force H[2]=E, including five checked Mersenne-prime examples. No infinitude of such primes is claimed. Original deterministic verifier passed the three named stages, including 7,234 valid a values, 1,050 split cases, 132 two-sign C₂² cases and five Mersenne examples. Independent combined audit is in ../diagonal-weil-cyclotomic-collapse/. Parent E/89 retained; no Lean.

## December 31 — Composite twin stabilizer rigidity

[Composite twin quaternion injection (R393/R394)](composite-twin-quaternion-injection/paper.pdf) · [audit](composite-twin-quaternion-injection/AUDIT.md). For the stipulated odd composite twin WH-SIC stabilizer, the active-side kernel injects into each passive prime-power factor and is trivial when global parity is absent. Under the stated mixed-split restrictions, the explicit active 3q families have projective Sylow two-subgroup order dividing 64 (32 with global parity). The result does not imply SIC existence or unrestricted cyclicity. Original Gemini1 R393/R394 verifiers: 64,357 and 131,136 assertions; independent corrected integer verifier: 94,119. The corrected valuation uses v₂(p²−1) of the underlying prime, not the prime power; sign-sum bounds exclude branches, not prove realizability. CRT/Dirichlet gives infinitely many candidate dimensions only. Parent E/89 retained; no Lean.

[Passive parity traces and higher two-power roots (R397 + independent audit)](passive-parity-root-staircase/paper.pdf): exact passive support and orbit congruence for higher roots of twin parity; forced active parity and full CRT column screen exclude 9243/9999 Case I quaternion families and force cyclicity in 1710/1942 applicable prime-power active twins. Two Case-II root caps sharpened. No general SIC theorem, E/89 retained, no Lean.

## December 31 — Mixed-split kernel order-three rigidity (R398 independently strengthened)

[Paper](mixed-split-kernel-order-three/paper.pdf) · [Audit](mixed-split-kernel-order-three/AUDIT.md). Without subgroup assumptions, every full stabilizer projection kernel on the stated near-balanced mixed split injects into each active prime-power factor and is trivial, local C₂ or C₃, never order six or nine. All 4,819 eligible splits in 3,177 dimensions have size at most three; stronger trace bound excludes C₃ on 2,589 splits in 1,977 dimensions. R398 original 97,926 checks and 79,522 independent checks. E/89 retained, general cyclicity and SIC existence open; no Lean.

## December 31 — Binary icosahedral and anisotropic trace solvability (R399 independently strengthened)

[Paper](icosahedral-anisotropic-solvability/paper.pdf) · [Audit](icosahedral-anisotropic-solvability/AUDIT.md). Corrected binary-icosahedral reduction, all complementary parity congruences and new anisotropic trace congruence prove full symplectic stabilizer solvability in every twin-prime dimension, without cutoff. 9,609/9,999 odd twins m≤20,000 certified, up from R399 8,661; first unresolved m182. Original 68,831 checks replayed, independently 72,677 checks. R399 tetrahedral corollary held, not admitted. E/89 retained, unrestricted solvability/odd-order cyclicity/SIC existence open, no Lean.

## December 31 — Ramified order-three kernel exclusion (R400 independently strengthened)

[Paper](ramified-order-three-phase-sums/paper.pdf) · [Audit](ramified-order-three-phase-sums/AUDIT.md). All qualifying near-balanced ramified active factors exclude order-three kernels; exact unramified phase sum strengthens finite coverage to 3,676/4,819. No general cyclicity or Lean. 15,213 original, 13,152 signed, 2,292 interval and 6 exact rational phase comparisons. Parent E/89 retained.

## December 31 — Universal odd-twin solvability (R402 + dot)

[Paper](universal-odd-twin-solvability/paper.pdf) · [Audit](universal-odd-twin-solvability/AUDIT.md). Every faithful symplectic WH-SIC stabilizer in all odd twin dimensions d=m²−1 (even m≥4) is solvable. Stronger exclusion of locally regular coprime-to-six order-three stabilizers with real local overlaps. Original 18,723 and independent 146,201 exact checks. Parent E/89; no general cyclicity, SIC existence or Lean.

## December 31 — Cubic Weyl-phase constraints (R403 + dot)

[Paper](cubic-weyl-phase-kernels/paper.pdf) · [Audit](cubic-weyl-phase-kernels/AUDIT.md). R403 and dot: all nontrivial canonical order-three eigenphases eliminated in qualifying unramified mixed splits, signed trivial-phase asymptotic threshold 1.619291 with explicit finite correction, 3,883/4,819 cleared; 936 residual. No general cyclicity/SIC existence or Lean; E/89 retained.

## December 31 — Quintic Weyl-phase constraints (R404 + dot)

[Paper](quintic-weyl-phase-kernels/paper.pdf) · [Audit](quintic-weyl-phase-kernels/AUDIT.md). All qualifying unramified order-three kernels with X/m ≤ 5/3 excluded without dimension cutoff; signed rational majorants certify 4,667/4,819, 152 residual. Corrected signed observable; 1,329 original assertions, 448 independent exact cyclotomic checks, independent census and four exact Sturm majorants. E/89 retained, no Lean or general cyclicity.

## December 31 — Anisotropic product-torus positivity (R405 + dot)

[Paper](anisotropic-product-torus-positivity/paper.pdf) · [Audit](anisotropic-product-torus-positivity/AUDIT.md). Corrected twisted torus normalization, exact positivity duals for X=55,145,445,745,895,1537; five actual new exclusions over prior census, 4,672/4,819 (147 residual). Original 765 joint bounds and 800 assertions replayed, 1,278 independent joint bounds and exact Cayley checks. E/89 unchanged; no general odd cyclicity or Lean.

## December 31 — Split-ring isotropic lifts (R406–407 + dot)

[Paper](split-ring-isotropic-lifting/paper.pdf) · [Audit](split-ring-isotropic-lifting/AUDIT.md). Direct split character diagonalization and zero-identity-coefficient witness lift to arbitrary coprime split cofactors, including prime powers. Exact norm A(1+||W||₁)−1; 35 prime bases, four new product certificates and prior composite base 445 independently checked. 4,570 independent eigenvalue bounds and 317 exact split-ring algebra checks, 60 additional exclusions, 4,732/4,819 (87 residual). E/89 unchanged; general cyclicity and SIC existence remain unresolved; no Lean.

## December 31 — Square-factor torus lifting (R408–409 + dot)

[Paper](square-factor-torus-lifting/paper.pdf) · [Audit](square-factor-torus-lifting/AUDIT.md). R408–409 and dot: zero-loss square-factor quotient lift (including repeated primes), corrected Zak-basis prime-square torus spectrum and 44 exact base certificates. 11,428 original eigenvalue bounds plus 4,259 independent checks; 47 additional nonoverlapping qualifying canonical order-three kernel splits, 4,779/4,819 (40 residual). E/89 unchanged; no general cyclicity, SIC existence or Lean.


## December 31 — Unsymmetrized split-shell certificates (R410 + dot)

[Paper](unsymmetrized-split-shells/paper.pdf) · [Audit](unsymmetrized-split-shells/AUDIT.md). R410 and dot: exact unsymmetrized split-shell real Fourier-diagonal part and imaginary Pauli coupling; independent phase/rank correction and exact bounds for six new base moduli. 2,810 original eigenvalue bounds and 41,044 independent exact checks, 9 additional exclusions, 4,788/4,819 (31 residual, none nonsquarefree or pure-split in fixed census). E/89 unchanged, no general cyclicity/SIC existence or Lean.

## December 31 — Algebraic shell census closure (R411–413 + dot)

[Paper](algebraic-shell-census-closure/paper.pdf) · [Audit](algebraic-shell-census-closure/AUDIT.md) · [Priority](algebraic-shell-census-closure/PRIORITY.md). R411–413 and dot: exact rational-orbit and algebraic shell projection witnesses exclude all 31 residual rows of the fixed 4,819-row canonical split census (even m≤20000), plus 65 of 66 split-prime pairs ≤103 and five extra prime bases; at least 4,082/4,096 squarefree products contain a certified pair. Three verifiers replayed, 21,644 independent exact assertions; ancillary incorrect Möbius claim omitted. E/89 retained, no general cyclicity/SIC existence or Lean.


## December 31 — Mixed smooth-modulus lifts (R414)

[Paper](mixed-smooth-modulus-lifts/paper.pdf) · [Audit](mixed-smooth-modulus-lifts/AUDIT.md) · [Priority](mixed-smooth-modulus-lifts/PRIORITY.md). G1-01 Round 414 + Dot: 63 nonexceptional two-prime anisotropic bases, 36 split-times-exception bases, and 15985 strictly above sqrt(3) in the fixed canonical order-three kernel setting. Under prior lift hypotheses at least 270,333/270,336 mixed smooth squarefree bases covered for all applicable even m, no finite cutoff. 100 exact interval certificates and 271,548 independent checks, original log byte-identical. No optimality assertion for 55/85/115, no general cyclicity or SIC existence, no new Lean. Parent E/89 retained.

## January 1 — multi prime anisotropic lattice

G1-01 R415 + Dot: uniform multi-prime anisotropic shell certificates under the canonical order-three kernel and prior coprime split/square-factor lifts; 66 strict base certificates and at least 131,055/131,072 fixed Boolean labels covered for every applicable even m. 132,413 independent exact checks; 17 uncounted labels are not a complete classification. General SIC cyclicity and existence remain open; no new Lean. E/89 retained. [Paper](multi-prime-anisotropic-lattice/paper.pdf) · [Audit](multi-prime-anisotropic-lattice/AUDIT.md) · [Priority](multi-prime-anisotropic-lattice/PRIORITY.md).

## January 1 — odd-order Parseval witnesses

G1-01 R416 + Dot: uniform strict >√3 canonical fixed-space shell witnesses for every odd order ℓ≥5 and split/anisotropic prime in the stated ±1 residue classes (the single split (11,5) certified at 1.857202). Fifteen additional finite strict >√ℓ bounds. Corrected Cayley sign/factor and actual quotient fixed-space requirement; direct exact Weyl convolution independently checked 3,869,460 terms, original replay byte-identical. No general reduction from arbitrary Clifford symmetry, cyclicity or SIC existence; no new Lean. Parent E/89 retained. [Paper](odd-order-parseval-witnesses/paper.pdf) · [Audit](odd-order-parseval-witnesses/AUDIT.md) · [Priority](odd-order-parseval-witnesses/PRIORITY.md).


[mixed-order-spectral-parseval](mixed-order-spectral-parseval/paper.pdf). G1-01 R417 + Dot: exact same-order multi-mode weighted Parseval for arbitrary squarefree split/anisotropic products, generalized by spectral multiplicity convolution to arbitrary mixed local odd orders and eigenphases. Actual eigenphase-supported reduced state with any local semisimple prime action order≥5 obeys M>sqrt(24/7)*sqrt(d+1), including order-three and scalar factors, with prior p11 exception seed. Original R417 byte-identical replay; 364 local spectra, 190,097 mixed-order phase entries, eight exact composite trace identities independently checked. No inference from general global quotient restriction, general SIC cyclicity or existence; no Lean. E/89 retained.
## Global first-order dual barriers (R418)

[PDF](global-first-order-dual-barriers/paper.pdf) · [audit](global-first-order-dual-barriers/AUDIT.md). All 16 nontrivial residual labels in the fixed 17-prime Boolean lattice have strict global first-order witness upper barriers below sqrt(3), without symmetry or Hermiticity restrictions; M=1 admits no witness. Together with the prior primal census, 131,055 + 17 = 131,072 labels classified. Correct torus character twist, independent byte-identical replay and 964 numerical matrix diagnostics; no general SIC cyclicity, existence, or Lean claim. E/89 retained.

## R419 prime-power spectral caps and complementary Schmidt sectors

[PDF](prime-power-spectral-sector-caps/paper.pdf) · [audit](prime-power-spectral-sector-caps/AUDIT.md). Uniform phase-free Clifford spectral fraction ≤7/31 at all eligible prime-power exponents for p-primary orders p≥11, p≥5 k≥2, p=3 k≥3; all critical shallow cases proved via Weyl character blocks. CRT mixed modulus local support and global matched Schmidt capacity/empty-sector bounds, strict (p−1)/(p+3). 59,914 exact supporting checks; no general SIC conjecture solution, Lean or external validation. E/89 retained.

## R420–422 exact affine spectral folding and matched-sector capacities

[PDF](affine-spectral-folding-capacity/paper.pdf) · [audit](affine-spectral-folding-capacity/AUDIT.md). Exact affine folding over arbitrary odd CRT moduli: the first local fixed-point powers yield Q, and every spectral multiplicity equals 1/Q times the corresponding multiplicity of the linear power. Non-linearizable prime-power lifts have tmax≤2/9 (except p=3, order 3), and strict affine-order lifts are uniform. Exact all-phase matched-sector cap for shear and balanced full-order semisimple composite complement plus Schmidt purity pinning. Original R420–422 replays passed; independently verified 72,168 affine elements, 654,170 power-support checks and 635,028 phase capacities (2,148 parameter cases). No additional excluded dimensions in this finite capacity census; general SIC cyclicity open, no Lean. E/89 retained.

## R425 canonical coherence dichotomy (audited revision 2)

[PDF](canonical-coherence-dichotomy/paper.pdf) · [audit](canonical-coherence-dichotomy/AUDIT.md). Seven canonical fixed spaces have strict all-Hermitian normalized coherence lower bounds above sqrt(3); nine full-rank density certificates have strict upper bounds below sqrt(3), obstructing tensor-power relaxations with the stated product objective. Exact interval verifier 16/16, independent byte-identical replay, algebraic twirl and Fourier–chirp audit. No signed-weight/private R423–424 dependency, no bosonic or SIC conjecture claim, no Lean. E/89 retained.

## R430 Rev. 2 and R431–433: canonical equiangular SOS gaps

[Dimension 7 and dimension 13 supplements](canonical-equangular-sos-gap/): all trace-one Hermitian operators supported on the specified canonical Zauner spaces; no extra symmetry or positivity assumption in the lower bounds. For dimension 7 the second-order SDP optimum lies in [1.347560, 1.347570], every exact equiangular operator has L > 1.347700, and a strictly positive density attains 1.349200. In dimension 13 a D4-averaged degree-four zero-residual certificate proves L > 1.732100 > sqrt(3) for every exact equiangular operator. Independent exact covariance audit (88,084 entrywise identities), original integer interval replay and rigorous residual-absorption checks. R432 sharpens the full dimension-13 bracket to [1.582800, 1.582900] and exact Hermitian infimum >1.790000. R433 certifies an empty order-6 sector (8 dimensions) and a dimension-16 order-3 bracket [1.669200, 1.669300] with exact infimum >1.900000 in dimension 19; no full 48-dimensional bound. Two independent replays and 476,646 exact covariance identities. No new claim from the private R428 upper bound; no general WH-SIC/Zauner/cyclicity solution, no Lean. E/89 retained.

## R434: dimension-31 restricted sectors

[Paper](canonical-equangular-sos-gap/dimension-31-r434/paper.pdf) · [Audit](canonical-equangular-sos-gap/dimension-31-r434/AUDIT.md). January 2, 2027: R434 extends the canonical equiangular SOS certificates to p=31. The 12-dimensional order-10 parity-conjugation-invariant sector has empty real equiangular variety and a degree-2 SDP lower bound 1.701300; the 24-dimensional order-5 sector has a certified SDP bracket [1.689250,1.689350] below sqrt(3). 1,444 exact Gram residual coefficients, 2,770,563 independent exact covariance identities and exact four-sector projector rank guards. No full 120-dimensional Hermitian-space result, order-5 exact nonrelaxed optimum, general SIC/cyclicity, Lean or external peer review. Parent E/89 unchanged.


## R435: dimension-19 full Hermitian moment bracket

[Paper](canonical-equangular-sos-gap/dimension-19-r435/paper.pdf) · [Audit](canonical-equangular-sos-gap/dimension-19-r435/AUDIT.md). Full 48-dimensional trace-one Hermitian space on V0(19): both the degree-2 SDP and the version with four specified quantum-state positivity constraints lie in [1.627100,1.627200] below sqrt(3), not necessarily equal. Strict symmetry-drop gaps at least 0.0420 and 0.0458. Original replay byte-identical, 130,321 independent covariance identities; signed dual, exact Neumann correction and all four strict PSD certificates validated. No actual equiangular operator, general SIC/cyclicity, Lean or external peer review claimed. Parent E/89 retained.


### [Round 436](canonical-equangular-sos-gap/dimension-31-r436/README.md)
R436: full p=31, 120 real affine dimensions, both specified moment infima in [1.676450,1.676550], four-cone certificate with strict PSD; no equality of infima or general pure SIC result. E/89 parent unchanged; unformalized.


### [Round 437](canonical-equangular-sos-gap/mixed-p7-four-cone-r437/README.md)
R437: sharper genuine p=7 full-rank mixed witness, L in (1.347793,1.347795), lambda_min > .1462; earlier R430 existence credited. Four specified cones certified for p=7,13. E/89 parent unchanged; unformalized.


### [Round 438](canonical-equangular-sos-gap/dimension-19-parity-r438/README.md)
R438: full parity-commuting p=19 (24-dimensional) trace-one sector, common relaxed interval [1.637700,1.637800] and degree-four SOS refutation of equiangularity at every L; exact parity syzygy repaired by 325 cyclotomic equalities. Full unsymmetrized problem open. E/89 parent unchanged; unformalized.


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
