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
