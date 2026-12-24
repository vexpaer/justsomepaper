# O.W.L. assessment · 2026-12-20

**Provisional A / 68**, under [policy v1.3](../../RATING_POLICY.md).

| Dimension | Points | Evidence |
| --- | ---: | --- |
| Difficulty | 18 | Combines a rank-four matroid classification, a disconnected affine-hull argument, and exact routed dual certificates. |
| Originality | 17 | Completes the stated binary sector and the separate Fano-contraction exclusion, subject to provisional priority. |
| Importance | 12 | Advances the first discrepancy frontier beyond the earlier small-discrepancy results in a restricted but precise setting. |
| Reach | 11 | The Fano exclusion is field-independent in the stated size; the verification framework handles connected and disconnected cases. |
| History and attention | 6 | Woodall is longstanding; the cited modern reduction and independent boundary work are the closest context. |
| Method innovation | 4 | Vertex-cell Hasse routing with exact dual support transports is reusable, while matroid classification and Farkas duality are standard. |

A gates pass. E's 75-point threshold and the O gate do not pass. The unrestricted conjecture and the general nonbinary discrepancy-four case remain open. See [prior work](PRIORITY.md), the [frozen proof](woodall_tau3_rho4_binary_consolidated_rev3.tex), and the [replay](verify.py). No Lean or external acceptance claim.

December 24 reassessment after R349: **provisional A / 70** (18 difficulty, 18 originality, 12 importance, 12 reach, 6 history, 4 methodology). General minor/dual-closed class plus explicit all-discrepancy forbidden-minor certificates and regularity of binary 1-base matroids extend the prior restricted Fano exclusion. [Supplement](forbidden-minors/forbidden-minors.tex), [independent verification](forbidden-minors/verify_independent.py). General Woodall remains open, no Lean; no claim that the listed obstructions are minimal or classify the class. Prior assessment preserved.

December 24 reassessment after R350: **provisional A / 72** (18 difficulty, 19 originality, 12 importance, 13 reach, 6 history, 4 methodology). Extends the independently reviewed R349 obstruction to two exact representability characterizations within the lattice-modular class, with true membership witnesses rather than only relaxed feasibility. These are structural results applicable to ACZ 1-base matroids, not a solution of Woodall, not a complete characterization of realizable 1-base matroids, and not Lean-formalized. [New proof](near-regularity/near-regularity.tex) · [independent replay](near-regularity/independent.py).

December 24 R351 audit: **provisional A / 72 unchanged**. The [regular decomposition alternative](regular-threshold/paper.tex) verifies the required actual base partition and general regular-matroid sharpness beyond rank four. Overlap with the earlier binary rank-four result and known ACZ rank ≤3 is explicitly credited; the negative examples are not Woodall matroids. [Independent check](regular-threshold/independent351.py). No Lean.

December 24 R353 reassessment: **provisional A / 74** (18 difficulty, 20 originality, 13 importance, 13 reach, 6 history, 4 methodology). The [new theorem](dicut-flow-no-go/paper.tex) uses actual positive arc weights, star-complement facets and flow balance rather than a relaxation to exclude every simple 3-connected graphic candidate in the ACZ domain, all τ≥3. This directly excludes K6 but does not establish the general rank-five packing property; earlier manuscript's classification-dependent corollary was removed. [Independent audit](dicut-flow-no-go/independent.py), [primary ACZ paper](https://arxiv.org/abs/2202.00392), [flacet criterion](https://arxiv.org/abs/math/0411260). A gates pass; E's numerical threshold does not. Priority remains provisional; no exact equivalent found in the sources examined. Lean pending.

December 24 R354 reassessment: **provisional E / 77** (20 difficulty, 20 originality, 14 importance, 13 reach, 6 history and attention, 4 methodology). Explicit simple unweighted constructions resolve [ACZ Question 8.1](https://www.andrew.cmu.edu/user/gc0v/webpub/dijoins-SIDMA.pdf) for every τ≥3, not just a fixed partition or abstract matroid. Independent proof review verifies the multiset discrepancy bound and exchange obstruction, extending packability to all τ by a designated-edge proper coloring. [Proof](acz-q81-counterexample/paper.tex) · [replay](acz-q81-counterexample/verify_all_tau_packings.py). E gates pass. O gate does not: Woodall itself is not resolved, and the sufficient-condition question is not a landmark result of comparable scope. Prior supplements not double-counted. Priority provisional; no Lean/external acceptance.
