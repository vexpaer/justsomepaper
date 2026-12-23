# Packing Common Bases of Two 2-Paving Matroids with a Bounded Loss

**Ximing Wang** · O.W.L. [provisional A / 65](RATING.md)

The initial manuscript proves that for two separately τ-packable rank-ρ 2-paving matroids on the same τρ-element ground set, ρ≥7 and τ≥5, there is a common basis whose deletion leaves both restrictions (τ−1)-packable, giving at least τ−3 disjoint common bases. The new supplement below strengthens both the rank and packing thresholds. The proof combines a common-axis argument, exclusion of an external bad corank-two flat and a coupled Markov bound of 2/τ for a uniform-marginal random basis.

- [Paper PDF](paper.pdf) · [TeX](paper.tex) · [Priority review](PRIORITY.md)
- [Exact arithmetic verifier](verify.py): 240,176 parameter instances tested. The general theorem follows from the analytic proof, not finite enumeration.
- Lean: **not formalized / pending**. Initial theorem: rank≥7, τ≥5, two 2-paving matroids each admitting a τ-base partition, common basis Q with both remaining restrictions admitting a (τ−1)-base partition.

This is a scoped matroid packing theorem, not full Woodall or a general digraph packing result. Based on Gemini1 R346, independently checked and narrowed by Dot. No publication or external submission claimed.

## Strengthened four-base threshold (December 24)

[Supplement PDF](tau-four-rank-five.pdf) · [TeX](tau-four-rank-five.tex) · [Exact verification](verify_tau_four_rank_five.py).

For **every ρ≥5 and τ≥4**, two separately τ-packable 2-paving matroids admit a clean common-base peel and at least **τ−2** disjoint common bases. Gemini1 R347 established strict pencil failure and the four-base triangle for rank ≥8; Dot independently reviewed that proof and strengthened the structural counting to rank ≥5, including the non-pencil τ=5 residual cases. Exact replay: 9,312 structural parameter pairs, 189 feasible normalized triangle tuples across the tested configurations, and 9,700 strict-pencil boundary pairs. The analytic proof, not these finite checks, establishes the full quantifiers. Lean remains pending; formalization target is now Theorem 4 of the supplement. Original manuscript and verifier are preserved. No general Woodall or τ=3 clean-peeling claim; rank four is now covered by the following supplement.

## Rank-four completion (R348)

[PDF](rank-four/rank-four.pdf) · [TeX](rank-four/rank-four.tex) · [original replay](rank-four/verify_round348.py) · [independent region-count audit](rank-four/verify_independent.py).

For all rank ρ≥4 and τ≥4, two separately τ-packable 2-paving matroids admit a clean common-base peel and at least τ−2 disjoint common bases. The rank-four proof treats tight pencils and non-pencil triples; the independent audit checks actual region sizes and feasible basis types (81, 28, 7, 1 triangle configurations at τ=4,5,6,7). An explicit valid matroid and uniform-marginal distribution attains failure probability (2−1/(ρ−1)−1/(ρ−2))/τ; at τ=3,ρ=6 it is 31/60. This is an obstruction to the universal probabilistic ceiling, **not** a counterexample to clean peeling or Woodall. 1,617 independent sharpness checks. Lean pending.
