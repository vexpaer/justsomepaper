# Exact Off-Mid-Rank Grassmannian Deficit Scaling and a Certified Order-15 WH(29) 14-SIC Family

**Ximing Wang** · O.W.L. [provisional P / 64](RATING.md)

The [parity/affine and split WH(31) supplement](parity-affine/) extends the nominal deficit bound to all odd-dimensional pure symplectic subgroups, classifies equality and gives an explicit affine obstruction in dimension nine. It also certifies a split order-15 rank-15/16 local branch in dimension 31. Neither new result is Lean formalized.

An interval-certified locally smooth one-parameter family of rank-14 WH-covariant equichordal tight fusion frames in dimension 29 (and complementary rank-15 family), with exact order-15 projective Clifford stabilizer at the certified point and on a sufficiently small neighborhood. The certified branch has nonconstant projective extended-Clifford invariant. Separately, an exact all-dimension/all-rank formula computes the nominal Zauner orbit-equation minus Grassmannian-dimension count; this is not an independence or nonexistence claim.

- [PDF](paper.pdf) · [TeX](paper.tex) · [Priority review](PRIORITY.md)
- [Outward interval verification](verify_round220.py): exact nominal count for 434 (d,r) pairs, Krawczyk and tangent bounds, 840 nonzero WH overlaps, full projective group filter and three sets of 841 displacement exclusions. Requires Python 3 and mpmath. No native float conversion; verified interval arithmetic.
- [Independent exact cyclotomic verification](verify_exact_algebra.py): all 15 powers, trace identities, group-candidate count and orbit arithmetic.
- Lean: **not formalized / pending**. Suggested initial Lean target: Zauner minimum deficit law from multiplicities and orbit count; separate finite cyclotomic matrix power certificate. Full interval construction is a separate formalization target.

Novelty is limited to the certified order-15 branch and exact stabilizer plus the symmetry-reduced count, not prior central-rank existence, general unitary inequivalence, rank-one SIC or Zauner conjecture. Based on Gemini1 R220, independently checked and corrected by Dot. No external submission claimed.
