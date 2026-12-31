# Exact multichannel real-cross Gram rank via Gaussian marginal deficits

[Manuscript (PDF)](paper.pdf) · [TeX](paper.tex) · [exact checks](verify.py) · [log](verify.log) · [audit](AUDIT.md)

**Theorem.** For arbitrary fixed Hermitian PSD diagonal blocks with at most one nonzero normalized skew pair each, all off-diagonal blocks real and otherwise unrestricted, let M be the number of nonzero pairs, L the maximum real radical dimension, and b_i=1/κ_i−1 the deficit of each nonzero mode. The least rank is M+L except when the unique strict polygon offender j has radical dimension L, in which case it is M+L+1. A smaller-radical offender can absorb its deficit along a spare shared radical axis.

The result uses the established pure Gaussian marginal theorem, not a new proof of that theorem. The radical obstruction and absorption construction give the exact completion formula. This does not establish unrestricted fixed-angle realizability or an integer extremal value. No Lean or release. 3,025 exact supporting assertions.
