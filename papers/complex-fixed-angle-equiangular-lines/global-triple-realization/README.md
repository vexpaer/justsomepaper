# Global realization of every three-point limiting cluster

**Ximing Wang** · South China University of Technology · v1.12.0 · December 30, 2026.

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact verifier](verify.py) · [verification output](verification.log) · [numerical supplements](numerical.py) · [audit](AUDIT.md) · [priority](PRIORITY.md)

The earlier complete three-point classification is now global **for each individual type**: a single real Hadamard core and a 45° real cross rotation give exact fixed-angle families of 6q vectors in rank at most 2q+4, converging to the prescribed triple shape. This realizes the nonuniform-kernel isosceles type over its entire range 2<t≤2√2, including its real local endpoint; all ordinary equilateral types in their three-point ranges are covered, with the degenerate t=1 and 4 endpoints from the earlier parent. The global coefficient is three exactly in the stated ranges by the parent upper theorem.

95,689 exact rational/symbolic verifications; 191 finite constant-core Schur reconstructions and four full finite Gram rank/modulus replays are supplemental. No claim about arbitrary mixed-type families, general k local realization, or exact unrestricted cardinalities. Parent O/90 provisional unchanged; no new Lean or external peer review.

Reproduce: python3 verify.py (SymPy), python3 numerical.py (NumPy).
