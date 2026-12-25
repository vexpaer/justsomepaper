# Unweighted Joint Surjectivity of the Triangle and Quadrilateral Orbit Averages on Near-Circular Ellipses

For an ellipse with squared semiaxes 1+κ and 1−κ, 0<κ≤0.001, the simultaneous unweighted L² orbit-average projections onto the triangle and quadrilateral function-invariant ranges are onto their product. A bounded linear right inverse has norm ≤12/κ, while every bounded right inverse has norm ≥1/(2κ); this is the sharp order as κ→0. The key upgrade is an exact average of the degenerate weight over the order-three invariant dual subspace.

- [Paper (PDF)](paper.pdf) · [LaTeX](paper.tex)
- [Exact bounds verifier](verify_bounds.py) · [Output](VERIFY.txt)
- [Priority and scope audit](PRIORITY.md)

This is a scoped complete operator theorem on already-known ellipses, not a proof of nonlinear Birkhoff–Poritsky rigidity or persistence of rational caustics. It does not identify function-invariant and density-invariant subspaces or assert an inverse on unweighted commutator space. No Lean formalization has been performed.


## Weighted Sobolev and distributional joint surjectivity

[PDF](sobolev-weighted-resolvent/paper.pdf) · [TeX](sobolev-weighted-resolvent/paper.tex) · [exact verifier](sobolev-weighted-resolvent/verify_weighted.py). Gemini2 G2-04 follow-up independently corrected: for fixed finite integer s, degenerate weighted derivative norm admits zero-loss resolvent at 0<κ≤1/[2000(s+1)]; rotation-averaged weights give ordinary H^s adjoint coercivity and joint right inverse in H^{-s}. Explicit H^{-1} right inverse norm≤600/κ for κ≤1/2000. 22 rational inequalities and 101 exact integer-order coefficient checks pass. Prior L² identity and classical ellipse coordinates credited. No positive-regularity right inverse, nonlinear persistence, or full Birkhoff claim; weighted completion can contain poles. No Lean. Provisional A/68.
