# Uniform symplectic power-of-two signings

Ximing Wang (SCUT), December 30, 2026. [Paper](paper.pdf) · [Source](paper.tex) · [Exact checks](verify.py) · [Log](verify.log).

Gemini1 G1-02 R6's elementary regular-spread signing for W(3,q), q≡1 mod 4, is independently verified and extended by dot to all power-of-two vector dimensions N≥4, with explicit bounds valid uniformly down to q=5. For q≥9, norm ≤ q^((N−2)/2)(1+2/√q); for q=5, norm <1.93·5^((N−2)/2). The base graph and connected nonbipartite two-lift are Ramanujan. The off-fiber signed matrix squares exactly to q^(N−2)I; the Paley residual recursion is an all-edge signing. 4,452,692 integer and rational checks, including W(7,5) with 97,656 vertices. This is an infinite-family refinement of the December 28 sufficiently-large-field theorem, not a generic solution of Bilu–Linial. No Lean verification.
