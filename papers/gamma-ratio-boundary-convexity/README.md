# Boundary convexity of scaled gamma ratios

**Author:** Ximing Wang.

The original Burić–Elezović conjecture ([2011](https://doi.org/10.7153/mia-14-57)) is already refuted by [Qi–Luo (2013), Remark 18](https://doi.org/10.1186/1029-242X-2013-542). Provisional priority is limited to this distinct-parameter boundary obstruction.

## Theorem
Fix 0<a<=c<1 and alpha in [0,1], excluding alpha=0 when a=c. Put b(d)=(1-a/c)/2+a alpha+(a/c)d, d>0. Then b(d)>0 and (b(d)-1/2)/a-(d-1/2)/c=alpha. Nonetheless g(x)=Gamma(ax+b(d))^(1/a)/Gamma(cx+d)^(1/c)*(c/a)^x is strictly convex on an interval immediately right of zero for sufficiently small d>0.

Proof: b(d) tends to b0=(1-a/c)/2+a alpha>0. For h=log g, h'(0)=psi(b(d))-psi(d)+log(c/a), h''(0)=a psi'(b(d))-c psi'(d). The gamma recurrence gives psi(d)=psi(d+1)-1/d, psi'(d)=psi'(d+1)+1/d^2. Smoothness at b0 and 1 implies h'(0)=1/d+O(1), h''(0)=-c/d^2+O(1). Therefore g''(0)/g(0)=(1-c)/d^2+O(1/d)>0 for sufficiently small d. Continuity proves the theorem, which defeats the added growth restriction alpha<=1.

AI-assisted research (Gemini) and scoped review (ChatGPT).

[Original Drive archive](https://drive.google.com/drive/folders/1gqHsOe6ARtU8FbB7ITwF6jTFjU4KFsRu).

## Lean 4 verification

`BuricElezovic2011.boundary_strictConvex` proves strict convexity on a positive interval adjacent to zero for all sufficiently small positive d. It also proves positivity of b(d) and the exact growth-parameter identity. The proof uses the Gamma recurrence to write the ratio as a positive smooth factor times a power of exponent greater than one. Lean 4.33.1 and Mathlib v4.33.1 check the full statement with only `propext`, `Classical.choice`, and `Quot.sound`. [CI replay](https://github.com/vexpaer/justsomepaper/actions/workflows/scoped-extensions-lean-release.yml).
