# The Asymptotic Number of Complex Equiangular Lines at Every Fixed Hermitian Angle

**Ximing Wang · South China University of Technology · v1.0.0 · 2026-12-29**

For every fixed 0<α<1, let Nα^C(r) denote the largest set of complex lines with common Hermitian angle arccos(α). Put t=1/α−1. The manuscript proves
```
lim N_alpha^C(r)/r = 2                     (0<t<1)
                  = 3                     (1<=t<2)
                  = 2+2/ceil(t/2)         (t>=2).
```
The universal sharp maximum leading coefficient is four, attained only at α=1/3.

- Exact leading coefficient for **every** fixed angle, including all composite cluster orders. Sharp large-cosine power-saving upper error and asymptotic extremizer cluster theorem.
- Sharp bounded-length equioverlapping vector coefficients over real and complex fields: for squared norm bound K>1, real 1 or 2 (transition at K=3), complex 2, 3 or 4 (transitions at K=2 and K=3). No lower norm gap is required, and vectors of unit norm are excluded.
- This resolves the leading asymptotic part of Balla's [2025 fixed-angle question](https://arxiv.org/abs/2110.15842) and sharpens the bounded-length question in [Balla–Kučerák–Shu](https://igorballa.com/Talks/laplacians_equioverlapping.pdf). It does **not** determine the exact eventual finite-r cardinality or solve Zauner's SIC conjecture.

[Paper PDF](paper.pdf) · [TeX source](paper.tex) · [Priority and scope](PRIORITY.md) · [Proof audit](AUDIT.md) · [O.W.L. assessment](RATING.md)

Run `python3 verify.py` for exact rational/integer supporting checks (143,863 in the recorded run). The proof is analytic, not a finite enumeration. **Lean: not formalized.** Mathematical priority is provisional; no external acceptance or peer review is claimed. AI-assisted research and drafting are disclosed in the manuscript. No additional license grant is asserted for the manuscript or Python artifact.
