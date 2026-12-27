# Rank and Subrank of Excitation-Capped W Tensors

**Author:** Ximing Wang. **O.W.L.:** provisional **A / 70** ([assessment](RATING.md)). Not Lean-formalized.

For an ordered partition of $k$ sites, $Q_{k,t}$ retains only terms whose three parts have size at most $t$.

| Tensor | Local dimension | Exact asymptotic subrank | Asymptotic rank lower bound |
| --- | ---: | ---: | ---: |
| Björklund–Kaski $Q_{3,2}$ | 7 | $3+2\sqrt3$ | $3\cdot2^{1/12}+2^{23/24}3^{5/8}>7.039$ |
| $Q_{4,2}$ | 11 | ≈10.821568 | $>12.15$ |
| $Q_{5,2}$ | 15 | 15 | $>16.48$ |

The all-field rank proof uses the equilateral Euclidean spectral point and a lift of the tight monomial subrank theorem to blocks. The revised proof takes the **minimum** of the three marginal entropies, rather than their average, when they differ. This preserves the exact $Q_{3,2}$ bound and replaces the older, unsupported $Q_{4,2}$, $Q_{5,2}$, and cap-range estimates. It proves rank–dimension separation through cap ratio $19/50$. The intermediate transition and the exact ranks are open here. These are statements about tensors, not a Set Cover runtime lower bound.

The existing probability sandwich for finite caps remains valid. The one-variable algebraic subrank formula is now proved through deficit $3t-k=7$, when $3t-k\le t$, instead of through deficit four.

- [Manuscript source](paper.tex)
- [Exact rational rank and deficit certificates](verify_certificates.py): five rank checks, 128 positive tail coefficients, 212 finite deficit cases, and all mixture identities.
- [Independent tests for the earlier subrank formulas](verify_subrank.py).
- [Priority and scope](PRIORITY.md). The old `verify_round15.py` is retained for provenance only; its uneven-marginal results are superseded.
