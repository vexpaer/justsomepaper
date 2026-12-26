# Mixed-scalar sliding-window Smith forms

**Status:** proved finite matrix result, independent exact replay; no Lean. [PDF](paper.pdf) · [TeX](paper.tex) · [Priority](PRIORITY.md) · [Replay](verify.py) · [Log](verify.log).

General triangular inverse-power theorem: commuting integral matrices with arbitrary nonzero scalar squares, and arbitrary strictly lower blocks in their centralizer, have inverse powers integrally Smith-equivalent to the diagonal powers, even after a common commuting singular multiplier. The prime-local proof splits different scalar valuations by explicit integral gap inverses and applies the equal-valuation parity argument to each block. For sliding windows the Schur residual is exactly (L A^{-r}), where (A) is a lower bidiagonal inverse operator, so no common scalar or axis order restriction remains.

The exact primary convolution works with distinct primes, signs and heterogeneous dimensions. Example: signed 64-by-64 product with scalar squares 2 and -3 has 40 units, 16 factors 6, and 8 factors 36 (full ordinary integer Smith form independently checked).

Checks: 116 operator cases, 613 local gap eliminations, 216 local equivalences and spectra, 68 original window corners, 108 full integer Smith forms plus 40 arbitrary multiplier tests and the explicit 64-by-64 case, 8,946 local pivots and 18 signed-window modular spectra and convolutions. Run `python verify.py` with SymPy.

**Scoped O.W.L.: A/65** (difficulty 16, originality 17, importance 9, reach 14, history 4, innovation 5). The prior local A/74 remains; the parent numerical Schanuel draft is Pending, not repaired by this result. No new release or formal verification claim.
