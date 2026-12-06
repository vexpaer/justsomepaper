# Walk Parities on Polyomino-Tiled Boards and Discriminant-Scaled Self-Convolutions of Higher-Order Fibonacci Numbers

**Author:** Ximing Wang.

**Author:** Ximing Wang  
**Date:** November 28, 2026

## Main results

This work addresses the third and fourth open problems in Section 7 of Antonín Slavík, *Walks in Tiled Rectangles and Self-Convolutions of Higher-Order Fibonacci Numbers*, *Journal of Integer Sequences* 29 (2026).

1. **Walk parity:** an explicit parity-reversing bijection and the all-order formula
   \[
   e_{2k}^{(m)}-o_{2k}^{(m)}
   =\sum_{j=0}^{k}t_{k-j}^{(\lfloor m/2\rfloor)}t_{2j}^{(m)}.
   \]
   The case \(m=3\) resolves Slavík's Tribonacci walk-parity conjecture. For every odd length, \(e_{2k+1}^{(m)}=o_{2k+1}^{(m)}\).
2. **Discriminant-scaled self-convolution:** explicit integer Bézout polynomials \(U_m,V_m\) satisfying
   \[
   U_mQ_m+V_mQ_m'=-|\Delta_m|,
   \]
   yielding an integer-coefficient self-convolution identity for every \(m\ge 2\). Here \(|\Delta_m|\) is the discriminant magnitude recorded as OEIS A106273.
3. **Odd-order reduction and denominator:** divisibility by \(2^{m-2}\) for odd orders, and a reduced coefficient coprimality result, with the proposed exact denominator values including \(D_{\min}(6)=205937\) and \(D_{\min}(7)=168446\). The values \(5,22,563,1198\) for \(m=2,3,4,5\) recover denominators already given by Slavík.

## Files

- `higher_order_fib_convolutions.pdf` — original 9-page manuscript PDF.
- `higher_order_fib_convolutions.tex` — original LaTeX source.
- `HigherOrderFibConvolutions.lean` — original Lean 4 formalization.
- `source/README.md` — README included in the original source archive.
- `original/higher-order-fib-convolutions-lean.zip` — byte-for-byte original uploaded ZIP.

## Verification

The Lean CI uses the repository's shared `.github/scripts/verify-fc-module.sh` script and the pinned Lean 4.33.1 / Mathlib environment from the Formal Conjectures project. It builds the module and audits the named main theorems for unexpected axioms.

The workflow is `.github/workflows/higher-order-fib-convolutions-lean.yml`. Its build and axiom-audit artifact is available from the corresponding GitHub Actions run.

## Prior work and priority

The paper credits Slavík's \(m=2\) walk-parity result and the explicit low-order self-convolution formulas and denominators for \(m=2,3,4,5\). Those cases are not claimed as new. The paper's priority claim concerns the general-order walk-parity formula and bijection, the Tribonacci walk-parity conjecture, and the general discriminant Bézout and denominator results.

See the manuscript and its bibliography for the precise statements, proofs, and attribution. Priority claims remain provisional and subject to the scope of the cited literature and subsequent independent verification.

- Antonín Slavík, *Walks in Tiled Rectangles and Self-Convolutions of Higher-Order Fibonacci Numbers*, Journal of Integer Sequences 29 (2026). [PDF](https://cs.uwaterloo.ca/journals/JIS/VOL29/Slavik/slavik4.pdf)
- OEIS [A106273](https://oeis.org/A106273), [A001629](https://oeis.org/A001629), [A073778](https://oeis.org/A073778), [A118898](https://oeis.org/A118898)
