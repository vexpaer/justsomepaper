# Walk Parities on Polyomino-Tiled Boards and Discriminant-Scaled Self-Convolutions of Higher-Order Fibonacci Numbers

**Author:** Ximing Wang  
**Date:** November 28, 2026

## Main results

This work addresses the third and fourth open problems in Section 7 of Antonín Slavík, *Walks in Tiled Rectangles and Self-Convolutions of Higher-Order Fibonacci Numbers*, *Journal of Integer Sequences* 29 (2026).

1. **Walk parity:** an explicit parity-reversing bijection and the all-order formula
   \[
   e_{2k}^{(m)}-o_{2k}^{(m)}
   =\sum_{j=0}^{k}t_{k-j}^{(\lfloor m/2\rfloor)}t_{2j}^{(m)}.
   \]
   The case \(m=3\) resolves Slavík's Tribonacci walk-parity conjecture.
2. **Discriminant-scaled self-convolution:** explicit integer Bézout polynomials \(U_m,V_m\) satisfying
   \[
   U_mQ_m+V_mQ_m'=-|\Delta_m|,
   \]
   yielding an integer-coefficient self-convolution identity for every \(m\ge2\).
3. **Odd-order reduction and denominator:** divisibility by \(2^{m-2}\) for odd orders and a reduced coefficient coprimality result, with the proposed exact denominator values including \(D_{\min}(6)=205937\) and \(D_{\min}(7)=168446\).

## Source artifacts

The original source archive contains the PDF, LaTeX source, Lean 4 source (HigherOrderFibConvolutions.lean), and the author's README:

- [Original ZIP archive on Google Drive](https://drive.google.com/file/d/1qPDecvXT3luWduy5Z7llvHOZHZHKz2TW/view?usp=drivesdk)

The ZIP was supplied directly in the originating conversation. The repository entry currently records the source location; the binary PDF and the .tex / .lean source files have not yet been copied into this Git repository.

## Formalization scope

The supplied Lean module reports Lean 4.33.1 with Mathlib, 1,852 lines, and thirteen main declarations. Its stated scope includes the parity identities and bijection, the discriminant-scaled convolution identity, odd-order divisibility, the reduced identity, and coefficient coprimality.

The current archive does not include a standalone lakefile.lean or lean-toolchain. A repository CI build and an independent axiom audit have not yet been run for this entry.

## Prior work and priority

The paper credits Slavík's \(m=2\) walk-parity result and the explicit low-order self-convolution formulas and denominators for \(m=2,3,4,5\). Those cases are not claimed as new. The paper's priority claim concerns the general-order walk-parity formula and bijection, the Tribonacci walk-parity conjecture, and the general discriminant Bézout and denominator results.

See the manuscript and its bibliography for the precise statements, proofs, and attribution.
