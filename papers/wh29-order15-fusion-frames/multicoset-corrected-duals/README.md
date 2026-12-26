# Multi-coset quadratic Weyl duals (R289, corrected)

Ximing Wang, South China University of Technology. December 26, 2026. Gemini1 R289 and independent Dot proof correction and verification.

[Corrected mathematical source](paper.tex) · [Exact verifier](verify.js) · [Certificate](certificate.json) · [Priority and caveats](PRIORITY.md)

In the pinned prior prime-order reduction range, the principal/nonprincipal duals prove odd toral cyclicity for $A/Q\le2.845$ at $A\ge10^8$ with least cofactor prime 5 or larger, and $A/Q\le2.950$ at $A\ge10^{12}$ with least cofactor prime 11 or larger. Nonprincipal-only exclusion reaches 3.024 and 3.069 at the respective stated cutoffs; these are not full cyclicity bounds. All 18 finite eigenspace tests (nine dimensions, two conjugate types), three exact Fourier grid bounds, four rational uniform cutoffs and 13 smooth cycles passed. The stronger source repairs the incoming normalization and local-reduced-state scope; the incoming PDF is intentionally not published. Corrected PDF compilation is pending cloud executor availability. No Lean, general SIC existence or unrestricted cyclicity claim. E/89 retained.

Run `node verify.js` (standard BigInt, no dependencies).
