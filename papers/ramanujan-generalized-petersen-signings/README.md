# Strict Ramanujan signings for generalized Petersen graphs

**Author:** Ximing Wang. Mathematics with AI assistance (Gemini2 seat G2-05 Round 2; Dot independent review and extension). December 24, 2026.

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Exact verifier](verify.py) · [Certificates](cert.json)

Every connected simple cubic generalized Petersen graph GP(n,k) that is Ramanujan admits an explicit signing of strictly sub-Ramanujan norm. A pigeonhole argument excludes n ≥ 256; whole-parameter exact Fourier classification gives 460 accepted pairs (not necessarily distinct isomorphism classes), 198 nonbipartite, largest n = 112. All 460 strict signed certificates pass 41,352 integer Bareiss pivots. In the infinite family even n and k, a deterministic signing has exact norm sqrt(5+2 sqrt(2)), even when the unsigned graph is not Ramanujan. Only finitely many GP(n,k) are Ramanujan. The general Ramanujan-base Bilu–Linial question remains open.

Run `python verify.py` next to `cert.json` (Python standard library, all exact integer arithmetic). 16,129 parameter pairs, 205,601 outward interval determinant checks; strict signs, no unknown cases. The first-page author and PDF metadata match. Lean not formalized. No release or DOI yet. [Priority assessment](PRIORITY.md) · [O.W.L. rating](RATING.md).
