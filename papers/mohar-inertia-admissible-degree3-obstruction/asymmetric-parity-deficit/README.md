# Local parity-deficit inequality and degree-two boundary

Ximing Wang, South China University of Technology, December 27, 2026.

For all Boolean admissible polynomials with negative-degree bound s and q≥s+2, each (s+2)-dimensional upper face obeys a weighted deficit budget relative to positive-even parity. In particular the top coefficient C satisfies (s+1)C≤s(2^s−1), with stronger local and layer-summed penalties for lower truth-table mismatches. This follows by independently extending Gemini2 R12 using exact incidence multiplicities on the two consecutive upper-face dimensions. No symmetry is used.

At q=4, s=2, the full labeled classification is 62 tables in eight coordinate-permutation classes; top coefficient 2 is attained by exactly one symmetric table. Independent replay of the previously known q=5 exclusion glues 62 labeled facets and checks the final 596 completions. Eriksson AIRR v1 Theorem 1.6 explicitly excludes (5,2), so no firstness claimed for q≤4. EKPS's graph framework and 8/3 exponent, and Eriksson's continuous relaxation, are explicitly credited.

Run `python verify.py` (Python stdlib only). The finite classification is an exact exhaustive computer-assisted proof, not Lean. The general inequality is an analytic proof. Neither implies an improved graph exponent or solves the unrestricted graph inertia question.
