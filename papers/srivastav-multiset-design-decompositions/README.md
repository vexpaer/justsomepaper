# Existence Dichotomy, Exact n = 2 Spectrum, and Two-Part Weighted Obstructions for Srivastav–Srivastav Problems 8.6 and 8.5

**Author:** Ximing Wang

**Priority:** provisional first proofs and provisional first Lean formalizations of the scoped results below (2026-12-08); no claim of full resolution of Problems 8.5 and 8.6.

Original problem: Apurv Srivastav and Sudesh K. Srivastav, [Multiplicity types and factorizations in complete multiset designs](https://doi.org/10.61091/um129-07), Utilitas Mathematica 129 (2026), 127–157, published 2026-12-04, p. 155. The original paper establishes canonical orbit regularity and cyclic factorizations; those are prior work.

## Results
- Exact existence dichotomy: n ≥ 4 and q ≥ 2, or n = 3 and q ≥ 3, or n = 2 and q ≥ 6.
- Exact type-mixing class regularity spectrum for n = 2: even q = 2m, jm for 3 ≤ j ≤ 2m−2; odd q = 2m+1, jq for 2 ≤ j ≤ m−1 (m ≥ 3).
- Explicit (4,4) witness with regularity 3.
- Coprime two-part weighted obstruction for n ≤ a: (a+b) divides ρ; sharpness at n=a+1 for b=1.

The general n ≥ 3 spectra and prescribed sequences in 8.6, and general weighted types and prescribed sequences in 8.5, remain open. The odd-q base is corrected to {0,3,q−2,q−1}; its coordinate sum is 2q.

## Verification
Supplied Gemini report: pure Lean 4.36.0, 14/14 jobs, no sorry, core axioms only; Python 4/4 suites passed. The bundled main theorem `srivastav_problem_8_6_and_8_5` states all six scoped results. CI replays the original ZIP without modifying it. To reproduce:
```sh
unzip multiset_designs_lean.zip
cd multiset_designs
lake build
```
[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/srivastav-multiset-design-decompositions-lean.yml). Release is CI-gated.

Priority searches: [GitHub theorem identifier](https://github.com/search?q=problem_8_6_existence_iff&type=code), [arXiv topic](https://arxiv.org/search/?query=complete+multiset+designs&searchtype=all), original paper and cited literature. No equivalent prior result or Lean implementation identified in the searches; priority remains provisional.
