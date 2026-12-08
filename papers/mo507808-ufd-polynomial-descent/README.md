# MO 507808 — UFD polynomial descent

Provisional mathematical priority, 2026-12-08. Original supplied research package.

## Result
For S = F₂(u,v), R = S[x,y,z]/(z² + ux² + vy²), K = Frac(R), the polynomials T²-u and T²-v remain irreducible over K. R is factorial by Nagata's criterion and the affine conic PID argument. The quadratic extensions become isomorphic over K but not over S, giving a negative answer to [MO 507808](https://mathoverflow.net/questions/507808/descent-of-isomorphisms-between-quotients-of-polynomial-algebras). The positive separable case follows relative algebraic closedness and classical [linear disjointness](https://stacks.math.columbia.edu/tag/09IC). The phrase "exact dividing line" means sufficient separability and existence of an inseparable counterexample, not an iff for each inseparable extension.

## Priority and verification
No earlier complete solution found in the question, related literature or GitHub search; priority provisional. [Left to Solve](https://lefttosolve.com/a/artnoage?activity=3) recorded a Lean statement on Nov 29. Gemini reports Lean 4.36.0, 14/14 build jobs, zero sorry and warnings; accepted as reported. Source audit: mo_507808_counterexample assumes the conic relation and base-field nonsquare obstruction, and does not instantiate an embedding of S into K; NagataData assumes the transfer criterion. The concrete UFD construction, irreducibility and full algebra isomorphism are not end-to-end formalized. Full Lean priority is not established. CI replays the supplied project and Python checks; passing CI certifies encoded statements only.

## Reproduction
Unzip MO_507808_Lean_Source.zip; cd MO_507808_Lean_Source; lake build. Run python3 verify_mo507808.py from the paper directory. Original PDF and TeX preserved unchanged.
