# Harmonious labelings of the disjoint union of a cycle and a 3-vertex path

Independent Lean 4 formalization, attributed to Ximing Wang with AI assistance. Imported 2026-12-09.

## Priority correction
Mathematical priority: **not first**. Ichishima, Muntaner-Batle, Oshima and Takahashi, *On certain labelings of disjoint unions of cycles and stars*, Bull. Math. Soc. Sci. Math. Roumanie 69(2), 199–217 (2026), [Theorem 3, p. 203](https://bulletin.ssmr.ro/pdf/69-2/articol_6.pdf), prove that C_m union S_n is super edge-magic for even m >= 6 and n >= 1. Taking n=2 gives P_3; reducing the bijective vertex labeling 1,...,q+1 modulo q=m+2 yields vertex surjectivity and distinct edge sums because those sums are q consecutive integers. The odd cases and m=4 were already known (Ng et al. [2021](https://doi.org/10.1088/1742-6596/1725/1/012088); [Gallian 2026, p.29](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf)). The supplied archival ZIP contains paper.tex with an outdated priority claim; it is retained for provenance, not as an original resolution.

Lean priority: **provisional first equivalent complete formalization**; searches of GitHub and public literature for HarmoniousCyclePath, ng_sugeng_even_conjecture and harmonious labeling found no earlier equivalent Lean result. Not a claim of globally certified priority.

## Build
Unzip `102_Ng_Sugeng_Harmonious_CmP3_source.zip`, enter `lean_project`, and run `lake build` then `lake env lean HarmoniousCyclePath/MainTheorem.lean`. Pure Lean 4.36.0, no Mathlib. Supplied report: 16/16 build, 0 sorry, 0 native_decide, standard axioms only; independent collection CI pending. Python verifier independently reproduced 498/498 cases m=3..500.

Main theorems: `HarmoniousCyclePath.ng_sugeng_even_conjecture` and `HarmoniousCyclePath.cm_cup_p3_harmonious_all`. The finite graph model explicitly includes both components, vertex surjectivity and edge-sum bijectivity.
