# Scope and priority audit, December 26, 2026

The theorem extends the repository's prior degree-two large-side result (R409, fbe4a29551ee69765e13f2d3c719187e49c64107) by eliminating the p,q≥5 condition. In e598a8c0830ceab0674176e91d847eaa6ed2b455, 67/132 reduced small-side templates were certified; the remaining 65 are all covered by the present proof. R411 (a2500d424b2d3d472318fcc958b38e41a059fff4) concerns induced-H7-free degree-three large-side graphs, not this missing small-side scope. This is a scoped mathematical advance, not general Woodall resolution.

Closest existing literature:
- D. R. Woodall, Menger and König systems (1978), LNMath 642, 620–635: the unweighted conjecture.
- Edmonds & Giles, Ann. Discrete Math. 1 (1977), and Schrijver, Discrete Math. 32 (1980): weighted conjecture and counterexample.
- Abdi, Cornuéjols & Zlatin, [On Packing Dijoins in Digraphs and Weighted Digraphs](https://doi.org/10.1137/22M1506511) (2023), sufficient conditions via degree-imbalance parameter rho and Decompose-and-Lift; not arbitrary individual weightings on the present deletion class.
- [A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs](https://doi.org/10.1002/jgt.70076) (JGT 2026): chordal underlying graph. The present class includes induced C4 and hence is not chordal in general (e.g. any K_{2,2} with H empty). Chordal overlap is not a first-result claim.

Targeted searches for complete bipartite / dense bipartite / deletion degree-measured weighted dijoin packing found no equivalent unconditional theorem. No exhaustive priority claim. The finite independent audit and repaired all-disjoint-blocker argument are part of the contribution. No Lean certificate, external publication or claim of O-level general conjecture solution.
