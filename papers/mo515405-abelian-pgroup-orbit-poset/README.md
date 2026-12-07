# MO 515405 — Automorphism orbits of subgroups of finite abelian p-groups

Provisional first complete resolution: the subgroup-orbit poset is distributive iff the exponent gap is at most one. In that case it is a product of Young lattices. Minimal non-distributive and non-lattice examples are C_(p^3) × C_p and C_(p^3) × C_p × C_p, respectively.

## Artifacts
- [Manuscript PDF](MO515405_Abelian_pGroup_Orbit_Poset.pdf) and [TeX](MO515405_Abelian_pGroup_Orbit_Poset.tex)
- [Lean source ZIP](MO515405_Lean_Source.zip): supplied report states Lean 4.36.0, 22/22 passing build jobs, 0 sorry, 9 modules and 138 theorems/lemmas.
- [Python verification](verify_mo515405.py)
- [Priority assessment](PRIORITY.md)

## Reproduction
Unzip the Lean source into an empty directory; run `lake clean && lake build` there. Main theorem: `MO515405.mo515405_classification`. CI gates release v1.0.0 on build and axiom audit.
