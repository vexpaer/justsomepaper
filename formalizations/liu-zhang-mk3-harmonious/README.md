# Liu–Zhang: harmonious labeling of \(mK_3\)

Independent Lean 4 formalization, attributed to Ximing Wang with AI assistance. Imported 2026-12-11.

## Priority assessment

**Mathematical priority: not first.** Liu and Zhang (1993), *On Harmonious Labelings of Graphs*, prove the odd-$m$ construction and state the remaining \(m\equiv0\pmod4\) case as a conjecture. Andrzej Żak (2009), *Harmonious order of graphs*, explicitly determines the harmonious order of disjoint unions of triangles with an even number of components; the 2024 *Dynamic Survey of Graph Labeling* records this as the result for \(2nK_3\). Since a graph is harmonious exactly when its harmonious order equals its edge count, the even case was already settled. The full iff characterization therefore predates this formalization.

- [Liu–Zhang (1993), original article](https://combinatorialpress.com/article/ars/Volume%20036/volume-36-paper-34.pdf)
- [Żak (2009), DOI](https://doi.org/10.1016/j.disc.2009.05.010)
- [Żak (2009), ScienceDirect abstract](https://www.sciencedirect.com/science/article/pii/S0012365X09002714)
- [Gallian, *Dynamic Survey of Graph Labeling* (2024), §2.5](https://www.combinatorics.org/files/Surveys/ds6/ds6v27-2024.pdf#page=40)

**Lean priority: 🟡 provisional first equivalent complete formalization.** Targeted public GitHub searches for the exact theorem identifiers and for harmonious \(mK_3\) formalizations found no equivalent Lean artifact. This is a provisional priority assessment, not a global novelty certification.

## Formalized statements

The archived Lean project is pure Lean 4.36.0 and has no Mathlib dependency.

- `two_regular_even_not_harmonious`: modular-sum obstruction for an even-order 2-regular edge-list model.
- `mK3_not_harmonious_of_even`: every even \(m\ge2\) gives a non-harmonious \(mK_3\).
- `mK3_harmonious_of_odd`: Liu–Zhang's explicit odd-$m$ construction.
- `mK3_harmonious_iff`: the complete characterization for every \(m\ge1\).
- `liu_zhang_conjecture_mod4`: the original \(m\equiv0\pmod4\) case.

The supplied sources contain 0 `sorry`, 0 `admit`, 0 explicit `axiom` declarations and print the standard Lean axiom dependencies. The repository CI rebuilds the project and checks the axiom output before publishing a release.

## Build

```bash
unzip -q Round112_LiuZhang_mK3_Harmonious.zip -d source
cd source/Round112_LiuZhang_mK3_Harmonious
lake build
lake env lean Round112_mK3_Harmonious.lean
```

The Python verifier is an independent finite sanity check: it exhaustively tests all simple 2-regular graph isomorphism types of orders 4 and 6, checks the modular obstruction over even orders through 6000 and even \(m\) through 2000, and tests the odd construction through \(m=2001\). It is supplementary to the general Lean proof.

## Archived manuscript

The original December 2026 manuscript is preserved verbatim in [PDF](paper/liu_zhang_mk3_harmonious.pdf) and [TeX](paper/liu_zhang_mk3_harmonious.tex). Its statement that the conjecture remained open in the 2026 survey is superseded by the 2009 Żak result above; the manuscript is retained for provenance and is not presented as a first mathematical proof.

## Verification

- [Lean CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/liu-zhang-mk3-harmonious-lean.yml)
- [CI run 48706739386 — passed](https://github.com/vexpaer/justsomepaper/actions/runs/48706739386)
- [GitHub release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/liu-zhang-mk3-harmonious-v1.0.0)
