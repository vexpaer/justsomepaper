# Burger–de Villiers–van Vuuren secure domination stability

**Author:** Ximing Wang.

**Vexpaer & many AI**

## Current mathematical result

For every integer \(t\geq5\), the balanced complete \(t\)-partite graph
\[
G_t=K_{\underbrace{3,3,\ldots,3}_{t\text{ parts}}}
\]
satisfies
\[
G_t\in\mathcal S_{3t}^{3t-2}\setminus\Lambda_{3t}.
\]
This gives counterexamples to Burger–de Villiers–van Vuuren (2015), Conjecture 2, at every order \(n=3t\geq15\). The threshold is sharp for this family: \(G_4=K_{3,3,3,3}\notin\mathcal S_{12}^{10}\), witnessed by deleting the 10 edges of \(M_5\sqcup M_5\).

## Priority assessment (2026-12-04)

- **Mathematical priority — provisional first for the sharp-threshold refinement.** The broad disproof of Conjecture 2 is prior work in this same project: release [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/burger-secure-domination-stability-v1.0.0) proved the family for \(t\geq400\). This revision lowers the bound to \(t\geq5\) and proves the obstruction at \(t=4\). It is therefore not the first disproof of Conjecture 2; the provisional novelty claim is the strengthened threshold and sharpness result.
- **Lean priority — provisional first for the strengthened theorem.** The earlier Lean project formalized the \(t\geq400\) result. This revision formalizes the full \(t\geq5\) theorem and the \(t=4\) obstruction. No earlier public formalization of this stronger scope was found in the search.
- **Prior literature.** Burger, de Villiers and van Vuuren, *Edge stability in secure graph domination*, DMTCS 17(1) (2015), [DOI 10.46298/dmtcs.2120](https://doi.org/10.46298/dmtcs.2120), introduced Conjecture 2. The 2014 dissertation [Edge Criticality in Secure Graph Domination](https://sunore.co.za/wp-content/uploads/2015/03/APdeVilliers.pdf) treats \(K_{3,3,3}\) and the different family \(K_{r,r,r}\); the reviewed sources do not give the fixed-part-size-three family \(K_{3,\ldots,3}\) for arbitrary numbers of parts.

Priority labels are provisional and describe this exact refinement, not independent peer review or external certification.

## Lean verification

- Toolchain: Lean 4.36.0; zero Mathlib and zero external dependencies.
- Scope: 6,782 lines, 114 theorems/lemmas.
- Supplied verification report: `lake clean && lake build`, 24/24 jobs, zero errors/warnings; no `sorry`, `admit`, custom `axiom`, `native_decide` or `unsafe`.
- The reported top-level axiom footprint is exactly the Lean core axioms `[propext, Classical.choice, Quot.sound]`.
- Main results: `BurgerSecureDom.disproof_burger_conjecture_2`, `BurgerSecureDom.Gt_in_S_3t_minus_2`, `BurgerSecureDom.G4_not_stable_10`.

The CI workflow rebuilds the project, audits the top-level theorem axioms and runs the independent Python verifier before publishing a release.

## Independent Python verification

`verify.py` checks the base secure domination number, the \((3t-1)\)-edge obstruction, the \(t=4\) double-star obstruction and 700 adversarial/randomized edge-deletion instances for \(t=5,6\). The verifier was run during this update and exited successfully.

## Artifacts

- [Manuscript PDF](paper.pdf)
- [LaTeX source](paper.tex)
- [Complete Lean project ZIP](original.zip)
- [Independent Python verifier](verify.py)

## Release history

- [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/burger-secure-domination-stability-v1.0.0): initial infinite-family disproof for \(t\geq400\).
- [v1.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/burger-secure-domination-stability-v1.1.0): sharp threshold \(t\geq5\), plus the \(t=4\) obstruction.
