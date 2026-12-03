# Burger–de Villiers–van Vuuren secure domination stability

**Vexpaer & many AI**

## Scope and status

Provisional first disproof of 2015 Conjecture 2 by an infinite counterexample family for t≥400.

## Priority and prior work

Original conjecture: [Burger–de Villiers–van Vuuren (2015), Conjecture 2](https://doi.org/10.46298/dmtcs.2120). K_{3,3,3} is prior work. The t≥400 family and its Lean formalization were not found in the prior search; both priorities are provisional.

## Lean verification

Gemini reported 10/10, 0 sorry and standard axioms; the main disproof and graph definitions are present. Independent CI replay and scoped axiom audit passed: [run 47039042244](https://github.com/vexpaer/justsomepaper/actions/runs/47039042244). The Google Doc's Case 2(b) typo is corrected in the original ZIP and TeX.

[CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/burger-secure-domination-stability-lean.yml). [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/burger-secure-domination-stability-v1.0.0) is published; a successful build verifies only the statements actually formalized.

## Artifacts

- [Original source ZIP](original.zip), containing the complete supplied Lean project.
- [Manuscript PDF](paper.pdf) and [TeX source](paper.tex), unmodified from the archived delivery. Scope qualifications above supersede any broader claims in the supplied manuscript.
- [Python reproduction script](verify.py).

To replay the supplied Lean project:

```sh
unzip -q original.zip -d extracted
cd extracted/burger_secure_domination_stability
lake build
```

The pinned toolchain is Lean 4.36.0. AI-assisted research, manuscript and formalization; priority claims are not external peer review.
