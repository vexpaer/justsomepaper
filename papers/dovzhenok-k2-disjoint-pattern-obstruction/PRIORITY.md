# Priority and prior-work assessment

## Mathematics — 🟡 provisional

The exact negative resolution of Dovzhenok Problem 1(2) is prior art: TrureTuring issue [#39677](https://github.com/the-omega-institute/trureturing/issues/39677) and merged PR [#39693](https://github.com/the-omega-institute/trureturing/pull/39693), 2026-12-04, already give a fixed two-color 2K₂ counterexample and the repeated-degree factorization. The present provisional priority claim is limited to the parameterized theorem for every finite H whose vertices avoid the color on the K₂ component; edge colors on H are unrestricted. Targeted literature and public-repository searches found no prior statement of this arbitrary-H theorem, but global priority is not asserted as definitive.

## Lean — 🟡 provisional

The prior TrureTuring Lean development formally refutes the universal Problem 1(2) assertion for its fixed 2K₂ witness. This package formalizes the arbitrary-H factorization and obstruction in Lean 4.36.0 using only Init. Gemini reports a clean 14/14 build; the repository workflow replays the build and audits the principal theorem axioms. No priority claim is made for the fixed-witness refutation.

## Scope exclusions

- The oriented-graph analogue is not Lean-formalized.
- Infinite palettes may admit infinitely many singleton colored host types.
- The exact Problem 1(2) disproof and its fixed-witness Lean proof are credited to TrureTuring.
