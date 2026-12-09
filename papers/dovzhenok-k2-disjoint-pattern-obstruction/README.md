# A General Obstruction for Totally Colored (F, φ)-Irregular Graphs

**Result:** a parameterized obstruction for every pattern F = K₂ ⊔ H, where the K₂ vertices and edge have color c₁ and every H-vertex avoids c₁.

## Priority verdict

- **Proof:** 🟡 provisional first statement/proof of the arbitrary-H strengthening.
- **Lean:** 🟡 provisional first formalization of the arbitrary-H theorem.
- **Original Problem 1(2) refutation:** ❌ not first. TrureTuring issue [#39677](https://github.com/the-omega-institute/trureturing/issues/39677) and merged [PR #39693](https://github.com/the-omega-institute/trureturing/pull/39693) already supplied the fixed 2K₂ counterexample, degree factorization, repeated-degree argument, and Lean refutation on 2026-12-04.

The new theorem factors, for each vertex v in the c₁-class, deg_(F,φ)(v) = deg_(G₁)(v) · N_H, and applies the repeated-degree lemma for finite simple graphs. The edge colors on H are unrestricted.

## Palette boundary

For a finite palette C, every irregular host has order 0 or 1, hence at most |C|+1 color-isomorphism types if the empty graph is admitted. For the strict two-color palette this is at most three types (empty graph plus two singleton colorings). With an infinite palette, differently colored singleton hosts can form infinitely many color-isomorphism types; the palette-independent theorem is the order-at-least-two obstruction.

## Source and verification

- Original Gemini package: [source-package.zip](source-package.zip); its SHA-256 is checked by CI.
- Corrected manuscript and Python verifier are committed separately and overlaid on the original archive before verification.
- Lean 4.36.0, Init-only, 6 source files / 1,658 lines.
- Gemini-supplied report: lake build 14/14, 0 sorry, 0 native_decide.
- Project CI replays the Lean build, theorem-axiom audit, Python checks, and manuscript PDF build; successful main-branch CI publishes v1.0.0.
- The oriented-graph analogue remains an informal remark and is outside the Lean scope.

## References

- Dovzhenok, [arXiv:2612.05704v1](https://arxiv.org/abs/2612.05704)
- [TrureTuring issue #39677](https://github.com/the-omega-institute/trureturing/issues/39677)
- [TrureTuring PR #39693](https://github.com/the-omega-institute/trureturing/pull/39693)
