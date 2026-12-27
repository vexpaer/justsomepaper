# Locally-fixed affine cohomology and Zak-fibre obstructions (R224)

**Ximing Wang** · [PDF](paper.pdf) · [TeX](paper.tex) · **Lean not formalized / queued**.

For odd dimensions d = p²m (p odd prime, m odd), classify locally fixed affine lifts of congruence-kernel two-planes. Non-split anisotropic lifts have at least four singleton Zak fibres and cannot stabilize any true WH r-SIC in dimension p² at any nontrivial rank. The odd-m central-rank and small-rank obstructions and exact pure-symplectic discrete minimum are additional scoped results. No rank-one SIC existence/nonexistence in general, no result for even m or arbitrary affine subgroups.

Reproduction: run `python verify_round224.py` (requires mpmath) and `python independent224.py`. The frozen Gemini1 source and verifier match the supplied ZIP hash; original replay matches its declared output. Independent exact checks: 13,205 maps, 12 nontrivial signatures, 22,608 rank replays. Dot restricted the even-dimensional claims to the justified odd-dimensional splitting, checked conjugation and normalized scalar phases, and verified the rank inequality on integer block sizes. The original verifier includes additional arithmetic-only even-m cases, not an even-dimensional Clifford proof.

Priority is provisional. [AFK 2026](https://arxiv.org/abs/2609.39192) handles ghost r-SICs and conditional passage to true projectors; [ABFG 2019](https://arxiv.org/abs/1903.06721) gives central-rank existence. Earlier [parity/affine](../parity-affine/) and [torsion shear](../torsion-affine/) are credited. No equivalent full anisotropic locally-fixed obstruction located in targeted search. Not a proof of Zauner's conjecture. AI assistance disclosed.
