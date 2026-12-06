# Lean formalization — verified partial scope

Latest certified checkpoint: [192-theorem CI](https://github.com/vexpaer/justsomepaper/actions/runs/47648419756), commit [34f9ed2](https://github.com/vexpaer/justsomepaper/commit/34f9ed2adba1f66330c53a415d3e54f104996a8d). All 192 audit targets passed the build and axiom audit; no sorry, admit or custom axioms.

## Verified scope

- Full grouped-tester upper bound at the minimum of the two actual Schmidt ranks; ranks 1, 2, 3 and general ranks.
- Rank-sized Schmidt decompositions, actual matrix compressions and product-positive overlap bounds.
- Normalized rank-three paired saturation forces transpose agreement and equality of the filtered energies.
- Saturating filtered operators have the Werner–Holevo block form: flat rank-three amplitudes, orthogonal projection ranges, coherent partial isometries, equal spectator dimensions and a constructed local unitary.
- Qutrit Werner–Holevo trace witness.

## Remaining development

The [rigidity development branch](https://github.com/vexpaer/justsomepaper/tree/sharp-separable-rigidity-dev/papers/sharp-separable-amplification-rank-three/lean) integrates arbitrary-tester equality with positive overlap normalization, defines the actual attained maximum separable overlap, and constructs sharpness witnesses with exact tester ranks. These additions require their own successful CI and audit. The complete end-to-end paper status is not yet certified.

Run `lake build` and `lake env lean Audit.lean`.
