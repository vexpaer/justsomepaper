# Lean formalization — main theorem verified

Certified source: [241-theorem CI](https://github.com/vexpaer/justsomepaper/actions/runs/47651835424), commit [c74686e](https://github.com/vexpaer/justsomepaper/commit/c74686e08e1e9c9d03aa965ec21619df7d95309c). The build and all 241 axiom audits passed. No proof placeholders or custom axioms; the audit allows only the standard Lean foundational axioms.

## Verified main theorem

- Actual attained maximum of the product-vector expectation for positive operators.
- Arbitrary grouped testers with actual Schmidt ranks, either orientation, and the sharp minimum-rank bound.
- Exact sharpness for ranks 1, 2 and 3, with normalized testers of those ranks.
- Complete rank-three equality witness: flat rank-three amplitudes, rank divisibility, orthonormal spectator bases, transpose agreement and the Werner–Holevo diagonal/off-diagonal block form of both normalized compressions.
- General rank bound and strong qubit multiplicativity for the actual grouped overlap.
- Spectator filter intertwining with a common spectator operator.

See [proof coverage](PROOF_COVERAGE.md). Explicit tensor-notation conjugation and the repeated-filter matrix identity are additional equivalent formulations in the rigidity development branch. The Choi-map and tripartite injective-norm interpretations are not independently formalized in dedicated channel/tensor APIs.

Run `lake build` and `lake env lean Audit.lean`.
