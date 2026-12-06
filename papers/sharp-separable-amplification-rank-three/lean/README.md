# Lean formalization — verified partial scope

Lean 4 verification: [CI run 47634519829](https://github.com/vexpaer/justsomepaper/actions/runs/47634519829), commit [bc6bd20](https://github.com/vexpaer/justsomepaper/commit/bc6bd2019891585b298197fb4f30fdff394e2efc).

All 103 theorem declarations in SharpSeparable.lean compile and pass the theorem-level axiom audit (no sorry, admit, or custom axioms).

## Verified scope

- Exact scalar rank-one, rank-two and rank-three inequalities and phase-test optimization.
- Actual finite complex bipartite matrices, product vectors, product positivity, compression, block positivity and trace inequalities.
- Derivation of the phase tests and filtered energy bounds from PSD operators and the normalized product-positive deficit, rather than assuming scalar pair bounds.
- Original filtered operator bounds at ranks one, two and three; explicit first- and second-party diagonal filters, trace Cauchy–Schwarz and tensor Schmidt-coordinate contraction bounds.
- Paired Schmidt vector / Kronecker expectation identity and the rank-three paired expectation bound.
- Werner–Holevo antisymmetric operator: Hermiticity, PSD, product-positive deficit and exact qutrit trace witness of 4/3.

## Remaining formalization

- Reduction from arbitrary tester vectors to the compressed paired Schmidt basis, including overlap normalization for unnormalized input operators.
- The general-rank r/2 bound.
- Connect the sharpness witness to the original universal theorem and complete the equality / local-unitary rigidity classification.

The current package is a substantial machine-checked partial formalization, not a claim that the entire paper or its equality theorem is Lean verified.

Run `lake build` and `lake env lean Audit.lean`.
