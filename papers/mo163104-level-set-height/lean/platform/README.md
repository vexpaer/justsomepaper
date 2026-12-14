# MO 163104: real-matrix Lean bridge
The [MathOverflow question](https://mathoverflow.net/questions/163104/symmetric-matrices-with-rhoa-gg-a-infty) asks if a real symmetric matrix with largest absolute row sum at most K times its spectral radius has a unit witness giving at least 0.1 times the spectral radius and height at most 10 K^10. The question is by Seva; Terry Tao suggested geometric slicing in the discussion. This work extends the MIT-licensed Lean source by Ximing Wang in this project. AI assistance was used for the bridge and verification.

- `exact_target` and `mathlib_target` prove the final question in homogeneous, squared-norm form for nonzero real symmetric matrices. It needs no assumed eigenpair and derives K ≥ 1 from the row-sum hypothesis.
- `spectralRadius_eq_mathlib` identifies the largest absolute real eigenvalue with Mathlib's spectral radius over the reals. The row-sum condition bounds every row, equivalently their maximum.
- `improved` retains the 2/15 norm ratio with a linear 3K height bound. The source patch reuses the slice lower-magnitude inequality, eliminating the extra factor of 3K.
- Normalizing the nonzero witness gives the unit version, since height and the norm ratio are invariant under nonzero rescaling. For the original height interpretation the matrix is nonzero. No result about the earlier quadratic-form variant is claimed by these Lean files.
- This is a preparation branch, not a submitted or accepted platform entry. The Left to Solve catalogue did not have a target for MO 163104 when checked; it must not be entered as currently open with the existing proof undisclosed.

## Reproduction
From this project, extract the archived Lean project, apply `linear-height.patch` with `patch -p1` from within the extracted `MO163104Lean` directory, and run `lake build`. For the real bridge use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Build the patched archive with that same Lean version. From the Mathlib checkout, append the patched project's absolute `.lake/build/lib/lean` to the environment supplied by `lake env`, then run `lean /absolute/path/to/RealBridge.lean`. For example:
```sh
export MO_LEAN_LIB=/absolute/extracted/MO163104Lean/.lake/build/lib/lean
export MO_REAL_BRIDGE=/absolute/checkout/papers/mo163104-level-set-height/lean/platform/RealBridge.lean
lake env sh -c 'export LEAN_PATH="$MO_LEAN_LIB:$LEAN_PATH"; lean "$MO_REAL_BRIDGE"'
```
The archive rebuild was checked under Lean 4.36.0 and 4.33.1. The real bridge was checked against the above Mathlib pin on Lean 4.33.1. Its five printed axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`.
