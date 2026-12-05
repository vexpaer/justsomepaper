# Maxima of odd-power displacement sums over permutations

For a permutation of `Fin n`, `F n q σ` sums the q-th powers of the signed displacements. For every positive n and odd q ≥ 3, the finite maximum is achieved by the shift-and-reverse member exhibited by the main theorem. The package also verifies the polynomial expressions for the cubic and fifth-power candidate sums, the exact cubic optimizer, and two-sided explicit cubic estimates. The fifth-power identity is for the candidate sum, not a closed-form formula for the global fifth-power optimizer.

## Provenance and licence

Based on Ximing Wang, *Global Optimality of Shift-and-Reverse Permutations for Odd-Power Displacement Sums*, v1.0.0, [Zenodo 24625736](https://doi.org/10.5281/zenodo.24625736). The versioned CC BY 4.0 deposit contains the original Lean source in its ZIP. This adaptation splits definitions, statements and proofs, names two bounded permutations in the statement, and pins a newer Lean/Mathlib release; it does not change the mathematical statements. The repository contains only the adapted project and metadata, not the article it cites or vendored dependencies. Mathlib and other external dependencies keep their own licences.

The displacement-sum conjecture, candidate permutations and earlier asymptotic results are due to Jean-Christophe Pain, *Maxima of Partial Sums over the Symmetric Group*, [INTEGERS 26 (2026), #A125](https://math.colgate.edu/~integers/aa125/aa125.pdf). No new priority or endorsement assertion is made here.

Run `lake build` with the pinned toolchain; the Challenge deliberately omits proofs, and Solution does not import it.
