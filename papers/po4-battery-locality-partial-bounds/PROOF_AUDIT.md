# Proof and scope audit

## Theorem 1 — pairwise anticommutation

The double-counting step is valid: every nonzero anticommuting pair must have intersecting supports, since disjointly supported nonzero operators commute. Summing local loads over a maximum-norm support gives the weight bound; H_B^2 = sum_X h_X^2 then yields the quadratic norm ceiling. Mathew's K_M family supplies the matching-order lower bound. The Lean file checks the scalar algebraic sublemmas, not the operator identity or norm argument.

## Theorem 2 — intersecting support hypergraphs

The total-weight estimate sum_X ||h_X|| <= k_B g_B follows by fixing one support and summing local loads over its vertices. The matrix K is a positive-semidefinite weighted incidence Gram matrix; the real Gram matrix M is positive semidefinite. Nesterov's pi/2 inequality then gives the stated square-root bound. The extension to three Pauli components uses contractive Pauli-twirl projections. These operator/matrix steps are not formalized in Lean.

## Theorem 3 — commuting batteries

The constant 2 is prior to this manuscript: Mathew (2026) already proves the commuting-battery bound. The Riesz interpolation formula gives an alternative derivation from the known spectral-transition-width bound. The block-disjoint-union corollary is the new consequence obtained by treating each anticommuting block as one commuting super-site.

## Theorem 4 — general noncommuting batteries

The original citation to Füredi (1981) was insufficient for the weighted fractional-edge-colouring step. The corrected proof uses Füredi–Kahn–Seymour (1993), Theorem 1.3, for weighted fractional matchings in uniform hypergraphs. Combining terms with identical supports, then padding each nonempty support with private vertices, preserves intersections and leaves the fractional-matching polytope unchanged (the new singleton-edge constraints are redundant). The polytope inclusion gives a fractional decomposition into matchings of total weight at most (k_B-1+1/k_B)g_B. Applying the prior commuting constant-2 bound to each matching yields the stated result. Lean verifies only the scalar arithmetic factor, not the FKS theorem or the padding argument.

## Theorem 5 — ancilla-free one-site chargers

After shifting each one-site term by its spectral midpoint, its norm is half its spectral spread. The sum of local spreads is bounded by twice the norm of the sum because the one-site terms act on disjoint qubits. Combining this with the local commutator estimate gives the constant-2 bound. Lean verifies only the scalar interval inequality.

## Verification boundary

verify_PO4_battery_locality.py tests selected finite matrices and scalar examples. It is a regression/spot-check suite, not a proof of the universal statements. The full operator-theoretic proofs and their external ingredients remain in the manuscript.

## Open scope

No result here determines the asymptotic growth of F(k_B) for arbitrary non-intersecting, non-block-disjoint support hypergraphs. Official PO4 remains open.
