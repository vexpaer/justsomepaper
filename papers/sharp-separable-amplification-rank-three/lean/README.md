# Lean formalization (in progress)

This package formalizes the real scalar optimization in Sections 2–4 of the paper. It is not an end-to-end formalization of the quantum operator theorem.

- rankOne, rankTwo: filtered scalar bounds.
- weightedPairs, threePairBound, rankThree: rank-three optimization, including the global Gram inequality and the three off-diagonal bounds as explicit hypotheses.
- transfer: scalar Cauchy–Schwarz transfer.
- Audit.lean: theorem-level axiom audit.

The complex-matrix layer now includes trace-product positivity, the two-coordinate trace bound, zero-trace product vanishing, the first equality identities, diagonal Schmidt-basis trace contraction and positive transpose/compression. The scalar core passed CI at run 47624190388. New matrix results, the exact independent scalar minimizations (including zero coefficients), overlap subtraction, and normalized Hilbert–Schmidt Cauchy–Schwarz are pending further CI.

The new rankThreeFromTraceData theorem derives the diagonal energy defects and global Gram inequality directly from PSD matrices; it assumes only the three scalar off-diagonal bounds.

The new rankThreeFromPhaseTests theorem also derives all three off-diagonal bounds by exact optimization of positive phase tests. The remaining main bridge is to derive these phase tests from the original bipartite operator and product-overlap constraint and identify the actual filtered energy. The 37-theorem trace/phase-test package passed CI at run 47625525083.

Remaining: derive the remaining hypotheses from complex positive matrices and product overlap, handle arbitrary rank, formalize the Schmidt compression and tensor trace identity, prove Werner–Holevo attainment, and prove the complete equality/rigidity classification. CI status must be checked before describing any theorem as verified.

Run: lake build; lake env lean Audit.lean

The bipartite bridge now defines actual product vectors, their matrix embedding, first-party compression and product positivity; the new proofs are under CI.

The product-positive phase-test derivation and I ⊗ B deficit bridge are added; CI pending.

The rankOne/Two/ThreeOperatorBlocks theorems now state the bounds on actual bipartite operator blocks using PSD J and product-positive filtered deficit. CI pending.

Added the explicit first-party diagonal filter, Frobenius-square trace decomposition and actual rank-two/three filtered inequalities. CI pending; unfiltered overlap normalization, arbitrary Schmidt compression and rigidity are still outstanding.

Added the Kronecker reference operator and second-party congruence. originalFilteredRankTwo/Three now state bounds on the fully filtered original J from positivity and product positivity of 1−J. CI pending.

Added full trace Cauchy–Schwarz, diagonal Schmidt filters and rank-two/three tensor contraction statements in the Schmidt basis. New statements pending CI; arbitrary-basis Schmidt decomposition, sharpness and equality classification remain.

Added the exchange operator, antisymmetric Werner–Holevo PSD/product-deficit witness and exact qutrit trace value 4/3. CI pending; connecting the witness to the Schmidt contraction and proving arbitrary-basis/rigidity remain.

Added rank-one tensor contraction and an actual paired Schmidt vector/Kronecker expectation identity; rank-three expectation is now explicitly stated on the tensor-product coordinate space. Pending CI.
