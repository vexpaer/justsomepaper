# Audit and reproducibility

The proof is uniform in tensor length and uses the prior exact matching-law equality-face description. The balanced-subset decomposition is proved directly using the up/down operator identity and the dimension of the permutation commutant; the parity projection follows by inclusion-exclusion. The odd module follows by projecting the dummy contraction to the m-subset sector. Explicit four-site and three-site switches distinguish every eligible degree. Lower-order indistinguishability is a literal convex-mixture example, not a signed-only construction.

Run with Python 3 and NumPy:

    python verify_marginal_ranks.py
    python verify_direct_laws.py

The first audit computes 35 exact modular rank equalities (prime 1009), enumerating actual matching laws through n=10. The second independently expands integer-weight laws and verifies every moment via a zeta transform: 1,493,358 exact identities. These corroborate, rather than replace, the uniform mathematical proof. No Lean or external expert review.
