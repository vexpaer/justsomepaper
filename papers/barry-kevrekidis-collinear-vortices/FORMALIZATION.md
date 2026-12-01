# Lean completion roadmap

Target: all finite N ≥ 2, actual real ordered coordinates, `Equilibrium` defined by the alternating reciprocal interaction, existence and uniqueness (and reflection symmetry).

- [x] Submitted abstract Frobenius sum-of-squares, bipartite kernel, monotone alternating-sum bound, conditional uniqueness and reflection.
- [ ] CI-verify the newly submitted real ordered chamber, actual equilibrium force, zero-sum lemma, conditional uniqueness, and N=2 base case in `real-lean/RealModel.lean`.
- [ ] Establish the interlaced Cauchy inverse/residue positivity, orthogonality and determinant identity.
- [ ] Prove derivative/Hessian identity for actual log potential.
- [ ] Establish boundary blow-up for collision clusters and coercivity; compact minimization and stationary point.
- [ ] Compose the results into an unconditional theorem, with an axiom audit.
- [ ] 4.6 is a separate partial-progress theorem; no claim of general spectral gap.

The original source uses a custom ordered-ring class and does not itself instantiate the real analytic model. A clean build alone is not completion of the above checklist.

Build status: original core Gemini-reported pass; new real-model declarations awaiting CI. Neither is an unconditional all-dimensional proof. The missing `ForceAntimonotone` hypothesis must be established for the concrete pair force, and existence must follow via compact minimization.
