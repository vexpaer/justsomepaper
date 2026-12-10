# Coherent type correction for the entanglement cost of Werner and isotropic states

**Author:** Ximing Wang. **Version:** v1.6.0. **Status:** mathematical proof; no new Lean formalization.

For any bipartite local twirl with an orthogonal sector simplex, the asymptotic LOCC cost at a sector distribution is the infimum of pure-block entropy rates with matching **mean** sector frequencies. The means replace all multi-site sector-distribution constraints in the asymptotic problem. The proof coherently estimates the seed's sector counts to below the target's fluctuation scale using sublinear ebits, adds independent sector spectators to correct the discrepancy, and shows that the entire output is close in trace distance. The two motivating instances are the standing Werner and isotropic cost problems.

For Werner states this also gives the exact unrestricted variational formula for the endpoint slope and a finite-block criterion for strict formation nonadditivity. For isotropic states it identifies the endpoint slope with the inverse of the limiting qudit log-Sobolev constant, so exact tensorization is equivalent to equality of cost and formation near the pure endpoint. This version does not compute the higher-dimensional optima or claim a nonadditivity witness.

- [Proof (PDF)](coherent-type-correction.pdf), [LaTeX](coherent-type-correction.tex)
- [Scope and priority](PRIORITY.md)
- `python3 verify_type_correction.py` replays exact finite-probability checks, not the quantum algorithm or the proof.
