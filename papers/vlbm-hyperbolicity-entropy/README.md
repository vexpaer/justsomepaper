# VLBM hyperbolicity versus kinetic entropy stability

**Priority:** provisional first mathematical contribution. **Lean:** partial component-level formalization, not end-to-end verification.

## Mathematical results

1. **Equilibrium forward implication.** For an admissible VLBM with an invertible moment-coordinate map, strict convexity of the kinetic entropy and the mass-constrained equilibrium minimization property give a common positive-definite symmetrizer for all directional transport matrices at equilibrium (Z = 0). The theorem is local to equilibrium and assumes an admissible moment basis.
2. **D1Q2 converse failure.** For 0 < omega < 2, omega != 1, the exact characteristic discriminant is positive for every real flux speed v. At (lambda, v, omega) = (1, 2, 3/2), the non-diagonal SPD matrix [[37, 1], [1, 1]] symmetrizes the equivalent-system matrix outside the entropy-stable interval |v| < lambda. The omega = 2 decoupling is already visible in the 2024 source and is not claimed as new.
3. **D1Q3 converse failure.** At (lambda, alpha, omega) = (1, 1/3, 3/2), an exact sum-of-squares certificate proves that the cubic characteristic discriminant is positive for every real v. An explicit non-diagonal SPD witness is given at v = 1/2, outside |v| < 1/3.
4. **D2Q3 and D2Q4 controls.** These calculations reproduce representative symmetrizers and positivity checks from Guillon–Helie–Helluy (2024). Their general one-parameter symmetrizer calculations are prior work and are not claimed as new mathematics.

## Formalization scope

The Lean project uses Lean 4.36.0 and Init only. The supplied source README reports 16/16 successful lake build jobs, zero sorry, and zero warnings; the repository workflow rebuilds it and audits the listed declarations.

Formalized components include exact scalar Strang multipliers, a scalar block-symmetry identity, a scalar Lagrange-orthogonality identity, the D1Q2 discriminant certificate and one SPD witness, the D1Q3 cubic SOS certificate and one SPD witness, and the displayed D2Q3/D2Q4 matrix identities and selected Sylvester-minor statements.

Not formalized end-to-end: the full matrix-valued arbitrary-dimension forward theorem; the implication from positive characteristic discriminant to real diagonalizability and an SPD symmetrizer; and the one-dimensionality/necessity claims for the D2Q3/D2Q4 symmetrizer spaces. The Lean package is therefore partial, despite its reported successful build.

## Reproduce

- Lean: `cd lean && lake build`
- Python: `python3 -m pip install numpy sympy && python3 verify_vlbm_conjecture.py`
- The Python verifier passes all four suites.
- The PDF is attached to the GitHub release: [paper.pdf](https://github.com/vexpaer/justsomepaper/releases/download/vlbm-hyperbolicity-entropy-v1.0.0/paper.pdf).

## Prior work

K. Guillon, R. Helie, and P. Helluy, “Stability analysis of the vectorial Lattice-Boltzmann method,” ESAIM: Proceedings and Surveys 77 (2024), 46–78. [arXiv:2402.09813](https://arxiv.org/abs/2402.09813), [DOI: 10.1051/proc/202477046](https://doi.org/10.1051/proc/202477046). The original paper already derives the D1Q2 general symmetrizer equation (Theorem 15) and the D2Q3/D2Q4 one-parameter families (Theorems 19 and 22).

Related but distinct: T. Bellotti, P. Helluy, and L. Navoret, “Fourth-order entropy-stable lattice Boltzmann schemes for hyperbolic systems,” SIAM J. Sci. Comput. 47(1) (2025), A586–A611, [DOI: 10.1137/24M1646364](https://doi.org/10.1137/24M1646364).

Mathematical and Lean priority remain provisional; targeted searches did not identify an equivalent later proof or public Lean implementation.