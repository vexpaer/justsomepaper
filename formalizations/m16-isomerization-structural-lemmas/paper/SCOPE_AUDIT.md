# Intake scope audit

## Classification

- Mathematical priority: not first; this package makes no new mathematical theorem claim and does not resolve M16.
- Lean priority: provisional first public Lean formalization located for this exact integrated package. Exact-identifier searches for the supplied module and its distinctive theorem names returned no public GitHub matches. Related physics formalization work exists, including Physlib's angular-momentum multipole sum rule, but it is not an equivalent molecular dipole/path formalization.
- Official problem: [Open Quantum Problems M16](https://openquantumproblems.com/p/M16) remains Sharp · Open. The official page says general flexible molecules remain open.

## Corrections made before repository intake

1. The supplied source called the sum over the three orthonormal coordinate axes a "spherical average". It is a finite orthonormal-axis sum / trace-zero identity, not a spherical integral. The active Lean docstring and Python output now use the accurate description.
2. The HCN certificate's value 47 is the charge-weighted center numerator C. With total charge 14, the centroid coordinate is 47/14. The active Lean comment and Python variable name now say so.
3. The supplied Lean header and manuscript claimed an exact path-concatenation peak formula. No such theorem appears in the supplied Lean declarations, so that claim is excluded from the deposited scope and CI audit.
4. The diameter theorem proves a one-way diameter-to-centered-inertia upper bound, not a two-way compactness equivalence.
5. The supplied attraction theorem's docstring also claimed strict perpendicular repulsion, while the source only proved the equality formula. The intake Lean file adds a separate strict-positivity theorem with explicit nonzero hypotheses.
6. The one-dimensional center-of-mass/Lagrange identity remains a one-coordinate integer theorem. The Python verifier checks the corresponding 3D integer-vector identity independently; that 3D theorem is not claimed as Lean-formalized.
7. The path energy is an arbitrary function into Int on a List. InBall is an arbitrary predicate. There is no Born-Oppenheimer Hamiltonian, electronic ground-state energy surface, continuous path space, Euclidean ball, common-translation compactness theorem, or proof of the escape-energy lower bound.
8. The manuscript reports 503 source lines, while the retrieved Google Doc text export contains 456 nonempty paragraphs. The repository does not rely on the manuscript's line-count claim.

## Verification

The supplied report states that Gemini compiled the original Lean 4.36.0 source with zero sorry and no custom axioms. The repository CI replays lake build, audits every top-level theorem declaration in the intake source, and runs the corrected standard-library-only Python verifier.
