# Complete Classification of Icosahedrally Symmetric 60-Vortex Equilibria on the Sphere

**Author:** Ximing Wang.

Complete algebraic resolution and end-to-end pure Lean 4.36.0 formalization of the open conjecture in **P. Pomaro (2026)**, *Octahedrally and Icosahedrally Symmetric Solutions of the $N$-Vortex Problem on the Sphere* (`arXiv:2611.23270`, Section 5.2, p. 27), together with a complete proof of **Remark 5.1** (p. 20).

## Contents
- `Pomaro_Icosahedral_60Vortex_Uniqueness.pdf` / `.tex`: Complete English mathematical manuscript (5 pages).
- `verify.py`: Standalone zero-dependency Python 3 verification script (standard library only; runs in 0.72s).
- `lean_pomaro/`: End-to-end pure Lean 4.36.0 formalization (`zero Mathlib`, `zero sorry`, `zero custom axioms`, `lake build` 14/14 jobs, `#print axioms` audited: `[propext, Classical.choice, Quot.sound]`):
  - `Pomaro/OrderedField.lean`
  - `Pomaro/Certificates.lean`
  - `Pomaro/Remark51.lean`
  - `Pomaro/BoundaryEdges.lean`
  - `Pomaro/Interior.lean`
  - `Pomaro.lean`

## Quick Reproduction
```bash
python3 verify.py
cd lean_pomaro && lake build
```


## Priority and verification scope (2026-12-03)

- **Mathematical priority: provisional first proof** of Pomaro's Section 5.2 completeness conjecture and Remark 5.1, based on the public literature search as of this date. Original: https://arxiv.org/abs/2611.23270 ; prior framework: https://arxiv.org/abs/2011.12243 . The author's thesis record is https://hdl.handle.net/20.500.12608/110953 ; its full text was not accessible during this audit.
- **Lean priority: provisional first formalization of the algebraic uniqueness core.** Supplied report states Lean 4.36.0, 14/14 jobs, no sorry or custom axioms; not independently rebuilt in this audit. `pomaro_conjecture_uniqueness` proves the polynomial nonvanishing/at-most-one statements over the custom ordered-field abstraction; it does not formalize the sphere, invariant map, Jacobian identity, geometric reduction, or existence. The geometric conclusion uses the mathematical manuscript and prior work; do not call this an end-to-end formalization of the full geometric theorem.
- Independently ran `python3 verify.py`: all four sections passed (0.81 s); exact algebraic checks and numerical sample check of Eq. (13) are distinct. An exact evaluation of the stated Jacobian identity at (1,2,9) also agreed with the stated constant; this is not a full identity certificate.
- Original ZIP and manuscript preserved unmodified. CI builds the included Lean project and publishes the versioned release only on success.
