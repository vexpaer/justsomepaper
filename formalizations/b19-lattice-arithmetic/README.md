# B19 — scoped BCC/FCC lattice arithmetic (Lean-only)

**Official problem:** [Open Quantum Problems B19 — Wigner crystallization of three-dimensional jellium](https://openquantumproblems.com/p/B19)  
**Official status:** Sharp / Open. This project is not a solution of B19.  
**Priority:** mathematical proof — ❌ not first; Lean formalization — 🟡 provisional first public formalization of this exact scoped package.  
**Toolchain:** Lean 4.36.0, pure Lean `Init`, no Mathlib dependency.

## Scope actually formalized

The supplied source contains 20 theorem declarations and 13 explicit `#print axioms` audits. The source report states 0 `sorry`, 0 custom axioms, 0 `native_decide`, and no warnings. The repository CI rebuilds the file and checks the listed axiom reports.

The Lean statements cover:

- Integer-coordinate parity descriptions of BCC and FCC, closure under addition, shortest nonzero squared-norm bounds (3 and 2), and attaining vectors.
- Even dot products for BCC/FCC vector pairs, together with determinant and matrix-product certificates.
- Integer identities for the cleared-denominator Hermite-cube scaling relation and the specific ordering (16<27<32).
- Scalar crossover equivalence, a completed-square polynomial identity, cell neutrality, and finite integer comparison certificates.

## Formalization limits

The manuscript uses broader geometric and physical language than the Lean statements themselves justify. In particular:

1. `bcc_fcc_dual_dot_even` proves the dot-product divisibility statement. The matrix certificate records a determinant. The file does not define a dual-lattice set and prove the set equality (L_{BCC}^{*}=\frac12 L_{FCC}), nor does it prove that the parity predicates coincide with the spans of the displayed basis matrices.
2. The Hermite result is a cleared-denominator integer identity and a comparison of three fixed values. There is no general Hermite invariant or geometry-of-numbers theorem in the file.
3. The jellium result is integer polynomial algebra. The source does not define the real-valued many-body energy functional or prove its physical lower bound under positive-real hypotheses.
4. The Madelung ordering certificate compares supplied integer literals. It does not derive Ewald sums, Madelung constants, or an energy minimization theorem.
5. No quantum jellium Hamiltonian, thermodynamic-limit ground state, translation-symmetry breaking, Bragg order, or BCC periodic order of ground-state correlations is formalized.

Accordingly, this is a small, self-contained Lean formalization of selected lattice-arithmetic facts. It must not be cited as a resolution of either stage of B19.

## Mathematical priority and related work

The underlying crystallographic facts are established mathematics. Standard solid-state references describe the reciprocal-lattice duality between BCC and FCC; see [Reciprocal lattice — Solid State Physics notes](https://cmp.df.unipi.it/roddaro/SSPnotes/ch02-reciprocal.html). The [BCC lattice reference](https://mathworld.wolfram.com/Body-CenteredCubicLattice.html) records the standard parity-coordinate realization.

Relevant 2026 progress remains strictly narrower than B19:

- Muratov and Novaga, [BCC optimality for the three-dimensional Coulomb lattice energy](https://arxiv.org/abs/2610.29732), prove BCC optimality among Bravais lattices of fixed covolume. This does not compare with non-lattice configurations or prove quantum ground-state order.
- Csirik, [Equality of the Jellium and the Uniform Electron Gas Energies](https://arxiv.org/abs/2610.20910), proves equality of two energy definitions, not a statement about ground-state structure.
- The public [Csirik jellium Lean repository](https://github.com/xyzw/jellium_ueg) contains generic lattice-cell and energy-scaling formalizations. The targeted search did not find the same BCC/FCC parity-lattice theorem package there.

Targeted searches of the Open Quantum Problems repository, this repository, the Csirik repository, and exact theorem identifiers found no equivalent public Lean artifact. This supports only a **provisional, scope-specific Lean-priority claim**, not a proof of global absence.

## Verification

- `lean/B19_Wigner_Jellium_BCC.lean` — supplied Lean source, preserved as received.
- `verify_B19_wigner_jellium.py` — finite and randomized smoke checks only; these are supplementary and are not proofs.
- `lean/lakefile.toml`, `lean/lean-toolchain` — reproducible standalone Lean project metadata.
- [CI workflow](../../.github/workflows/b19-lattice-arithmetic-lean.yml) — build and axiom audit; successful main-branch CI publishes the versioned release.

## Attribution

This is an AI-assisted, scoped formalization of standard lattice arithmetic and selected scalar identities. Mathematical priority is not claimed. Official B19 remains open.
