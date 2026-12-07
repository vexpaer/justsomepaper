# Lean formalization scope audit — MO 516263

## Classification

**Partial formalization, not an end-to-end proof of the paper's main theorem.**

The submitted README describes the archive as a 100% formalization and names a master theorem MO516263_complete_resolution. Source inspection shows that the master theorem's actual type is a conjunction of supporting statements, not the main isospectrality theorem.

## What the archive does formalize

- Finite-group operations and selected order-profile / commutator facts for the order-16 pair.
- Power and non-abelian calculations for the odd-prime Heisenberg multiplication.
- One concrete AGL_1(Z/8Z) Gassmann triple.
- The abstract barycentric-join simplex representation and three-step separation / strict-chain uniqueness lemmas.
- Hodge operators on an abstract finite chain-complex record.
- Pullback intertwining for a regular covering supplied as abstract data.
- A conditional similarity constructor whose required module maps and intertwining properties are assumptions.
- Coset-section and cocycle boundary / loop-evaluation calculations.
- Two finite arithmetic identities used as test examples.

## Missing formal bridges

The supplied Lean project does not prove:

1. The general regular-representation criterion that equal element-order profiles give Gassmann triples, together with its application to the order-16 and all odd-prime families.
2. The rational permutation-module isomorphism \(\mathbb Q[G/H_1]\cong\mathbb Q[G/H_2]\) and the induced isomorphism of invariant chain spaces.
3. The construction of \(K_H=\operatorname{Sd}(G*G*G)/H\) as a simplicial quotient and the verification that its projection is the required regular simplicial covering.
4. The topological statement \(\pi_1(K_H)\cong H\) and the consequent identification \(H_1(K_H;\mathbb Z)\cong H^{\mathrm{ab}}\).
5. The application of the conditional Hodge-similarity lemma to the concrete quotient complexes.
6. The general \(\mathbb Q\)-acyclic torsion-order rigidity theorem from boundary matrices; the Lean code checks finite numerical identities, not the matrix-tree derivation.

The cocycle lemmas do not define a simplicial homology group in Lean, and the abstract sunada_hodge_similarity function takes the crucial intertwining maps as inputs.

## Verification interpretation

The submitted source README reports lake build 14/14 passing. That is a valid compilation claim for the declarations in the archive. It does not establish that the main theorem has been formalized. The Python verifier passes five finite suites, which are useful reproducibility checks but do not prove the all-prime construction.

The repository retains the supplied Lean archive and records its actual coverage here. The corrected TeX and project README avoid describing the Lean project as a complete formalization.
