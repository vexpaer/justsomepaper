# PO4 — Partial bounds for anticommuting and intersecting quantum batteries

**Status: Improved / partial result. Official PO4 remains open.**

This project records restricted-class advances for [Open Quantum Problem PO4](https://openquantumproblems.com/np/PO4). It does not resolve the unrestricted asymptotic exponent over arbitrary non-intersecting support hypergraphs.

## Mathematical results

- **Pairwise-anticommuting batteries:** a norm ceiling
  \[
  \|H_B\|\leq \frac{k_B}{2\sqrt{k_B-1}}g_B,
  \]
  matching Mathew's K_M lower construction to leading constant 1.
- **Intersecting support hypergraphs:** a Nesterov-pi/2 argument gives an O(sqrt(k_B)) upper bound for one-site chargers, without assuming anticommutation.
- **Block-disjoint unions:** pairwise-anticommuting blocks can be treated as commuting super-sites, giving a bound independent of the number of blocks.
- **General noncommuting batteries:** F(k_B) <= 2(k_B-1+1/k_B), using the weighted uniform-hypergraph theorem of Füredi–Kahn–Seymour (1993) and private-vertex padding for supports of rank at most k_B.
- **Ancilla-free one-site chargers:** ||[H_B,H_C]|| <= 2 g_B ||H_C||, independently of k_B.

## Prior work and corrections

- Mathew, [arXiv:2609.06104v1](https://arxiv.org/abs/2609.06104v1), already gives the K_M lower construction and the commuting-battery constant-2 bound. The Riesz interpolation argument in Section 3 is an alternative derivation, not a new constant.
- The weighted uniform-hypergraph input is Füredi–Kahn–Seymour (1993), [DOI 10.1007/BF01303202](https://doi.org/10.1007/BF01303202), not Füredi (1981) alone. The manuscript includes the private-vertex padding argument that extends the uniform theorem to rank at most k_B.
- The general PO4 question remains open; this entry is an Improved / partial advance.

## Formalization and verification scope

- PO4_Battery_Locality.lean: 11 theorem declarations in standalone Lean 4.36.0. It formalizes selected scalar inequalities and a finite K4 support/Pauli-parity certificate. It does not formalize the operator-norm arguments, Nesterov's SDP theorem, the Riesz interpolation formula, the FKS matching-polytope theorem, or the proof bridges to the main commutator statements.
- AxiomAudit.lean: audits all 11 declarations.
- verify_PO4_battery_locality.py: four finite/numerical spot-check suites; these are not proofs of the general results.
- The GitHub Actions workflow replays Lean and the finite checks, then publishes the source release after CI succeeds.

See PROOF_AUDIT.md, PRIORITY.md, and REFERENCES.md for the theorem-by-theorem scope and priority assessment.
