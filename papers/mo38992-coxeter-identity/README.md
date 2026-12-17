# MathOverflow 38992 — Coxeter-number identity on extended Dynkin diagrams

**Author:** Ximing Wang  
**Mathematical priority:** 🟡 provisional first conceptual proof  
**Lean priority:** ❌ not first  
**Status:** Research paper with a conditional Lean formalization of its algebraic core.

## Main result

Let R be an irreducible reduced crystallographic root system, D-hat its extended Dynkin diagram, and n_j and n_j^vee its marks and comarks. Delete a node k with n_k > 1, and let D_1,...,D_s be the resulting connected components with Coxeter numbers h_i.

The manuscript proves the stronger componentwise projection-norm identities:

- Long alpha_k: (sum over j in D_i of n_j)/(n_k h_i) = ||pi_i(-alpha_k)||^2 / ||alpha_k||^2.
- Short alpha_k: (sum over j in D_i of n_j^vee)/(n_k^vee h_i) = ||pi_i(-alpha_k^vee)||^2 / ||alpha_k^vee||^2.

Summing over the orthogonal components gives Jeff's original identity by Pythagoras.

## Proof outline

1. The affine Cartan null relation gives the component projections of -alpha_k (or -alpha_k^vee).
2. On each irreducible component, a Weyl-invariant symmetric bilinear form is scalar; a trace calculation identifies the scalar as h_i/2.
3. The condition n_k > 1 forces the relevant root-coroot pairings into {0,1}.
4. The componentwise identity follows, and Pythagoras gives the requested sum.

The manuscript also explains the 1 - 1/h(D) discrepancy when n_k=1, and clarifies that the current MathOverflow text lists n_1=3 correctly, while the displayed final label should be n_2=2 rather than n_1^vee=1.

## Priority audit

The [MathOverflow question](https://mathoverflow.net/questions/38992), asked 2010-09-16, still has no posted answer on the checked page. Targeted searches for the exact identity and its extended-Dynkin mark/comark formulation found no earlier conceptual proof. The mathematical priority assessment is therefore 🟡 provisional first; it is not a claim of certified worldwide priority.

A prior classification-coded Lean proof exists: [Left to Solve PR #200738](https://github.com/lefttosolve2/open-math-agents/pull/200738), merged 2026-12-06. It formalizes a finite Mark classification statement covering B/C/D/E/F/G cases. Left to Solve still lists the correspondence between that statement and the original root-system problem as awaiting review. Regardless, it is prior Lean work, so this project makes no Lean-first claim.

## Lean scope audit

The supplied mo38992_lean.zip contains six modules (907 Lean lines), with a supplied report of Lean 4.36.0 lake build 14/14, zero sorry, zero native_decide, zero warnings, and only standard axioms.

The general theorem MO38992.jeff_identity is conditional: it takes as hypotheses the affine decomposition, pairwise component orthogonality, Weyl-vector pairings, the root-sum pairing, the Schur scalar identity, and the {0,1}-pairing property. The package does not derive all these hypotheses from a formal definition of an arbitrary crystallographic root system. ConcreteVerification.lean checks selected aggregate rational identities by decide; it does not supply the missing general root-system instantiation. The Lean artifact is therefore a formalized algebraic core, not an end-to-end formalization of the mathematical proof.

## Reproduction

- Python: python3 verify_mo38992.py
- Lean: unzip -q mo38992_lean.zip && cd lean && lake build
- Repository CI additionally audits axioms, reruns Python, and builds the corrected PDF from the TeX source.

The exact-rational Python verifier passed all 31 listed root systems: A1-A7, B2-B8, C2-C8, D4-D8, G2, F4, E6, E7, and E8.

## Sources

- [Original MathOverflow question 38992](https://mathoverflow.net/questions/38992)
- [Left to Solve problem record](https://lefttosolve.com/p/mo-38992)
- [Prior Lean PR #200738](https://github.com/lefttosolve2/open-math-agents/pull/200738)