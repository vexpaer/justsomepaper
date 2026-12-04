# A10 — Quantum search-to-decision (scoped Lean-only formalization)

**Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first formalization of the exact arbitrary-commutative-ring prefix-weight-tree and cleared-denominator telescoping package.**

## Official problem status

The [Open Quantum Problems A10 entry](https://openquantumproblems.com/p/A10) is listed **Sharp · Open**. It asks whether a polynomial-time quantum algorithm making polynomially many coherent queries to a QMA-complete decision oracle can prepare an accepting witness for every YES instance, with bounded overall failure probability and inverse-polynomial accuracy.

This repository entry is **not a solution or disproof of A10**. It does not formalize a QMA verifier, a promise problem, coherent oracle access, an acceptance gap, or a quantum witness-synthesis algorithm.

## Prior mathematics and attribution

- Theorem 1 is classical prefix-fixing self-reduction: a decision oracle for whether a prefix has an accepting extension lets the algorithm fix the lexicographically least witness one bit at a time.
- Theorem 2 is ordinary dyadic binary search for a monotone threshold predicate.
- The prefix-probability / conditional-probability construction is part of the state-synthesis framework in [Aaronson (2016)](https://arxiv.org/abs/1607.05256).
- The QMA search-to-decision landscape is already established in [Irani, Natarajan, Nirkhe, Rao & Yuen, CCC 2022](https://doi.org/10.4230/LIPIcs.CCC.2022.5): a one-query PP upper bound for inverse-polynomial witness synthesis and a quantum-oracle obstruction for QMA decision.
- [Weggemans (2024)](https://arxiv.org/abs/2408.03986) already gives a QMA-oracle method for approximating local reduced density matrices of near-optimal QMA witnesses.
- The Bell-pair example (equal computational-basis probabilities and one-qubit marginals, but zero inner product) is a standard quantum-information example. It is not claimed as a new mathematical result.

## Formalized scope

The standalone Lean 4.36.0 source uses only Lean's core library and a self-contained algebraic interface.

1. **Classical prefix self-reduction:** exact extension-oracle characterization, soundness, lexicographic minimality, uniqueness when the accepting witness is unique, and exact query count.
2. **Dyadic threshold search:** exact recovery of an integer threshold in a range of size (2^k) using (k) oracle queries.
3. **Prefix-weight trees over a custom commutative-ring interface:** additivity, scaling, sum over leaves, and the cleared-denominator product telescoping identity `treeWeight_telescope`.
4. **Star-ring phase invariance:** squared-norm and prefix-tree invariance under multiplication by a unit-modulus scalar.
5. **Finite-dimensional algebraic symmetry and Bell-vector certificates:** eigenspace closure, unitary-symmetry identities, matching basis weights / unnormalized partial traces, and concrete certificates.

The accompanying audit reports 72 theorem declarations, 0 `sorry`, 0 warnings, 0 custom axioms and 0 `native_decide`; 20 top-level declarations are listed in `#print axioms` checks. Per the supplied verification report, the Lean 4.36.0 build passed. The independent Python verifier was also executed in this review and all four verification groups passed.

## Priority assessment

- **Mathematical first: ❌.** The classical self-reduction, binary search, state-synthesis prefix probabilities, and Bell-pair marginal facts have prior mathematical treatments. The arbitrary-ring telescoping identity is an elementary algebraic packaging of the recursive weight definition, not a new QMA result.
- **Lean first: 🟡 provisional.** Targeted public GitHub code searches for `A10_QMA_Search_To_Decision`, `treeWeight_telescope`, and `bell_ground_states` found no exact matching artifact. The priority claim is restricted to the precise arbitrary-commutative-ring prefix-tree / cleared-denominator identity package.
- Related Lean quantum-information projects already exist: [QHilbert](https://github.com/jam-khan/QHilbert), [QICLean](https://github.com/LionSR/QICLean), and [lean-quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum). They formalize related quantum-state, operator, density-matrix, tensor-product and partial-trace infrastructure. This entry does not claim first-ever Lean quantum-information or Bell-state formalization.

## Scope corrections

The original draft's universal Bell-space wording is broader than its Lean theorem statements:

- `rdmA` computes the **unnormalized** partial trace `Tr_B(|v⟩⟨v|)`. For the unnormalized vectors `(1,0,0,±1)` it equals `I₂`; the reduced density matrix of the normalized Bell state over `ℂ` is `I₂/2`.
- The two vectors have zero inner product over every `StarCRing`. In characteristic two they coincide, so they are not distinct orthogonal states.
- Over `ℤ`, the two vectors generate an index-two sublattice of the kernel of `diag(0,1,1,0)`; they span the full kernel only when `2` is a unit.
- `bell_ground_states` proves that both vectors lie in the kernel. It does not prove that they span the full kernel.

The repository copy corrects the affected Lean docstrings. The original Drive manuscript is preserved unchanged and linked below. The finite Python checks are supplementary examples; the universal algebraic statements are the Lean portion.

## Reproduction

```bash
cd lean
lake build
lake env lean A10_QMA_Search_To_Decision.lean
cd ..
python3 verify_A10_qma_search_to_decision.py
```

CI and automatic release: [A10 Lean build, axiom audit and release](https://github.com/vexpaer/justsomepaper/actions/workflows/a10-qma-search-to-decision-lean.yml).

## Original source artifacts

- [Original Drive folder](https://drive.google.com/drive/folders/1Ai0LeKJ6XSYsyBYhvVWHoVlK8KdmLGRi)
- [Original manuscript Google Doc](https://docs.google.com/document/d/1MMQrBrsQoXdTw2xMgBrpu1JXzZZ3ITgTTKOou0lAL1s/edit)
- [Original Lean Google Doc](https://docs.google.com/document/d/10bK9uEUwceVgrOHsPUOkAUxwQ88OtWk0WgzFytxeSsg/edit)
- [Independent Python verifier in Drive](https://drive.google.com/file/d/1Go_Lmnmr3q5MPo_6S7iMZ9mXesyP41et/view)
