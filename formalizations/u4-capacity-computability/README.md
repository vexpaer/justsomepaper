# U4 — Computability of Memoryless Quantum Capacity (scoped Lean formalization)

**Repository classification:** Lean-only formalization  
**Mathematical priority:** ❌ Not first  
**Lean priority:** 🟡 Provisional, restricted to this integrated abstract package  
**Official problem:** [Open Quantum Problems U4](https://openquantumproblems.com/p/U4) — remains open  
**CI:** [Lean build, axiom audit and Python verification passed](https://github.com/vexpaer/justsomepaper/actions/runs/47553932106)  
**Release:** [u4-capacity-computability-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/u4-capacity-computability-v1.0.0)

## Scope

This project preserves and formalizes the supplied U4 structural package:

1. Fekete-style superadditivity scaling and division–remainder inequalities.
2. Exact midpoint-bracket and effective-modulus arithmetic.
3. A delayed integer-valued superadditive sequence that vanishes through any chosen finite horizon and becomes positive later.
4. Additive single-letter collapse and a strict-superadditivity rate comparison.
5. Promise-gap separation and three finite arithmetic certificates.

The supplied Lean source contains 16 theorems, uses only Lean's core `Init` library, and reports Lean 4.36.0, zero `sorry`, zero warnings, zero `native_decide`, and no custom axioms. The accompanying Python verifier was executed during intake; all four verification groups passed.

## Priority and limitations

The mathematical statements are not claimed as first proofs. Fekete's lemma is classical. Cubitt et al. (2015) already prove the channel-level unbounded-blocklength phenomenon: [Nature Communications 6, 6739](https://doi.org/10.1038/ncomms7739). Bhattacharyya–Mehta–Zhao (2026) already establish the cited circuit-encoded promise-gap hardness result: [arXiv:2601.22471](https://arxiv.org/abs/2601.22471).

The delayed-sequence construction is an abstract result about integer-valued superadditive sequences. It is not shown to arise from coherent-information sequences of quantum channels. The formalization contains no quantum-channel type, Choi matrix, coherent information, channel-capacity definition, approximation algorithm, or computability/uncomputability theorem for Q(N). In particular, it does not resolve U4.

The provisional Lean-priority claim is limited to this integrated exact package. Targeted public GitHub searches for `no_uniform_blocklength_detector`, `delayedSeq`, and `effective_modulus_bracket` found no exact match. Mathlib's existing [Fekete lemma formalization](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Subadditive.html) is prior work and is explicitly credited.

## Build and verification

From this directory:

```bash
cd lean
lake build
lake env lean U4_Capacity_Computability.lean
cd ..
python3 verify_U4_capacity_computability.py
```

The Lean source ends with an axiom audit for all 16 top-level theorems. Repository CI checks the build, rejects `sorry`/`admit`/custom axiom declarations, audits the theorem axioms, runs the Python verifier, and publishes a versioned release after a successful push to `main`.

## Source preservation

- Original manuscript: [Google Doc](https://docs.google.com/document/d/1FpF7_LdRX2Z4VflqSJtfRDfUIuGwO2QwJ-yMzbiZJe8/edit)
- Original Lean source: [Google Doc](https://docs.google.com/document/d/1j4wYwIupqbihj4Ao2UoyynUG_nVTFSiEARFsEu3WuA4/edit)
- Original Python verifier: [Google Drive file](https://drive.google.com/file/d/1lfLMj-mkoFyf0n7uTLaNgUHZKcH31ZKE/view)
- Preserved manuscript copy: [paper/manuscript.md](paper/manuscript.md)
