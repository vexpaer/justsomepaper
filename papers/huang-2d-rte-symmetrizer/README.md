# Huang 2026 — 2D radiative-transfer closure symmetrizers (Round 41 v3)

Author: Ximing Wang, with AI assistance.

**Priority: provisional, scoped to the explicit non-block-diagonal symmetrizer counterexample.** Original source: [Huang, arXiv:2604.20143v1, §3](https://arxiv.org/html/2604.20143v1#S3). The source independently learns the last-row blocks; its Theorem 3.1 claims an iff although its proof restricts the symmetrizer to diag(I,...,I,H).

- [Supplied manuscript (uncorrected v3)](round41_2d_rte_closure.pdf)
- [Complete supplied source archive (Lean, TeX, Python, PDF)](round41_2d_rte_closure_lean.zip)
- [Priority and scope audit, including corrections](PRIORITY.md)
- [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/huang-2d-rte-symmetrizer-lean.yml)

The N=2 constant matrix witness has nonzero G0=K0=c, an SPD non-block-diagonal symmetrizer, and symmetric products in both directions. It refutes general necessity in Huang's independently parametrized matrix model. It is not an established counterexample for a common-integrable-gradient closure or a complete rotational/realizability classification.

Gemini reports Lean 4.36.0, 20/20 targets, 3,410 lines, 166 declarations, no sorry/warnings and core axioms only. We accept the reported build and preserve the exact supplied source. The checked declarations establish the algebraic matrix witness and blockwise lemmas; the manuscript's broader analytic claims and inconsistencies are not marked end-to-end verified. CI unpacks the source archive and runs lake build; release is gated on CI.

```sh
unzip round41_2d_rte_closure_lean.zip
cd round41_2d_rte_closure
lake build
python3 verify_2d_rte_closure.py
```
