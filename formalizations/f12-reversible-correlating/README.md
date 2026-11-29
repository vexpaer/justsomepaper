# F12 — Reversible correlating dynamics beyond quantum theory

**Author:** Ximing Wang (Vexpaer), with substantial generative-AI assistance. Original artifact dated 28 November 2026.

## Scope and prior work

The Lean project formalizes a four-state square-gadget obstruction to finite-dimensional quantum state-and-effect embedding and explicit reversible correlating maps on minimal composites, including identical non-classical local systems. The archived review found that the combination of [Al-Safi and Richens (2015)](https://arxiv.org/abs/1508.03491) and [Müller and Garner (2023)](https://arxiv.org/abs/2112.09719) already yields a counterexample under the literal scope of [Open Quantum Problem F12](https://openquantumproblems.com/p/F12). No mathematical priority is claimed. The catalogue's scope caveat remains relevant; official acceptance is not claimed.

No equivalent earlier complete Lean proof was identified in the archived review. Formalization priority is provisional. The three original Lean modules and root import file have been matched byte-for-byte against the Drive originals. The original verification script is retained. The original Lake file did not specify a Mathlib revision; this import pins Mathlib to v4.33.1 to match the supplied Lean toolchain. No independent successful build is claimed.

## Reproduce

With elan installed:

```sh
cd formalizations/f12-reversible-correlating
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

Audit checks the three main declarations: `no_quantum_embedding_of_square_gadget`, `f12_minimal_counterexample`, and `f12_symmetric_nonclassical_counterexample`. See [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/novel-formalizations-lean.yml). The exact mathematical scope is given by the statements in the source.

## Archived manuscript

- [Original PDF](paper/F12_Reversible_Correlating_Counterexample.pdf)
- [Original LaTeX source](paper/F12_Reversible_Correlating_Counterexample.tex)

These files are preserved byte-for-byte from the original Drive archive as historical research and proof-exposition artifacts. The manuscript predates the priority review; the attribution, priority assessment and verification scope in this README govern how this contribution should be described. No new mathematical priority or official problem resolution is claimed by preserving the manuscript.
