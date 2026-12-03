# Palomar package: TxGraffiti Conjecture 1

A self-contained Lake project (Lean `v4.35.0`, Mathlib `v4.35.0`, no formal-conjectures
dependency) in the layout required by the [Palomar registry](https://palomar-registry.org/):

- `Challenge.lean` — the statement to audit (Mathlib-only imports). The definitions of the
  annihilation number and the Havel–Hakimi residue and the statement are copied from
  google-deepmind/formal-conjectures at `8cabe3a7dd21e0bbe41cf19121fb55b36541e15c`; see its
  module docstring for the exact (cosmetic) differences.
- `Solution.lean` — re-exports `TxGraffitiConjecture1.tx_graffiti_conjecture_1` from
  `TxGraffitiConjecture1/Proof.lean`, which is the same proof as `../TxGraffitiConjecture1/Proof.lean`
  (only the imports and module docstring differ), over the same definitions copied in
  `TxGraffitiConjecture1/Defs.lean`.
- `comparator.json` — compares `TxGraffitiConjecture1.tx_graffiti_conjecture_1`, permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`.

Palomar is needed because Palomar requires Lean ≥ v4.35.0-rc2 and a Challenge that imports only
Mathlib, while formal-conjectures itself is still on Lean v4.33.1. The project at the repository root
checks the proof against the unmodified upstream statement on v4.33.1.

```bash
lake exe cache get
lake build
```

The mathematical proof follows C. Gupta, [arXiv:2606.29553](https://arxiv.org/abs/2606.29553),
Theorem 3.1. See the [source archive and migration notes](https://github.com/vexpaer/justsomepaper/tree/6df23342c82bdd951b7aac47bfe9c5fc50e897bf/formalizations/txgraffiti-conjecture-1). This branch isolates the public Apache-2.0 Palomar proof from unrelated, differently licensed projects without modifying the research branch.
