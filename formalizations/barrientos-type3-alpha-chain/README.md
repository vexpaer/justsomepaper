# Type III chains of complete bipartite blocks: Lean 4 formalization

**Mathematical priority: prior result. Lean priority: provisional candidate (2026-12-08).**

This package independently formalizes the alpha-labelability of chains of arbitrary complete bipartite blocks. The existence theorem is due to Christian Barrientos, *Graceful labelings of chain and corona graphs*, Bulletin of the Institute of Combinatorics and its Applications 34 (2002), 17–26, as explicitly reported in [Gallian's Dynamic Survey of Graph Labeling (2023)](https://www.combinatorics.org/files/Surveys/ds6/ds6v26-2023.pdf#page=54). It covers Problem 3.1 posed in [Suparta–Wardhana–Dewi (2026)](https://doi.org/10.61091/cn238-03). We make no claim to the first mathematical solution. Priority of the explicit formula itself remains unestablished. The subdivided 7-vertex star obstruction is also classical (Rosa, 1967).

## Scope

- Quotient graph built from complete bipartite blocks and arbitrary left/right attachment transitions with distinct internal terminals; explicit labeling, injectivity, boundary separation, edge-weight bijection and simplicity.
- Type I and general Type II specializations; non-alpha-labelability of the subdivided star S(2,2,2).
- Main theorem: `Type3AlphaChain.round83_master_theorem`. Source ZIP is byte-identical to the supplied artifact (Git blob SHA d1605c112820ac296c787b4b9f4a640e9f29ba44).
- Supplied report: Lean 4.36.0, 14/14 build tasks, zero sorry, standard axioms only; 1,452 lines, 70 lemmas/theorems. Independent collection CI replays the build and audits main theorems. No equivalent Lean proof was located by searches for Type3AlphaChain, Barrientos, alpha-labeling, and graceful graph formalization; global priority is provisional.

## Reproduce

```sh
unzip type3_alpha_chain_lean.zip -d lean-build
cd lean-build
lake build
cd ..
python3 verify_type3_alpha.py
```

The formalization and independent Python checker are by Ximing Wang with AI assistance.
