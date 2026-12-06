# Unconditional Linear-Edge Perfectly Pebblable Graphs

**Author:** Ximing Wang.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24648755.svg)](https://doi.org/10.5281/zenodo.24648755)

**Author:** Ximing Wang (`Ximing Wang`)  
**Date:** November 28, 2026  
**Priority status:** Provisional

## Main results

This paper proves an unconditional existence theorem for finite perfectly pebblable graphs with a linear number of edges. In particular, it establishes the following results.

1. **Unconditional universal-hub path-cover criterion (Theorem 1.1).** A sufficient central-path-cover condition for a hub graph `K₁ ∨ H` implies perfect pebblability without assuming the Almost Stacked Hypothesis (ASH).
2. **A new sparse family (Theorem 1.2).** For every `k ≥ 5`, the cone over the square of a cycle,
   `K₁ ∨ Cₖ²`, is perfectly pebblable, with
   `|V| = k + 1` and `|E| = 3k = 3(|V| − 1)`.
3. **Unconditional block-wheel result (Theorem 1.3).** The block-wheel family `Wₖ` is perfectly pebblable for every `k ≥ 3`, with
   `|V(Wₖ)| = 5(k + 1)` and `|E(Wₖ)| = 60k + 10`, without ASH.

The main existence claim is therefore witnessed by graphs satisfying
`|E(G)| = 3|V(G)| − 3` for arbitrarily large `|V(G)|`.

## Files

- `sparse_perfect_pebbling.pdf` — original manuscript PDF.
- `sparse_perfect_pebbling.tex` — original LaTeX source.
- `SparsePerfectPebbling.lean` — original Lean 4 formalization.
- `source/README.md` — README included in the original source archive.
- `original/sparse-perfect-pebbling-lean.zip` — byte-for-byte original uploaded ZIP.

## Verification

The supplied source declares Lean 4.33.1 and Mathlib and lists ten main theorems:

- `allOnes_not_stackable`
- `clearable_imp_stackable`
- `triangle_stack_clearable`
- `universal_hub_perfectly_pebblable`
- `coneCycleSq_card`
- `coneCycleSq_edge_card`
- `coneCycleSq_perfectly_pebblable`
- `blockWheel_card`
- `blockWheel_edge_card`
- `blockWheel_perfectly_pebblable`

### Standalone reproduction

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From this directory (or the extracted standalone ZIP), run:

```bash
lake exe cache get
bash verify.sh
```

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, with transitive dependency revisions in `lake-manifest.json`, inherited from the previously successful Formal Conjectures checkpoint. Keep the lockfile unchanged; `lake update` is not needed. The script builds the original proof, runs `Audit.lean`, writes `lean-axioms.txt`, and rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound` for all ten declarations. The repository [Lean CI](../../.github/workflows/sparse-perfect-pebbling-lean.yml) runs this exact standalone procedure.

The original uploaded archive remains preserved unchanged in `original/`. The v1.0.1 reproducibility patch adds project files, a lockfile, and audit instructions; it does not alter the manuscript or mathematical proof.

## Prior work and priority

The priority claims in this release are **provisional** and are limited to the unconditional results listed below. The following prior results are explicitly acknowledged and are not claimed as new.

### Results not claimed as first

- The notion of perfectly pebblable graphs and the foundational stacking/clearing framework are due to Csernák and Soukup.
- The perfectly pebblable result for complete graphs is prior work.
- The existence of sparse perfectly pebblable graph families under ASH is prior work, including the different sparse family in Theorem 6.11 of their 2026 paper.
- The block-wheel family `Wₖ` was already proved perfectly pebblable **under ASH** in Theorem 6.13 of their 2026 paper. This work does not claim to be the first discovery that block wheels are perfectly pebblable.
- Path-cover methods and an ASH-dependent sufficient path-cover criterion were already developed by Csernák and Soukup, notably Theorem 6.9 of their 2026 paper.

### Provisional priority claims

The provisional claims concern:

1. The unconditional existence of arbitrarily large perfectly pebblable graphs with `|E(G)| = O(|V(G)|)`, with the explicit bound `|E(G)| = 3|V(G)| − 3`.
2. The unconditional perfect pebblability of the new family `K₁ ∨ Cₖ²` for `k ≥ 5`, together with its corresponding Lean 4 formalization.
3. The unconditional form of the universal-hub central path-cover criterion (Theorem 1.1), together with its Lean 4 formalization. The path-cover technique itself and the earlier ASH-dependent criterion are credited, not claimed as new.
4. The unconditional perfect pebblability of `Wₖ` and its Lean 4 formalization. Only removal of the ASH assumption is claimed as provisional; the ASH-conditional theorem is prior work.

The search conducted for this work did not identify an earlier proof or Lean 4 formalization of these unconditional statements. “Provisional” records this limited priority assessment and is not a claim of certified global priority.

### References

1. Tamás Csernák and Lajos Soukup, “Stacking and clearing in graph pebbling,” 2026. [arXiv:2604.22341](https://arxiv.org/abs/2604.22341).
2. Tamás Csernák and Lajos Soukup, “The Almost Stacked Hypothesis: A Conjectural Analogue of Sjöstrand's Cover Pebbling Theorem,” 2026. [arXiv:2610.09650](https://arxiv.org/abs/2610.09650). In particular, Theorems 6.9, 6.11, and 6.13 are relevant prior results.

## Release

- [GitHub Release: sparse-perfect-pebbling-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sparse-perfect-pebbling-v1.0.0)
- Release assets: manuscript PDF, TeX source, and a ZIP containing the Lean source.

## Citation

Wang, Ximing (2026). *Unconditional Linear-Edge Perfectly Pebblable Graphs* (Version 1.0.1) [Preprint]. Zenodo. [10.5281/zenodo.24648755](https://doi.org/10.5281/zenodo.24648755) ([record 24648755](https://zenodo.org/records/24648755)). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.
