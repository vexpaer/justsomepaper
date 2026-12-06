# Open Quantum Problem O13: Complete Proof and Lean 4 Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24648757.svg)](https://doi.org/10.5281/zenodo.24648757)

This package contains a complete, self-contained mathematical proof, a machine-checked Lean 4 formalization (zero `sorry`), and a reproducible numerical check for [Open Quantum Problem O13](https://openquantumproblems.com/p/O13): entanglement depth forced by fast complete battery charging.

The official catalog marks O13 as Claimed solved ([maintainer review, 30 November 2026](https://github.com/jpbruneton/open_quantum_problems/issues/34#issuecomment-7277735049)); the official Lean verified badge awaits an independent rebuild. Shi, Gan, Zhang, Wang, and Yang ([arXiv:2503.02667](https://arxiv.org/abs/2503.02667), 4 March 2025) posed the conjecture Ent[U] ≥ ⌈N η²⌉ and proved three special cases. Sun, Lu, and Jin ([arXiv:2605.16935v1](https://arxiv.org/abs/2605.16935), 16 May 2026) announced the exact staircase frontier and a balanced cluster-flip sharpness construction, but deferred the fixed-partition lemma and the cyclic-subspace Margolus–Levitin branch bound to Supplemental Material that is not part of the public arXiv posting. The fixed-partition reduction and variance-based bound were also independently established in an [earlier report by Chain.Ren](https://github.com/Asakitan/partial-quantum-battery-depth-frontiers/blob/proof-v1.0.1/PROOF.md). This package supplies independently developed, fully explicit public proofs of those steps, and formalizes the resulting global and cyclic-subspace bounds together with their sharpness construction. It is not a first announcement of the exact frontier or of the cluster-flip construction.

Author: Ximing Wang, Ximing Wang@gmail.com. Date: 28 November 2026.

## Contents

- `O13_Battery_Entanglement_Depth.pdf` / `.tex` — English manuscript.
- `O13Battery.lean` and `O13Battery/*.lean` — Lean 4 formalization:
  - `QSL.lean`: `cos_ge_margolus_levitin`, `margolus_levitin_discrete`, `mandelstam_tamm_discrete`
  - `ExpPoly.lean`: exponential-sum uniqueness lemmas
  - `FixedPartition.lean`: `isProductAcross_of_swap_minor`, `fixed_partition_and_lowest_product`
  - `SpectralFactorization.lean`: `spectral_product_factorization`
  - `MainTheorem.lean`: `unitaryEvolution_hasDerivAt`, `o13_cyclic_frontier`, `o13_global_conjecture`
  - `Sharpness.lean`: `o13_sharpness_cluster_flip`
- `lakefile.toml`, `lean-toolchain` — Lean 4.33.1 / Mathlib (`0df444a360ea`) project configuration.
- `verify_o13.py` — Independent Python matrix-exponential checks for all N = 1…6 and 1 ≤ k ≤ N.

## Reproduction

### Lean 4

```bash
lake exe cache get
lake build O13Battery
```

The submitter reports that this builds with Lean 4.33.1, Lake 5.0.0, and Mathlib `0df444a360ea`, with 0 errors, 0 warnings, 0 `sorry`, and `#print axioms` equal to `[propext, Classical.choice, Quot.sound]` on the main theorems. The GitHub Actions workflow in this repository reruns the build and axiom audit.

### Python

```bash
python3 verify_o13.py
```

## Citation

Wang, Ximing (2026). *Complete Proof and Lean 4 Formalization of the Entanglement-Depth Speed Frontier for Complete Quantum Battery Charging (Open Quantum Problem O13)* (Version 1.0.0) [Preprint]. Zenodo. [10.5281/zenodo.24648757](https://doi.org/10.5281/zenodo.24648757) ([record 24648757](https://zenodo.org/records/24648757)). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.
