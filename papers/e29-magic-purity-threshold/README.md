# Uniform Improvements on the Multiqubit Magic Purity Threshold via Eigenvalue Pauli Compression

**Author:** Ximing Wang.

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)  
**Date:** 29 November 2026

This package contains a mathematical proof, a Lean 4 formalization of an abstract coupled recurrence, and a reproducible verification script for a uniform-constant improvement related to [Open Quantum Problem E29](https://openquantumproblems.com/p/E29) (Purity threshold for multiqubit magic).

**This is not a solution of official E29.** The official exact threshold conjecture \(p^*(n)=1/(d-1/2)\) remains open. As of 29 November 2026, the official catalog still marks E29 as Improved (reviewedAt 2026-11-16). The result published here is a uniform improvement of the Liu–Liu constant \(a^*\), not a determination of the exact threshold.

Paper title in the manuscript: *Coupled Eigenvalue Pauli-Compression Bounds on the Multiqubit Magic Purity Threshold*. The display title above is the collection listing title.

## Main results

From the exact two-qubit data \(Q_4=2\) and \(L_4=(1+\sqrt{3})/2\), a coupled recursion with a new eigenvalue Pauli-compression inequality and a capped third-moment bound yields, for all \(n\ge 2\),

- \(Q_{2^n}<2.063479\), hence a new uniform constant \(a_{\mathrm{new}}=1024000000/2113001723>0.484618\), improving on Liu & Liu's \(a^*\approx 0.458327\);
- \(Q_8\le 2.014999\);
- \(L_{2^n}\le 1446855291/1024000000<1.412945<\sqrt{2}\).

A weaker theorem using only \(Q_4=2\) gives \(a_*^{(0)}>0.471419\). An exact conversion \(Q_d\le U\implies \operatorname{Tr}(\rho^2)\le 1/(d-1/U)\) is also proved.

Table 1 of the manuscript records a further numerical sharpening \(Q_8\le 2.008199\), \(Q_\infty\le 2.057802\). Those figures are numerical only and are **not** part of the proved Theorem A bounds above.

## Priority and prior work

A first-publication review by ChatGPT ([conversation](https://chatgpt.com/c/6b0c0403-7918-83e9-890a-53d8a481414d), 29 November 2026) treated the unified-constant improvement as a first-publication candidate: no earlier public proof of \(a_*>0.484618\), or of the new eigenvalue Pauli-compression and capped third-moment inequalities, was found on the official E29 page, in GitHub issues or pull requests of [jpbruneton/open_quantum_problems](https://github.com/jpbruneton/open_quantum_problems) (open issues at review time were #36 A42, #35 A37, #34 O13, #33 M18; no E29 issue or PR was present), in `docs/reviews`, on arXiv (Liu & Liu still v3 as of 29 November 2026), Formal Conjectures, Zenodo, GitHub, X, or MathDB. The Google Drive source folder was not publicly shared at review time, so formal public first-publication is completed by this justsomepaper release. The priority assessment remains provisional and is limited to the uniform-constant improvement. It is **not** a claim that official E29 has been solved.

The following results are **not** claimed as new and are credited to prior work:

- \(Q_4=2\), Reichardt (2009); also Zurel and Davis.
- \(L_4=(1+\sqrt{3})/2\) and \(Q_4=2\), Zurel and Davis, [arXiv:2602.22336](https://arxiv.org/abs/2602.22336).
- The second-moment recursion and the previous uniform constant \(a^*\approx 0.458327\), Liu and Liu, [arXiv:2609.03944v3](https://arxiv.org/abs/2609.03944) (5 November 2026).
- The Triangle Criterion upper bound \(p^*\le 1/(d-1/2)\), Liu, Haug, Ye, Liu, and Roth, *PRX Quantum* **7**, 033016 (2026), [arXiv:2512.16777](https://arxiv.org/abs/2512.16777).

## Lean verification scope

**This is not a complete Lean first formalization of the actual theorem, and it must not be advertised as a fully Lean-verified E29 result or as Solved E29.**

The 12 named main declarations, the rational certificates, and the tail induction are formalized in source. No `sorry`, `admit`, or custom `axiom` was found in the Lean sources. Independent `#print axioms` audit of those 12 declarations is performed by the repository CI; the original package's `lake build` was not independently rerun before this publication.

`CoupledSystem` is an abstract interface. The fields `pauli_comp_L` and `pauli_comp_Q` are structure assumptions, not derived theorems. There is no Lean construction connecting the actual stabilizer-positive witness sets \(\Lambda_n\) to `CoupledSystem`. The machine-checked recurrence theorems therefore apply to any object satisfying those interface hypotheses; they do not, by themselves, establish the bounds for the physical family \(\Lambda_n\).

The audited declarations are:

| Lean name | Scope |
| --- | --- |
| `E29MagicPurity.PauliCompression.eigenvalue_pauli_compression` | Maximum-eigenvalue Pauli-compression inequality |
| `E29MagicPurity.PauliCompression.min_eigenvalue_pauli_compression` | Minimum-eigenvalue Pauli-compression inequality |
| `E29MagicPurity.PauliCompression.second_moment_pauli_compression` | Second-moment Pauli-compression inequality |
| `E29MagicPurity.PauliCompression.embedded_witness_tightness` | Tightness on an embedded one-qubit witness |
| `E29MagicPurity.SpectralBounds.second_moment_lower_bound` | Second-moment lower bound used in the recursion |
| `E29MagicPurity.SpectralBounds.max_eigenvalue_from_q4` | Two-qubit max-eigenvalue bound from \(Q_4=2\) |
| `E29MagicPurity.SpectralBounds.capped_third_moment_bound` | Capped third-moment inequality |
| `E29MagicPurity.SpectralBounds.step_L_cert` | One-step rational certificate for the \(L\) bound |
| `E29MagicPurity.SpectralBounds.step_Q_cert` | One-step rational certificate for the \(Q\) bound |
| `E29MagicPurity.CoupledRecursion.uniform_bound_exact_2q` | Theorem A: uniform bounds from exact two-qubit data |
| `E29MagicPurity.CoupledRecursion.uniform_bound_from_q4_only` | Theorem B: weaker uniform bounds from \(Q_4=2\) alone |
| `E29MagicPurity.CoupledRecursion.purity_threshold_conversion` | Theorem C: conversion from a \(Q_d\) bound to a purity threshold |

## Script caveats

`verify_e29.py` checks embedded-witness tightness and verifies the coupled rational certificates for \(n=3,\ldots,14\) and the analytic tail for \(n\ge 15\) using exact `fractions.Fraction` arithmetic. Two limitations should be kept in mind:

- `verify_embedded_tightness()` uses NumPy floating-point comparisons with a \(10^{-12}\) tolerance; it is not an exact rational check.
- The module docstring mentions empirical tests on random and extremal two- and three-qubit witnesses in \(\Lambda_n\). Those tests are not implemented in the script.

## Contents

- `e29_magic_purity_threshold.pdf` / `.tex` — original manuscript (PDF 340658 bytes).
- `E29MagicPurity.lean` and `E29MagicPurity/*.lean` — Lean 4 formalization (`PauliCompression.lean`, `SpectralBounds.lean`, `CoupledRecursion.lean`).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Lean 4.33.1 / Mathlib project configuration. The Drive tarball already pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` in `lake-manifest.json`. The short revision `rev = "0df444a360ea"` was also added to `lakefile.toml` at publication time so that `lake update` in CI cannot float away from that commit.
- `verify_e29.py` — independent Python checks, with the caveats above.

Source Drive folder (archived after publication): [e29-magic-purity-threshold](https://drive.google.com/drive/folders/1AolOEHaenMQ8WR8CtoOnQTXbjbwaXfPq).

## Reproduction

### Lean 4

```bash
lake update
lake exe cache get
lake build E29MagicPurity
```

The GitHub Actions workflow [e29-magic-purity-threshold-lean.yml](../../.github/workflows/e29-magic-purity-threshold-lean.yml) reruns the build, rejects `sorry` / `admit` / custom axioms in the sources, and audits `#print axioms` for the 12 named theorems above. Allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`.

### Python

```bash
python3 verify_e29.py
```

## Release

- [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/e29-magic-purity-threshold-v1.0.0)
