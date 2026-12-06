# Tanaka — Linear Arboricity of Graph Products

**Author:** Ximing Wang.

Source bundle for Yuina Tanaka, “Towards the linear arboricity conjecture: graph products,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 79–87. [DOI](https://doi.org/10.61091/jcmcc130-05).

Original Drive folder: [48_Tanaka_Linear_Arboricity_Products](https://drive.google.com/drive/folders/1EhdrGKP_DgjGqUdFvicrab5WbkJVTbxR).

## Contents

- `paper.pdf`, `paper.tex`: canonical manuscript and source.
- `TanakaLinearArboricity_lean4.zip`: the submitted pure Lean 4.36.0 project.
- `AxiomAudit.lean`: explicit axiom audit for the main formalized theorems.
- `verify_tanaka.py`: standalone, zero-dependency finite-instance verifier.

## Results formalized in the package

For `m ≥ 2`, the package proves `la(P₂ ⊠ Kₘ) = m`.

For a finite tree `T` with odd maximum degree `Δ(T) = 2k + 1`, it formalizes:

| Product | Range | Result |
| --- | --- | --- |
| `Pₙ □ T` | `n ≥ 3` | `la = k + 2` |
| `P₂ □ T` | `n = 2` | `k + 1 ≤ la ≤ k + 2`; both endpoints occur |
| `Pₙ × T` | `n ≥ 3` | `la = 2k + 1` |
| `P₂ × T` | `n = 2` | `la = k + 1` |
| `Pₙ ⊠ T` | `n ≥ 3` | `la = 3k + 3` |
| `P₂ ⊠ T` | `n = 2` | `la = 2k + 2` |

## Priority assessment

**Mathematical priority: 🟡 provisional, with a narrow scope.** Problem 4.1 is not a new numerical result: `P₂ ⊠ Kₘ ≅ K₂ₘ`, and the classical complete-graph formula already gives `la(K₂ₘ) = m`. The Cartesian-product cases and the `n = 2` strong-product case also have prior proofs. The direct-product family is 2-degenerate; for `n ≥ 3`, its maximum degree is at least 6, so the exact linear-arboricity theorem for 2-degenerate graphs applies.

The candidate new mathematical contribution is the remaining low-degree odd-maximum-degree strong-product range `Pₙ ⊠ T` with `n ≥ 4` and `Δ(T) ∈ {3, 5, 7}`. For `n=3`, the strong product is 3-degenerate and has maximum degree at least 11, so the known 3-degenerate exact theorem applies. For `n≥4`, the standard 4-degenerate threshold covers `Δ(T)≥9`, but not 3, 5, or 7. No equivalent earlier proof was found in the searches recorded in [`PRIORITY.md`](PRIORITY.md). The claim remains provisional; the 2025 product-degeneracy paper is relevant and should be checked against its full theorem statements before treating worldwide priority as settled.

**Lean priority: 🟡 provisional for the residual strong-product family.** An earlier Lean formalization already covers the complete-graph formula underlying Problem 4.1. No equivalent public Lean formalization of the residual path–tree strong-product family was found. The bundle formalizes the full stated family, including prior mathematical cases.

## Verification

The [Tanaka Lean CI workflow](../../.github/workflows/tanaka-linear-arboricity-products-lean.yml) rebuilds the submitted ZIP and runs the axiom and Python checks. The versioned release is published automatically only after that workflow succeeds. The release job also attaches the generated theorem-axiom report.

- Lean toolchain: `leanprover/lean4:v4.36.0`; zero Mathlib dependencies.
- The supplied package README reports 2,731 Lean lines, 69 theorems, 12/12 successful build jobs, zero errors/warnings/placeholders, and only the standard axioms `[propext, Classical.choice, Quot.sound]`.
- CI unpacks the exact submitted ZIP, runs `lake build`, runs `AxiomAudit.lean`, checks for `sorry`, `admit`, custom `axiom`, `native_decide`, and `unsafe`, and runs `verify_tanaka.py`.

## Canonical manuscript note

The supplied English Google Docs draft titled “Complete Resolution” is an older version. Its Lemma 2.1 uses a local-extremum condition that is false (a 4-cycle with ranks `0, 2, 1, 3` satisfies that condition). The supplied `paper.tex` and `paper.pdf` use the correct criterion: every vertex has at most one neighbor of strictly smaller rank. The old English draft is preserved in the Drive archive but is not copied here as a canonical source.

See [`PRIORITY.md`](PRIORITY.md) for the detailed separation of proof priority and Lean priority.