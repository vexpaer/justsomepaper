# Segal — sharpness of the reduced overlay-core bound

**Priority: mathematical answer prior; Lean formalization provisionally first (2026-12-06).**

Levi Segal, [Ars Combinatoria 169 (2026), 67–108](https://doi.org/10.61091/ars169-04), Theorem 4.6 and Question 10.3 (p. 103). The journal version still asks the question, but the author's earlier public [arXiv:2606.07668v4, Remark 10.3](https://arxiv.org/html/2606.07668v4#S10), dated 2026-11-12, establishes universal sharpness by edge subdivision and the exact crossing-edge disjointness criterion. This package is not a first resolution. The bouquet is an alternative construction; the Cartesian characterization and lift are supplemental results, not asserted to be first mathematical proofs. Section 5 of the prior paper already develops core lifts.

Targeted public literature and GitHub searches for Segal overlay cores and OverlayCores found no equivalent earlier Lean artifact; this is provisional negative-search evidence. [Public code search](https://github.com/search?q=%22OverlayCores%22+language%3ALean&type=code).

## Source and scope

The original [complete ZIP](Segal_Overlay_Core_Bound_Complete.zip) is preserved byte-for-byte (Git blob 757790358562428cfdd084a4d7a95942b50c7aa2), including the original PDF/TeX, Python verifier and pure Lean project under `lean_project/`. The historical manuscript and README inside the ZIP overclaim mathematical priority; this README supersedes those claims. The supplied report states Lean 4.36.0, 3091 lines, 111 theorems, 12/12 build jobs, no sorry or native_decide, standard axioms only. Independent CI replay is pending until an actual successful run.

Source inspection: the three master theorems cover sharpness, disjointness and the Cartesian/lift construction. `OverlayState.reducedCoreOrder` is defined as non-equality-edge count plus one; the actual equality-edge quotient graph and an explicit lift-to-quotient isomorphism are not exposed as verified constructions. The hypercube enumeration corollary is not among the Lean master theorems. No end-to-end claim for these omitted statements.

## Replay

```sh
unzip -q Segal_Overlay_Core_Bound_Complete.zip
cd lean_project
lake build
lake env lean ../Audit.lean
```

[CI](../../.github/workflows/segal-overlay-core-bound-lean.yml) and CI-gated [release](https://github.com/vexpaer/justsomepaper/releases/tag/segal-overlay-core-bound-v1.0.0). AI-assisted proof development.
