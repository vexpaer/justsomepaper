# MathOverflow 464808 — Tao's Lie algebra relations

**Repository class:** independent Lean formalization of a previously proved mathematical result  
**Original question:** [Terry Tao, MathOverflow 464808](https://mathoverflow.net/questions/464808/relations-in-a-certain-lie-algebra)  
**Formal target page:** [Left to Solve — mo-464808](https://lefttosolve.com/p/mo-464808)

## Priority assessment

- **Mathematical proof priority: not first.** Qiyuan Ma's preprint, *The relations of a Lie subalgebra considered by Tao: a complete presentation*, Hexagon [2611.00542v1](https://hexagonmath.org/pdf/2611.00542v1), dated 2026-11-16, already proves the same canonical-map injectivity theorem (Theorem 1.1) and the free-subalgebra corollary for the symmetric brackets (Corollary 1.2(2)). The current package is dated 2026-12-03.
- **Lean proof priority: provisional/contested.** The upstream statement was merged in [Left to Solve PR #123331](https://github.com/lefttosolve2/open-math-agents/pull/123331) on 2026-12-02. Its canonical proof file still contains the expected `sorry` stub. However, the [Left to Solve activity page](https://lefttosolve.com/p/mo-464808) records a separate proof submission by `@qma951654-ctrl` about 13 hours before this package was created; that submission remains unverified and no public merged proof source is visible. No earlier accepted/merged complete Lean proof was found in targeted GitHub searches. This artifact is therefore a candidate first complete Lean formalization, but global Lean priority remains contested; no global-first claim is made.
- **Verification:** the supplied package reports a clean Lean 4.36.0 build, 7,225 lines, 306 declarations, no Mathlib dependency, no `sorry`, and no custom axioms. Gemini's reported pass is accepted under the project's policy. Independent [repository CI run 47250179742](https://github.com/vexpaer/justsomepaper/actions/runs/47250179742) also passed: Lean built all 16 jobs, all six audited declarations used only `propext`, `Classical.choice`, and `Quot.sound`, and the exact-rational Python verifier passed.

## Formalized scope

The Lean project proves:

1. `MO464808.taoPhi_injective_fin`: injectivity of the canonical map for every finite `Fin m`.
2. `MO464808.taoPhi_injective_nat`: injectivity for the countably infinite index set `Nat`.
3. `MO464808.tao_F_free_subalgebra_fin` and `MO464808.tao_F_free_subalgebra_nat`: freeness of the symmetric brackets `[D_i,E_j]` for `i ≤ j`.
4. The bundled resolution and rational-field instance.

The formal development defines its own characteristic-zero field interface and free Lie algebra from the Lie-expression quotient; the project has no Mathlib dependency. The Python script checks exact rational computations in bounded dimensions and degrees. It is supporting computational evidence, not the general proof.

**Scope correction:** the manuscript describes `ModelG` as a faithful model. The formalized commuting square proves that the composite restricted to the presented subalgebra is injective; it does not establish that `ModelG.ofTaoG` is injective on all of `TaoG`. Do not cite this artifact as proving a faithful representation of the entire ambient Lie algebra.

## Files

- [Complete original source package](MO464808_Complete_Package.zip), including all seven Lean modules, project metadata, PDF, TeX and Python verifier.
- [Original PDF](paper/MO464808_Tao_Lie_Algebra.pdf).
- [Original LaTeX](paper/MO464808_Tao_Lie_Algebra.tex).
- [Standalone Python verifier](verify_mo464808.py).
- [Original Drive archive](https://drive.google.com/drive/folders/1MBVxN424sh3XpEah3YRmToSVwSSEu86B).

## Reproduce locally

Unpack `MO464808_Complete_Package.zip`, then run:

```sh
cd MO464808_Lean
lake clean
lake build
python3 ../verify_mo464808.py
```

The repository CI unpacks the preserved archive, builds with the pinned Lean 4.36.0 toolchain, runs the exact-rational Python checks, and audits the main theorem declarations with `#print axioms`.

## Provenance

Original Drive archive: [29_MO464808_Tao_Lie_Algebra](https://drive.google.com/drive/folders/1MBVxN424sh3XpEah3YRmToSVwSSEu86B). Original source bytes are preserved in the ZIP and in `paper/`.
