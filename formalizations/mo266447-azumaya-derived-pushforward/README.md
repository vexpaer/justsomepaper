# MO 266447 — Azumaya derived pushforward (Lean-only formalization)

**Disposition (2026-12-12):** mathematical proof first-publication **❌**; Lean first-formalization **🟡 provisional**; O.W.L. rating **Pending**. This belongs in `formalizations/`, not `papers/`.

## Prior-work audit

The [MathOverflow 266447 question](https://mathoverflow.net/questions/266447/restriction-of-scalars-from-an-azumaya-algebra-and-preservation-of-perfect-compact-objects-of-the-derived-categories) currently has no posted answers. That does not establish novelty: the manuscript's central perfectness claims already follow from published results and earlier Azumaya arguments.

1. **General smooth-algebra criterion — prior.** Elagin–Lunts, [*Three notions of dimension for triangulated categories*](https://arxiv.org/abs/1901.09461), Proposition 2.19, proves that for a smooth and compact dg algebra over the base, a dg module is perfect precisely when its underlying base-ring complex is perfect.
2. **Azumaya-sheaf criterion — prior.** Karmazyn–Kuznetsov–Shinder, [*Derived categories of singular surfaces*](https://arxiv.org/abs/1809.10628), §4.4, states the corresponding Azumaya-sheaf local-projectivity/perfectness criterion, using Kuznetsov's Lemma 10.4.
3. **Separability retraction — prior.** The [2010 MathOverflow answer to question 25572](https://mathoverflow.net/questions/25572/when-is-a-module-over-an-azumaya-algebra-locally-free) already gives the direct-summand argument using the separability element.
4. The dual-number obstruction and Hom–Tensor compactness criterion are standard consequences/examples, not a new proof of the main question.

**Conclusion:** the supplied manuscript is not a first mathematical proof of the principal result. It is preserved under `paper/`, but is not admitted to `papers/`.

## Lean priority and scope

The supplied project is a self-contained Lean 4.36.0 / `Init` development, not a Mathlib development. Mathlib already defines Azumaya/separable algebra structures ([`Mathlib/Algebra/Azumaya/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Azumaya/Defs.lean)); targeted GitHub and Mathlib searches found no equivalent public package for this exact generic chain-complex retraction. Lean priority is therefore **🟡 provisional**, limited to:

- `Separable.lean`: generic separability-element module/complex retract (`separable_complex_retract`).
- `MatrixAzumaya.lean`: matrix-unit separability, trace cyclicity, and the one-sided identity `frobPsi_frobPhi`.
- `DualNumbers.lean`: multiplication-by-(x) identities, kernel/image equality, the vanishing Hom-map lemma, and the Euler-parity obstruction.
- `RingMod.lean`: the small algebra/module/complex framework used by the package.

This is **not** an end-to-end formalization of the manuscript. It does not formalize the derived-category theorem for homologically smooth algebras, the Hom–Tensor compactness criterion, the geometric `QCoh` compactness/Čech argument, or the full Frobenius-pairing isomorphism. In particular, `frobPsi_frobPhi` proves a one-sided inverse identity, not surjectivity of the trace-pairing map.

## Build and reproducibility

- The supplied project README reports Lean 4.36.0, `lake build` 12/12, zero `sorry`, zero custom axioms, and zero warnings. Under the intake rule, that result is accepted without a second local compilation.
- The independent Python verifier was executed and passed **5/5** checks.
- Repository CI replays the Lean build, Python checks, and manuscript-source compilation.

## Files

- `MO266447Lean.zip`: original Lean project archive.
- `verify_mo266447.py`: independent exact-arithmetic checks.
- `paper/source.tex` and `paper/original.pdf`: original manuscript source and PDF, preserved verbatim.
- [Original Drive folder](https://drive.google.com/drive/folders/18VXAt_R56TMUA3xK2FfDGBGBOvZVNg-V) (moved to the requested archive folder).
- [Original README document](https://docs.google.com/document/d/1TA-D92aLtByeOlptL2Z7Vd7uXPe--1l1w75Pjj-WZkQ/edit).

## Reproduction

```bash
unzip MO266447Lean.zip -d MO266447LeanProject
cd MO266447LeanProject
lake build
cd ..
python verify_mo266447.py
```

- [GitHub Actions workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/mo266447-azumaya-derived-pushforward-lean.yml)
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/mo266447-azumaya-derived-pushforward-v1.0.0)
