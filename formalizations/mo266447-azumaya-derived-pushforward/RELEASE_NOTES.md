# MO 266447 — Azumaya derived-pushforward Lean artifact v1.0.0

This release packages the supplied Lean 4.36.0 project archive, independent Python verifier, and original manuscript source/PDF.

- Lean: source README reports `lake build` 12/12 with zero `sorry`, custom axioms, or warnings; GitHub Actions replays the build.
- Python: 5/5 supplied exact-arithmetic checks passed.
- The workflow compiles the original TeX source.

The Lean artifact formalizes the generic separability retraction, explicit matrix-algebra separability/trace identities, and selected dual-number obstruction identities. It does not formalize the manuscript's full derived-category theorem, Hom–Tensor criterion, geometric compactness argument, or full Frobenius-pairing isomorphism.

No first mathematical proof is claimed. Prior results include [Elagin–Lunts, Proposition 2.19](https://arxiv.org/abs/1901.09461), [Karmazyn–Kuznetsov–Shinder, §4.4](https://arxiv.org/abs/1809.10628), and the [2010 Azumaya separability argument on MathOverflow](https://mathoverflow.net/questions/25572/when-is-a-module-over-an-azumaya-algebra-locally-free). Lean priority is provisional for this scoped artifact.
