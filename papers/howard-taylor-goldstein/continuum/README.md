# Howard continuum formalization

**End-to-end Lean verified, 2026-12-06.**

The separate Mathlib package proves the full quantifier-form Howard conjecture for the classical finite-interval Taylor–Goldstein equation, with the original profile and unstable-mode hypotheses. The final theorem is:

```lean
theorem howard_end_to_end (P : Profile) : HowardStatement P
```

The [successful CI run](https://github.com/vexpaer/justsomepaper/actions/runs/47646459893) at `edfd0d56` checked the complete build and enforced a standard-axiom audit. The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`; no proof placeholders or custom axioms are used.

## Reproduce

From this directory, with the pinned Lean toolchain:

```sh
lake update
lake exe cache get
lake build
lake env lean HowardContinuum.lean
```

See [HowardContinuum.lean](HowardContinuum.lean) for the proof and [direct-finite-cover-proof.md](direct-finite-cover-proof.md) for the corresponding mathematical route. The proof avoids the original manuscript's critical-layer limiting analysis and Bessel functions. It verifies the same final mathematical statement via a distinct proof, not every intermediate argument of the original manuscript.

The parent pure-Lean finite-sum package is separate and unchanged.
