# M17 — Amoeba upper bound and half-plane symbols (v2)

Imported 2026-11-30. The manuscript presents an upper bound, a logarithmic-potential reduction, and convergence for a restricted half-plane family. General M17 remains open. The mathematical priority of these statements has not been independently established.

- [Manuscript](M17_Amoeba_Upper_Bound_Manuscript_v2.md)
- [Lean source](M17AmoebaUpperBound_v2.lean) · [Python script](verify_m17_v2.py)

The submitted Lean file addresses finite-dimensional algebraic and spectral lemmas, not the entire asymptotic paper. The supplied manuscript and Lean source were native Google Docs exported as text; no mathematical repair was made during import. Lean 4.36.0/Mathlib v4.36.0 is the stated target. The new standalone Lake configuration enables independent [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/november-30-research-lean.yml); a successful build must not be interpreted as full M17 verification.

```sh
lake update
lake exe cache get
lake build
```
