# OEIS A375948 — Kurkov's coupled binomial recurrence

Author: Ximing Wang. Manuscript dated November 27, 2026.

## Scope

- [A375948](https://oeis.org/A375948): coupled recurrence attributed to Mikhail Kurkov (June 14, 2026).
- [A305404](https://oeis.org/A305404): companion sequence.
- [A375949](https://oeis.org/A375949): r=3 specialization.
- General r-family recurrence (`kurkovPair_eq`) and algebraic EGF identities (`egfC_pow_mul`, `egfA_pow_mul`). Existing OEIS generating functions are credited in the manuscript.

## Files

- `paper/oeis_a375948_paper.pdf` and `.tex`: supplied manuscript, unchanged.
- `FormalConjectures/OEIS/375948.lean`: supplied Lean source (line endings normalized from Drive document).
- `original/oeis-a375948-lean.zip`: unchanged source archive, including original Lean file and README.

## Reproduction and provenance

Original materials report Lean 4 v4.33.1, 531 lines, no errors/warnings or `sorry`, and only `propext`, `Classical.choice`, `Quot.sound`. These are reported results, not an independent replay by this collection. The original upstream revision was not supplied. For a new replay, collection CI explicitly pins Formal Conjectures to `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean v4.33.1); this is a chosen compatible-toolchain baseline, not an assertion about the original revision. See [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml). In a compatible checkout of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), copy the Lean file into `FormalConjectures/OEIS/375948.lean` and run `lake build FormalConjectures.OEIS.«375948»`. Add `#print axioms` for the principal declarations to reproduce the audit. No global priority is asserted. AI-assisted preparation is consistent with the collection's workflow; precise contribution disclosure and independent review remain to be documented by the author.

The Lean file retains its Apache-2.0 header and license. Manuscript rights remain with its author.
