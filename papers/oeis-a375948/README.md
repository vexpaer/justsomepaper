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

## Independent verification, 2026-12-24 (Beijing)

An independent exact integer replay compares the original coupled recurrence with the Stirling-transform formula for all `r=0..12` and `n=0..80` (1,053 parameter/index pairs), checks 408 coefficients of the algebraic EGF identities, and compares 118 published terms across [A375948](https://oeis.org/A375948), [A305404](https://oeis.org/A305404), and [A375949](https://oeis.org/A375949). Run `python verify_a375948_data.py b375948.txt b305404.txt b375949.txt` with the respective OEIS b-files. The checks are finite independent evidence, not the unbounded proof. The audited Lean declarations include `kurkovPair_eq`, `egfC_pow_mul`, `egfA_pow_mul` and `conjecture_kurkov_a375948`; the generalized result and companion identity are distinguished from the single registered recurrence.

[Recorded CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46041629848/job/140650515522) completed the actual build and axiom audit at Formal Conjectures commit `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean 4.33.1): all 9 named declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The Lean file blob `fd4f41425805cab3ad8249c57be3606ccba69ea2` is byte-identical on release tag `oeis-a375948-v1.0.0`, the CI commit and the checked main revision. This is verification of an existing successful CI log plus a fresh independent data replay, not a newly executed local Lean build. Historical author-supplied status above is superseded for these named declarations.

The corresponding Left to Solve statement already has [merged proof PR #33438](https://github.com/lefttosolve2/open-math-agents/pull/33438); no duplicate proof is proposed. This audit is supporting evidence for the existing OEIS entry and source attribution, not a new sequence submission or claim of global priority. The OEIS public entry and editorial review status are separate from mathematical validation.


## Exact companion data extension (December 25, 2026)

[Existing A375948 data n=0..100](a375948_data.txt) · [existing A375949 data n=0..100](a375949_data.txt) · [independent verifier](verify_a375948_extension.py). The official entries supply 19 and 18 terms, respectively. The manuscript's coupled recurrence and the independent rising-factorial/Stirling transform agree on all 202 extended terms, with positivity and the master identity checked at every index. All published terms and 102 available A305404 companion terms (n=0..101) match. Run `python verify_a375948_extension.py b375948.txt b375949.txt b305404.txt` using the public OEIS b-files. These data extend already existing sequences for human review, not an actual OEIS submission or a claim to original sequence authorship.
