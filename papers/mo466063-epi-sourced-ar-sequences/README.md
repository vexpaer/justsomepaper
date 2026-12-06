# MO 466063 — Epi-sourced Auslander–Reiten sequences

**Author:** Ximing Wang.

**Priority status (2026-12-05):** provisional first explicit Type-A criterion and elementary obstruction presentation; provisional first Lean formalization of the associated combinatorial model. The original MathOverflow question currently has no posted answer. Exact-title and theorem-identifier searches of public literature and GitHub did not locate an earlier matching classification or Lean project. The Type-A result is a specialization of the classical Butler–Ringel hook/cohook description (1987); general Artin algebras are covered only by necessary obstructions, not a complete classification. The mathematical priority claim is limited to the explicit presentation.

Original question: [MathOverflow 466063](https://mathoverflow.net/questions/466063/auslander-reiten-sequences-where-irreducible-morphisms-are-all-epi-mono).

## Mathematical results

Let
\[
0\longrightarrow M\xrightarrow{(f_i)}\bigoplus_{i=1}^{r}E_i
\xrightarrow{(g_i)}N\longrightarrow0
\]
be an Auslander–Reiten sequence over an Artin algebra, with indecomposable middle summands. Call it **epi-sourced** when every outgoing irreducible component \(f_i\) is an epimorphism.

The manuscript proves the following universal obstructions for arbitrary Artin algebras:

- The middle term has at least two indecomposable summands: \(r\geq2\).
- The source has composition length at least three: \(\ell(M)\geq3\).
- The socle of the source is not simple. In particular, no such sequence occurs for a Nakayama algebra.
- When \(r=2\), all source components cannot be epimorphisms while all target components are monomorphisms.

For every orientation of the Dynkin quiver \(A_n\), the manuscript gives an exact necessary-and-sufficient criterion for an interval module to be non-injective and epi-sourced. Under the criterion, the two outgoing irreducible maps have targets
\[
M_{[c+1,b]}\oplus M_{[a,d]},
\]
and the AR sequence is
\[
0\to M_{[a,b]}\to M_{[c+1,b]}\oplus M_{[a,d]}\to M_{[c+1,d]}\to0.
\]
It also verifies the minimal sharpness example on \(A_3\), the questioner's \(A_9\) zigzag example, and the opposite-quiver duality.

## Verification

- **Independent Python verifier:** executed locally; all five test suites passed. It exhaustively checks 2,046 non-injective interval modules across orientations of \(A_2\) through \(A_7\), along with the stated linear-orientation, sharpness, zigzag and duality checks.
- **Lean status:** the supplied project README reports Lean 4.36.0, 809 lines, 19 theorem declarations, zero Mathlib dependencies, zero `sorry`, zero warnings and core axioms only. Per the project rule, Gemini's reported successful Lean build is accepted without a second local compilation.
- **Formalization scope:** `EpiSourcedARSeq` assumes abstract length and semisimplicity properties; the socle lemma uses an abstract order relation. `IntervalMod` encodes intervals, and its predicates encode Hom and irreducibility combinatorially. No actual module category, proof of correspondence with that category, or categorical almost-split/exact sequence is formalized. Gemini's successful build report is accepted for this model.
- **GitHub CI:** the recovered source ZIP is mirrored below; the updated workflow is configured to extract it and run `lake build` in addition to Python and TeX. CI results are reported by Actions.

### Original Lean package

[Recovered Lean source ZIP](MO466063_Lean_Source.zip) · [Original Drive file](https://drive.google.com/file/d/1q-PucueJKEApiRxpKRMgIqqDG0J0mgq_/view)

## Artifacts

- [Manuscript PDF](paper.pdf)
- [TeX source](paper.tex)
- [Independent Python verifier](verify_mo466063.py)
- [CI workflow](../../.github/workflows/mo466063-epi-sourced-ar-sequences.yml)

## References

1. M. C. R. Butler and C. M. Ringel, “Auslander–Reiten sequences with few middle terms and applications to string algebras,” *Communications in Algebra* 15 (1987), 145–179. [DOI](https://doi.org/10.1080/00927878708823416).
2. X. Wu and Z. Huang, “Minimal right determiners of irreducible morphisms in algebras of type \(A_n\),” *Journal of Algebra* 481 (2017), 68–90. [DOI](https://doi.org/10.1016/j.jalgebra.2017.02.020).
