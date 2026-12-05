# Priority assessment — MO 511777

## Mathematical proof

**Status: provisional first.**

The manuscript proves the exact divisibility dichotomy for all positive integers \(s,t\):

\[
\text{every derived brick is a shift of a brick module}
\iff t=1\ \text{or}\ s\mid t.
\]

Evidence checked on 2026-12-05:

- The [original MathOverflow 511777 question](https://mathoverflow.net/questions/511777/derived-brick-objects-of-cyclic-nakayama-algebras) remains unanswered in the public snapshot (the indexed result reports zero answers).
- Targeted searches for the exact title, cyclic Nakayama derived bricks, periodic syzygies and negative self-Hom concentration did not identify an earlier equivalent theorem.
- [Bekkert–Merklen (2003)](https://doi.org/10.1023/A:1025142023594) and [Arnesen–Laking–Pauksztello (2016)](https://arxiv.org/abs/1411.7644) are relevant work on indecomposable complexes and morphisms for gentle algebras; they do not state the all-\((s,t)\) divisibility dichotomy proved here.
- The pre-import justsomepaper papers/ and formalizations/ indexes contained no MO 511777 entry. GitHub searches for MO511777 and mo-511777 found no matching implementation.

This supports a **provisional** first-proof assessment, not a universal priority guarantee.

## Lean formalization

**Status: partial; no Lean-first claim.**

The supplied project contains original coefficient-level and abstract conditional formalizations, but it does not instantiate its TriangulatedTStruct interface as \(D^b(\operatorname{mod}(A_{s,t}))\). In particular, it does not prove the concrete periodicity-lift and cone-data obligations required to derive the main theorem. A successful lake build therefore verifies the encoded supporting declarations only. No first-formalization priority is claimed for the full dichotomy.

## Repository decision

The mathematical proof is the qualifying first result, so this entry belongs in papers/. The Lean source is retained as explicitly labelled partial supporting material; it is not entered under formalizations/.
