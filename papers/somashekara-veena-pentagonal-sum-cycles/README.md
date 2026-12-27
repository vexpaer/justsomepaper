# Somashekara–Veena pentagonal sum cycles

**Main theorem.** For every integer $n\ge3$, the cycle $C_n$ admits a pentagonal sum labeling exactly when
$$
n\not\equiv1\pmod4
\qquad\text{and}\qquad
n\notin\{3,4,6,10\}.
$$
Equivalently, $n\ge7$, $n\not\equiv1\pmod4$, and $n\ne10$.

This gives a complete classification of the cycle case left open by D. D. Somashekara and C. R. Veena (2012).

## Priority and prior work

Somashekara and Veena introduced pentagonal sum labelings in *On pentagonal sum labelings of graphs*, *Advances in Studies in Contemporary Mathematics* **22**(3) (2012), 421–432.

Gallian's *Dynamic Survey of Graph Labeling*, **28th edition (2025), §7.30, ref. [3402]**, explicitly records the question of proving or disproving pentagonal sum labelings for cycles as open. The survey entry says the authors ask whether cycles have pentagonal labelings. A search of indexed mathematical literature and public GitHub code did not locate a later solution or an earlier public Lean formalization. Priority is therefore **provisional** for both the proof and the Lean formalization.

**Citation correction.** The supplied draft cited “29th ed. (2026), §7.20, ref. [3656]”. That citation is incorrect: §7.20 is *Graceful k-colorings*, and reference [3656] is an unrelated paper on H-supermagic shrub graphs. The relevant open-problem entry is the 28th edition (2025), §7.30, ref. [3402].

## Proof structure

1. **Parity obstruction.** $P_k=k(3k-1)/2$ is odd exactly for $k\equiv1,2\pmod4$. If $n\equiv1\pmod4$, the sum of the first $n$ pentagonal numbers is odd, contradicting $2\sum_v f(v)=\sum_{k=1}^nP_k$.
2. **Small obstructions.** For $n=3$, the edge weights force a negative vertex label. For even $n=4,6,10$, alternating edges require a half-sum partition of the first $n$ pentagonal numbers; exhaustive subset-sum certificates rule these out.
3. **Uniform construction.** Six ordered base paths, a universal 8-block zipper, and a 4-edge top cap cover the six admissible residue classes modulo 8. Four additional finite witnesses handle $n=7,11,12,14$.

## Lean formalization

The standalone Lean 4.36.0 project is in `r113_pentagonal_cycles_lean.zip`. It uses only `Init`, with no Mathlib dependency, and formalizes the exact finite-cycle labeling predicate and the all-$n\ge3$ iff theorem `somashekara_veena_cycles`.

- 7 Lean modules, 2,264 lines, 138 declarations.
- No `sorry`, `admit`, `native_decide`, or custom `axiom`.
- The main theorem's `#print axioms` output is limited to Lean core axioms `[propext, Classical.choice, Quot.sound]`.
- The supplied build report records `lake build` 16/16 jobs; the repository CI replays the build.

The independent Python verifier checks the obstructions, four finite witnesses, and all 1,495 admissible orders $3\le n\le2000$. It is a finite cross-check, not the proof of the infinite classification.

## Reproduce

```bash
unzip -q r113_pentagonal_cycles_lean.zip -d lean
(cd lean && lake build)
python3 verify_pentagonal_cycles.py
```

The CI workflow compiles the manuscript and checks the corrected survey citation and theorem text in both generated and committed PDFs.

## Errata fixed in this release

- Corrected the Gallian survey citation to 28th edition (2025), §7.30, ref. [3402].
- Corrected the Lemma 6 block-gap increment vector to
  $$(0,+12,+24,+12,0,+12,+24,+12),$$
  matching the exact Lean recurrence. The earlier draft's vector was incorrect.

## Files

- `pentagonal_cycles_somashekara_veena.pdf` — corrected manuscript.
- `pentagonal_cycles_somashekara_veena.tex` — corrected LaTeX source.
- `r113_pentagonal_cycles_lean.zip` — standalone Lean source.
- `verify_pentagonal_cycles.py` — independent finite verifier.

[Original Drive source folder](https://drive.google.com/drive/folders/1hPN2g_UlGKLHaJth4L2_34yd8RaMi8aL) · [Corrected PDF in Drive](https://drive.google.com/file/d/1BDNP4DMIzqxI3ExB3UBuHb7AFSEFRWgW/view) · [Corrected TeX in Drive](https://drive.google.com/file/d/17HHDj-UU-mYHjgbPW9XR1u4KyoSHwANZ/view) · [Gallian 28th-edition DOI](https://doi.org/10.37236/27)
