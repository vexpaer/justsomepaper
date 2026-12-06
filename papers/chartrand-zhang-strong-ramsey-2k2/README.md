# Chartrand–Zhang Conjecture 2.8 — Strong Ramsey numbers with $2K_2$

**Author:** Ximing Wang.

**Novelty scope:** provisional first proof of the corrected all-graph formula and provisional first Lean formalization. The literal conjecture has one boundary exception, $P_3$; see [PRIORITY.md](PRIORITY.md).

## Main result

For every finite simple graph $F$ without isolated vertices and with $|V(F)|\ge 3$,

\[
\boxed{\overline R(F,2K_2)=\max\{R(F),5\}.}
\]

Equivalently:

- If $F\not\cong P_3$, then $\overline R(F,2K_2)=R(F)$.
- If $F\cong P_3$, then $R(P_3)=3$ and $\overline R(P_3,2K_2)=5$.
- The theorem also covers $F=2K_2$, although the original Conjecture 2.8 excludes that graph.

The result resolves the general case of Chartrand and Zhang, *Strong Ramsey Numbers of Graphs*, **Electronic Journal of Mathematics** 11 (2026), 141–153, Conjecture 2.8 ([DOI](https://doi.org/10.47443/ejm.2026.027)).

## Proof structure

The proof is self-contained and uses no external Ramsey-number catalog.

1. A graph with no two vertex-disjoint edges is contained in a star or a triangle.
2. Fix a monochromatic copy of $F$ in $K_n$ and delete its edges. If neither residual colour contains $2K_2$, each residual colour graph must be a star or a triangle.
3. The three possible configurations (star–star, star–triangle, triangle–triangle) force $F$ to contain, respectively, a large clique, a spanning star together with a triangle, or a 4-cycle.
4. Two explicit colourings rule out those configurations: the self-complementary $C_5$ colouring of $K_5$, and the balanced bipartite/two-clique colouring of $K_n$ for $n\ge6$.
5. The exceptional graph $P_3$ is handled separately, giving the unified maximum formula.

## Lean formalization

The supplied archive is a pure Lean 4.36.0 development with no Mathlib dependency. It contains 2,071 lines across four modules, 50 theorems/lemmas, and reports zero `sorry`, `admit`, `axiom`, and `native_decide`. The main declarations are:

- `StrongRamsey.strongRamseyProp_twoK2_iff`
- `StrongRamsey.conjecture_2_8_resolution`
- `StrongRamsey.P3_unique_exception`
- `StrongRamsey.strongRamsey_twoK2_self`
- `StrongRamsey.strongRamsey_twoK2_unified`

The supplied project reports a successful Lean 4.36.0 build and an axiom audit using only `propext`, `Classical.choice`, and `Quot.sound`. The repository workflow repeats the build and audits these declarations.

## Reproduce

```sh
python3 verify_strong_ramsey_2k2.py
unzip StrongRamsey_lean4.zip -d extracted
cp AxiomAudit.lean extracted/
cd extracted
lake build
lake env lean AxiomAudit.lean
```

The independent Python script checks all 33,856 simple graphs of orders 4, 5, and 6 for the $2K_2$-free structure lemma, exhaustively checks the stated small Ramsey and strong-Ramsey values on $K_3,K_4,K_5$, and checks the explicit obstruction families over their stated finite ranges.

## Original source materials

- Original Drive folder: [53_Chartrand_Zhang_StrongRamsey_2K2](https://drive.google.com/drive/folders/1d_dc-h9sgeXD6Zj2g3cR6q121A3t0GS3)
- English manuscript Google Doc: [Chartrand_Zhang_2026_Conjecture_2_8_Strong_Ramsey_2K2_Proof](https://docs.google.com/document/d/1WwjymrPWl_9gUtpdruNm0nxl_tHFMrApht4WFGZie68/edit)
- Original README Google Doc: [README.md](https://docs.google.com/document/d/1A01F212g4pTEfUF8R9L2VP3JLJG5CEaBbpDra5T1Ow0/edit)
- Original PDF and LaTeX are preserved in this directory; the Lean archive and Python verifier are preserved byte-for-byte.

## Priority and verification

- [Priority audit](PRIORITY.md)
- [Lean CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/chartrand-zhang-strong-ramsey-2k2-lean.yml)
- [GitHub release](https://github.com/vexpaer/justsomepaper/releases/tag/chartrand-zhang-strong-ramsey-2k2-v1.0.0)

Priority is provisional pending independent external confirmation.
