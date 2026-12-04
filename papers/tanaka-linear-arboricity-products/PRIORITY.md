# Priority review — Tanaka linear-arboricity products

**Overall status:** Mathematics 🟡 provisional first proof (restricted scope); Lean 🟡 provisional first formalization (restricted scope).

## Mathematical proof priority

### Problem 4.1: `P₂ ⊠ Kₘ`

**Not first.** The strong product `P₂ ⊠ Kₘ` is the complete graph `K₂ₘ`. The classical Akiyama–Exoo–Harary formula `la(Kₙ) = ⌈n/2⌉` gives `la(P₂ ⊠ Kₘ) = m` immediately. The submitted Walecki-style decomposition is an explicit construction, but the numerical theorem is already known.

### Problem 4.2(a): Cartesian product

**Not first.** For `n ≥ 3`, `Pₙ □ T` is 2-degenerate and has maximum degree `Δ(T)+2 ≥ 5` when `Δ(T) ≥ 3`; Basavaraju–Bishnu–Francis–Pattanayak prove the exact value `la(G)=⌈Δ(G)/2⌉` for 2-degenerate graphs with maximum degree at least 5. The `n=2` tree–path Cartesian case was treated by Liu–Metsidik (2022), including the odd-maximum-degree case. The submitted manuscript only gives an interval for this `n=2` case, not a complete classification.

### Problem 4.2(b): Direct product

**Not first as a mathematical result.** For any induced subgraph of `Pₙ × T`, project its vertices to the tree coordinate. The induced subforest has a vertex of degree at most 1; any product vertex over it has at most `deg(Pₙ) ≤ 2` neighbors. Thus `Pₙ × T` is 2-degenerate. For `n ≥ 3` and odd `Δ(T) ≥ 3`, its maximum degree is `2Δ(T) ≥ 6`, so the 2-degenerate exact theorem applies. For `n=2`, the direct product of a path edge and a tree is a disjoint union of copies of the tree.

Ping Li (2022) also states the tree–path Cartesian, direct, and strong product results. However, the direct-product proof uses `2⌈Δ/2⌉ = ⌈Δ⌉`, which is false when `Δ` is odd; its strong-product conclusion depends on that direct-product lemma. This does not establish the odd case by that argument. The 2-degenerate theorem independently covers the direct-product case.

### Problem 4.2(c): Strong product

- `n=2`: prior proof by Liu–Metsidik (2022).
- `n=3`: `P₃ ⊠ T` is 3-degenerate; for odd `Δ(T)≥3`, its maximum degree is at least 11, so the exact 3-degenerate theorem applies.
- Even `Δ(T)`: Tanaka (2026) already proves the relevant product cases.
- Odd `Δ(T) ≥ 9`: the strong product has degeneracy at most 4; the general exact theorem for 4-degenerate graphs with `Δ(G) ≥ 28` covers this range because `Δ(Pₙ ⊠ T)=3Δ(T)+2 ≥ 29`.
- **Residual candidate first-proof range:** `n ≥ 4`, `Δ(T) ∈ {3,5,7}`. These cases are below the standard 4-degenerate threshold. No equivalent earlier proof was found in the searched literature. Liu–Metsidik (2025) give product-degeneracy conditions for strong products; because the accessible abstract does not expose all theorem hypotheses, the global-priority claim remains provisional.

Accordingly, the mathematical first-publication mark is 🟡 only for the residual strong-product range above. The rest of the package is useful explicit construction and formal verification of prior or already-implied results.

## Lean formalization priority

- **Problem 4.1:** not first in its core mathematical content. A public Palomar Registry record dated 2026-11-29 points to an existing Lean formalization of the Akiyama–Exoo–Harary complete-graph result `la(Kₙ)=⌈n/2⌉`.
- **Problem 4.2 residual strong-product range:** provisional first public Lean formalization found. GitHub code searches for linear arboricity, path–tree products, and the relevant Lean declarations found no equivalent formalization.
- The submitted project is pure Lean 4.36.0 with no Mathlib dependency. The source README reports 12/12 successful jobs, zero `sorry`/`admit`/custom axioms/`native_decide`/`unsafe`, and only standard Lean axioms. The repository CI repeats the build and audits the main theorems.

## Source-version discrepancy

The Google Docs English draft “Complete Resolution” contains an obsolete and false local-extremum version of Lemma 2.1. A 4-cycle with vertex ranks `0,2,1,3` is a counterexample to that criterion. The canonical TeX and PDF contain the correct criterion (at most one lower-ranked neighbor), matching the Lean proof. The English draft is retained unchanged in the Drive archive and is not included as a canonical repository source.

## References

1. Yuina Tanaka, “Towards the linear arboricity conjecture: graph products,” JCMCC 130 (2026), 79–87. [DOI](https://doi.org/10.61091/jcmcc130-05).
2. Manu Basavaraju, Arijit Bishnu, Mathew Francis, Drimit Pattanayak, “The linear arboricity conjecture for graphs of low degeneracy,” [arXiv:2007.06066](https://arxiv.org/abs/2007.06066).
3. Ping Li, “The Linear Arboricity of the Product of Tree and Path,” *Advances in Applied Mathematics* 11(3) (2022), 1242–1246. [DOI](https://doi.org/10.12677/aam.2022.113134).
4. Zhaozhi Liu and Metrose Metsidik, “Linear Arboricity of Lexicographic Products of Trees and Paths,” *Advances in Applied Mathematics* 11(11) (2022), 8171–8182. [DOI](https://doi.org/10.12677/aam.2022.1111865).
5. Zhaozhi Liu and Metrose Metsidik, “Linear arboricity of product graphs of 1-degenerate graphs,” *Journal of Shandong University (Natural Science)* 60(2) (2025), 51–62. [DOI](https://doi.org/10.6040/j.issn.1671-9352.0.2023.114).
6. Guantao Chen, Yanli Hao, Guoning Yu, “Linear arboricity of degenerate graphs,” [arXiv:2207.07169](https://arxiv.org/abs/2207.07169).
7. Existing complete-graph Lean formalization: [Palomar Registry record PALOMAR-2026-11-29-000141](https://github.com/GasStationManager/VibeRegistry/blob/main/overlay/palomar/PALOMAR-2026-11-29-000141.json), with source commit [af7f337](https://github.com/jtraverso/linear-arboricity-dense/commit/af7f337930e5630e2d98cfbc0e419f955abbda7d).