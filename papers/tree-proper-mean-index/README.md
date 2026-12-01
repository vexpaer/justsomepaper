# Proof of the Chartrand–Hallas–Zhang tree proper mean index conjecture

This directory contains a proof and a pure Lean 4 formalization of Conjecture 1.2 in J. Hallas and P. Zhang, “A note on the proper mean indexes of subdivided stars”, *Discrete Mathematics Letters* 3 (2020), 19–24, [PDF](https://www.dmlett.com/archive/DML20_v3_p19_24.pdf). The conjecture states that every tree $T$ of order $n\ge 3$ has proper mean index $\mu(T)\in\{3,4\}$.

The same bound is the restriction to trees of a question treated in G. Chartrand, J. Hallas, and P. Zhang, “Proper mean colorings of graphs”, *Discrete Mathematics Letters* 3 (2020), 1–8, [PDF](https://www.dmlett.com/archive/DML20_v3_p1_8.pdf).

## Main mathematical results

The manuscript proves that every tree $T$ of order $n\ge 3$ satisfies $\mu(T)\in\{3,4\}$. More strongly, every such tree admits a proper mean coloring $c:E(T)\to\{1,2,3,4,5\}$ with $\mu(c)\le 4$.

The color-5 bound is sharp on the path $P_4$: no proper mean coloring of $P_4$ with $\mu(c)\le 4$ uses only edge colors in $\{1,2,3,4\}$. That sharpness statement is already in the 2020 literature and is credited to Chartrand, Hallas, and Zhang (2020).

## First-publication review

A ChatGPT Plus High first-publication review (primary account vexpaer@gmail.com, 2026-12-01 Asia/Shanghai, [conversation](https://chatgpt.com/c/6b0e7da1-f014-83ea-8cdd-2ae3a5704b10)) judged both the general-tree proof and the Lean source provisionally first: no earlier proof for every tree of order $n\ge 3$, and no public Lean formalization, were found. Firstness is provisional because unpublished work cannot be ruled out.

Caveats from that review:

- The Lean formalization was not `lake`-built at delivery (the authoring sandbox lacked Docker). Static inspection found no `sorry`, `admit`, or custom `axiom`/`opaque` in the source. A subsequent local `lake build` on this machine (see below) failed, so the file remains an uncompiled formalization until that `omega` gap is repaired and CI passes.
- The formalization uses a custom `RootedTree`/`Forest` representation; equivalence to ordinary finite simple trees is not formalized.
- Some `omega` steps need a real compile, especially `validForest_two_edgeSum_eq_length`.
- The general-graph lower bound $\mu(G)\ge 3$, and the results for paths, stars, and other special trees, are already in the 2020 papers of Chartrand–Hallas–Zhang and Hallas–Zhang.
- Related special-family work not treated in the manuscript: *On Proper Mean Indices of Some Families of Graphs*, EARIST listing naming TOLENTINO, JONEIL G., [publication details](https://sdg.earist.edu.ph/publication_details.php?id=13).

## Lean 4 verification

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Dependencies:** none (core Lean 4 `Init` only; no Mathlib)
- **Main file:** `TreeProperMeanIndex.lean` (673 lines)
- **Theorems audited:**
  - `TreeProperMeanIndex.tree_proper_mean_index_ge_three`
  - `TreeProperMeanIndex.chartrand_hallas_zhang_tree_upper_bound`
  - `TreeProperMeanIndex.chartrand_hallas_zhang_conjecture_for_trees`
  - `TreeProperMeanIndex.p4_edge_color_sharpness`

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/tree-proper-mean-index-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/tree-proper-mean-index-lean.yml)

A local `lake build` on `leanprover/lean4:v4.36.0` (2026-12-01, Asia/Shanghai) **failed**. The tactic `omega` could not prove the goal in `validForest_two_edgeSum_eq_length` (`TreeProperMeanIndex.lean:174`). After that failure, `#print axioms` reported `sorryAx` for `tree_proper_mean_index_ge_three` and `chartrand_hallas_zhang_conjecture_for_trees`. The theorems `chartrand_hallas_zhang_tree_upper_bound` and `p4_edge_color_sharpness` compiled and depend only on `[propext, Quot.sound]`. Unused-variable warnings were emitted for `hb2` and `hb3` in `p4_edge_color_sharpness`. CI is configured and is expected to surface the same `omega` failure until the proof is repaired. The source was not rewritten for this release.

```bash
lake build
lake env lean Audit.lean
```

The allowed axioms in the CI audit are `{propext, Classical.choice, Quot.sound}`.

Proof, manuscript, and Lean source were produced with Gemini.

## Files

- `Tree_Proper_Mean_Index_Proof.tex` — LaTeX manuscript
- `TreeProperMeanIndex.lean` — pure Lean 4 formalization (`Init` only)
- `Audit.lean` — `#print axioms` checks for the four main theorems
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Lean 4.36.0, Mathlib-free Lake project
- `.gitignore` — ignores `.lake/`
- `README.md` — this overview
- `README-original.md` — cleaned copy of the original package README
