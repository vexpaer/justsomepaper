# Complete Graphs Maximize Modularity Edit Distance

**Author:** Ximing Wang.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24655260.svg)](https://doi.org/10.5281/zenodo.24655260)

**Author:** Ximing Wang. **Priority:** Provisional (mathematical proof and Lean formalization). The literature and public-code search of 2026-11-29 identified no earlier equivalent proof or formalization; global priority is not certified.

## Results

- Affirmative resolution of McDiarmid–Skerman Question 4: every finite simple graph on n ≥ 4 vertices satisfies δ(G) ≤ floor(n/2)+1 = δ(K_n).
- Stronger pure-deletion bound δ⁻(G) ≤ floor(n/2)+1 for n ≥ 5 with no isolated vertices and at most one degree-one vertex.
- Exact balanced-cut double-counting identity as a proof lemma, with the corresponding Lean formalization.

## Prior work and attribution

Colin McDiarmid and Fiona Skerman, *On Graphs with Modularity Zero or Near-Zero*, The Electronic Journal of Combinatorics 33(3) (2026), #P3.51. [Journal](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i3p51), [DOI: 10.37236/12644](https://doi.org/10.37236/12644), [arXiv:2311.06875](https://arxiv.org/abs/2311.06875).

Their Theorem 1 (δ(K_n)=δ⁻(K_n)=floor(n/2)+1), Proposition 2, Theorem 3, the zero modularity of complete and complete multipartite graphs, and the bipartition criterion (Lemma 7) are prior results. The cut-deletion quadratic update follows directly from their equation (1.2) and Lemma 13; no independent major novelty is claimed for it. The new Lean theorem proves the universal upper bound using the positive-bipartition criterion, rather than re-proving the exact complete-graph lower bound.

## Files and verification

The PDF, TeX, Lean file and toolchain retain the supplied original bytes. README.original.md is the supplied historical README; its build claims are author-reported, not independent verification. This README supersedes those status claims.

- Lean v4.33.1; mathlib pinned to 0df444a360eaa60ab8c11dca51a86af692955474.
- Repository CI uses the existing verify-fc-module.sh and its pinned formal-conjectures checkout f606af160664c5a10952e9a957b100a1cd45bbeb.
- Independent replay passed on 2026-11-29 at commit `42cc330fad6309232a52d4057024c47f2a487a13`: [Lean CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46276098841), all twelve named theorem axiom checks passed (only `propext`, `Classical.choice`, `Quot.sound`). The [release workflow](https://github.com/vexpaer/justsomepaper/actions/runs/46276296530) also succeeded.
- Standalone: run `lake update`, `lake exe cache get`, and `lake build` from this directory.
- Repository audit: run the command in the Lean workflow from the repository root.

No new license file is supplied.

## Citation

Wang, Ximing (2026). *Complete Graphs Maximize Modularity Edit Distance: Resolution of McDiarmid and Skerman's Question* (Version 1.0.0) [Preprint]. Zenodo. [10.5281/zenodo.24655260](https://doi.org/10.5281/zenodo.24655260) ([record 24655260](https://zenodo.org/records/24655260)). See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.
