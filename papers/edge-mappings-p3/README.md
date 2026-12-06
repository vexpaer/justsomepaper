# Sharp Extremal Bounds and Refutation of the 5n/2 Claim for f-Exclusive K_{1,2}

**Author:** Ximing Wang.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24625815.svg)](https://doi.org/10.5281/zenodo.24625815)

Manuscript dated November 27, 2026, by Ximing Wang. AI-assisted research and formalization.

The manuscript refutes Proposition 21 of Caro, Patkós, Tuza, and Vizer, *Edge mappings of graphs: Turán type parameters*, [arXiv:2402.01006](https://arxiv.org/abs/2402.01006), *European Journal of Combinatorics* 127 (2025) 104140, which claimed $s(n, K_{1,2}) = 5n/2$ whenever $6 \mid n$. It proves the sharp bounds $s(n, K_{1,2}) \le p(n, K_{1,2}) \le 2n$ for $n \ge 4$, with equality $|E(H)| = 2n$ if and only if $H \cong (n/5) K_5$ (hence $5 \mid n$), together with the associated defect inequality and the exact values $s(5k, K_{1,2}) = p(5k, K_{1,2}) = 10k$.

The definitions of $s(n,G)$ and $p(n,G)$, f-exclusive copies, the relation $s \le p$, and the original star upper bounds are prior work in that paper. Priority for the refutation, the sharp $2n$ bound, the extremal characterization, and the Lean formalization is provisional. The Lean development formalizes the key 4-regular / no non-triangle $P_3$ / $5 \mid n$ equality conditions; an explicit graph-isomorphism form of $H \cong (n/5) K_5$ is stated in the manuscript. Problem 42 of the source paper ($p = s$ for general $n$) is left open except when $5 \mid n$.

- [PDF](paper/edge_mappings_p3_paper.pdf)
- [TeX](paper/edge_mappings_p3_paper.tex)
- [Original ZIP](original/edge-mappings-p3-lean.zip)
- Lean source: EdgeMappingsP3.lean, extracted without conversion from the original ZIP.

## Citation

Cite the version-specific Zenodo DOI [10.5281/zenodo.24625815](https://doi.org/10.5281/zenodo.24625815) ([record 24625815](https://zenodo.org/records/24625815); published 2026-11-28; CC BY 4.0). The concept DOI for all versions is [10.5281/zenodo.24625814](https://doi.org/10.5281/zenodo.24625814). Citation metadata is in [CITATION.cff](CITATION.cff). The paper-specific release tag is `edge-mappings-p3-v1.0.0`.
