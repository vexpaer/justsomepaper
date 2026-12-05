# A universal edit-distance bound for positive modularity

For every finite simple graph on n ≥ 4 vertices, at most ⌊n/2⌋+1 edge edits suffice to obtain a graph with a positive two-part Newman–Girvan modularity score. If n ≥ 5, there are no isolated vertices, and at most one vertex has degree one, deletions alone suffice within the same bound. The package also verifies the balanced-cut double-counting identity used in the proof.

McDiarmid and Skerman already gave the matching complete-graph lower bound. This snapshot proves the universal upper bound, not the complete-graph lower bound, and does not claim an independent proof of every modularity identity it uses.

## Code source and changes

From Ximing Wang, [Complete Graphs Maximize Modularity Edit Distance, v1.0.0](https://doi.org/10.5281/zenodo.24655260). The exact Lean file in the deposit archive and the matching [GitHub source](https://github.com/vexpaer/justsomepaper/blob/1d6fdae528a84b91b1aa8ee8c9c52231dbab25e8/papers/modularity-edit-distance/ModularityEditDistance.lean#L1-L5) explicitly grant Apache-2.0 for that code. This snapshot contains the code adaptation and preparation metadata, not the paper. All three Lean files preserve the author's copyright and license notice. Changes are the Lean 4.36 dependency pin and induction case adjustment, and splitting the archived proof into shared definitions, Challenge with statements, and Solution with proofs.

Prior work and Question 4: Colin McDiarmid and Fiona Skerman, [On Graphs with Modularity Zero or Near-Zero](https://doi.org/10.37236/12644). No human review or new priority assessment is claimed here.
