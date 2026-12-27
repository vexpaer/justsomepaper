# Matching-deleted bipartite tree blowups

**Ximing Wang, South China University of Technology.** Independently reconstructed supplement from G1 R442, December 27, 2026. **Unformalized / Lean pending.**

For every bipartite tree with at least one edge, equal cluster size (p\ge4), and every block a complete bipartite source–sink digraph minus a matching, prove exact unweighted Woodall packing: (p-1) if any leaf block has a deletion, otherwise (p). Uniform positive weights scale the certificate. In the harder leaf-clean regime, alternate disjoint two-color defect palettes by depth; split a deletion-containing perfect matching using a derangement with two cycles. All clusters then have an incident full matching in each color, and each color survives on every block. This covers genuinely non-source–sink-connected trees of diameter at least three, including interior full-matching deletions giving induced 6-cycles. No general Woodall, arbitrary nonuniform weights, or arbitrary degree-deletion theorem is claimed.

R441's residual feasibility with direct terminal skip arcs is unsupported, and R442's arbitrary-weight degree-one packing experiments are not a general proof. The d=0 result is already covered by the prior oriented-tree supplement. This independent positive theorem is narrower in weights and stronger in genuine deletion scope.

- paper.tex: full proof, literature boundaries.
- verify.py: exact cut enumeration and independent strong-connectivity certificates.
