# Review and independent checks

The graph-dimension proof uses a dense rank-two mixture chart over C, independent centered first moments, the exponent rank of edge products, and the nonconstant triple ratio (1−2λ)^2/(λ(1−λ)). All support subsets of any selected coordinate are observed; higher moments' products are algebraic over pair values, leaving exactly one additional mixing parameter iff a triple is observed. The rank formula includes isolated vertices and does not assume identifiability of full tensors.

The three-budget proof removes isolated vertices without changing deficiency, saturates inside each component, and merges components without increasing cost. Each mode's active categories belong to one component and bipartite side; this follows from downset adjacency. The two-bipartite merge drops one vertex per merged side; the mixed merge drops one bipartite vertex and uses the explicit cross-edge/product inequalities in the paper. All merges preserve local caps. The common baseline coordinate and one global triple flag are counted only once.

Run Python 3 + NumPy:
- python verify.py: 9,955 exact modular ranks of the actual CP2 Jacobian, 42,982 exact combinatorial checks against all ideals of nine formats (up to 5 factors).
- python verify_closed.py: 1,028 exact qubit closed-form comparisons and 500 unrestricted-dimension comparisons.

Total 54,465 exact checks. The helper tucker_audit_reference.py contains only prior modular elimination and downset enumeration utilities. The algebraic proof supplies the uniform upper bound, not finite testing. No Lean or external referee review.
