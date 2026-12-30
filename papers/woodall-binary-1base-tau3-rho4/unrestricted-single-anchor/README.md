# Unrestricted single-anchor extensions of dijoin packings

**Theorem (December 31, 2026).** For every integer k ≥ 2, start from any already k-dijoin-packed weakly connected base (including a singleton). Add arbitrary new sources X and indegree-k sinks, each incident to the base and with distinct new-source neighbours; every new source has at least k incident sinks. The entire graph has k disjoint dijoins, and its minimum dicut equals k. The original base packing is unchanged. No restrictions on tail multiplicities, head-block size, or regular omission maps.

The core new argument repairs deficient colours by a simultaneous chain of row swaps. A colour path from a multiply owning unreachable head to a repeated tail colour exists by pigeonhole on distinct owner rows. Reachability never decreases for any colour and increases strictly for the deficient colour. At most k|X| repair chains suffice. In particular, this closes the sink-regular bipartite family with a universal source even when most sources are not universal. It does **not** resolve general Woodall, weighted Woodall, or the general supersource/supersink DAG problem.

- [Paper (PDF)](paper.pdf) and [LaTeX](paper.tex), author Ximing Wang, SCUT.
- [Exact constructive verifier](verify.py), [reproduction log](verify.log): 3,371 graphs; 209,259 sinks; 33,869 strong colours; 311 repair chains; 5,701 initial reachability deficits. Separate 352 original directed full-graph checks, 22,046 sinks, 2,464 strong colours, 1,885,322 augmented arcs.
- [Priority](PRIORITY.md) and [audit](AUDIT.md). Mathematical proof, not Lean-formalized. Parent project E/89 provisional. No new O count.
