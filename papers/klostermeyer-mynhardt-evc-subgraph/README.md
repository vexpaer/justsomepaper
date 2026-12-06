# Klostermeyer–Mynhardt eternal vertex cover subgraph superadditivity

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Priority: provisional first mathematical disproof and provisional first Lean formalization (2026-12-03).** Public literature, MathDB and GitHub searches found no earlier equivalent disproof or Lean implementation. The Cartesian conjecture is a separate result.

For r ≥ 2 and m ≥ 1, take two disjoint copies of m K_{r,r+1} and join their smaller sides by K_{mr,mr}. Each half has minimum degree r and evc = m(r+1), while G is connected, τ = 2mr and evc = 2mr+1. Deficit = 2m−1, unbounded. The halves are connected when m=1.

## Sources and priority
- [2016 Conjecture 5](https://doi.org/10.2298/AADM151109021K)
- [2015 Conjecture 10.17](https://arxiv.org/abs/1407.5228v3)
- [MathDB problem](https://mathdb.com/p/328367/the-additive-lower-bound-for-m-eternal-vertex-cover)
- [2009 Edge protection in graphs](https://ajc.maths.uq.edu.au/pdf/45/ajc_v45_p235.pdf), connected vertex cover upper bound.
- [2026 structural parameterizations](https://arxiv.org/abs/2609.17891), related literature.

## Important errata to original manuscript (preserved verbatim in ZIP)
- The 10-vertex example is the smallest member of the stated family only, not globally minimum. Two diamonds K4−e, joined between their degree-three vertices by K2,2, give an eight-vertex counterexample: each diamond has unique minimum cover of size 2 and evc=3; the joined graph has a unique connected minimum cover of size 4 and evc=5. The theorem named smallest_counterexample_n10 proves the concrete witness, not global minimality.
- The connected-cover upper-bound prose incorrectly describes double occupancy. In the original one-guard-per-vertex model, keep the connected cover occupied plus one guard outside it, and shift simultaneously along a simple path from that extra guard through the cover to the attacked edge. The Lean theorem evc_le_of_connected_vc implements this latter valid strategy. No change to the main family theorem is required.
- Arbitrary minimum degree with connected halves holds for m=1; the unbounded-deficit family for m>1 uses disconnected halves.

## Reproduction
The original ZIP contains the PDF, TeX, Python and full pure Lean 4.36.0 project. Unzip and run lake clean && lake build and python3 verify.py. Gemini reports 10/10 jobs, zero sorry/native_decide; the Python verifier independently passed on 2026-12-03. Source review confirms injective guard motion and mandatory traversal of the attacked edge. CI independently checks build, axioms and Python before release.
