# Linear stability of the antisymmetric Werner entanglement-cost endpoint

**Ximing Wang** · December 2026. [Paper](mixed-werner-endpoint.pdf) · [LaTeX](mixed-werner-endpoint.tex) · [Priority and scope](PRIORITY.md).

For every fixed d, the deficit 1 − E_C of a Werner state with antisymmetric weight p is of exactly linear order in 1 − p as p tends to 1. For d ≥ 3 this gives new lower bounds near the endpoint of the open mixed Werner problem; the entire d = 2 formula was already proven by Fang. There is an explicit logarithmic-in-d upper bound on the slope, an exponential formation converse, and an affine entropy witness that permits coherences and mixed site dimensions.

An explicit two-site obstruction proves the arbitrary-companion norm plateau has optimal order 1/d (not a claim about the optimal entanglement-cost slope).

An analytic proof, strengthened by exact supporting arithmetic. No new Lean coverage. The exact cost in the interior for d ≥ 3 and the sharp derivative at the endpoint are not determined.

Replay: python verify_endpoint.py | diff -u exact-replay.log -
