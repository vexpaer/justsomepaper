# TxGraffiti Conjecture 3 auxiliary bounds — v1.0.0

This release packages the supplied Lean 4.36.0 Init-only formalization of selected auxiliary bounds and graph families.

## Included

- Regular-graph saturation lower bound, already known from the stronger degree-sensitive theorem of Caro–Davila–Henning–Pepper, [arXiv:2104.01092](https://arxiv.org/abs/2104.01092), Theorem 9.
- Independent-domination upper bound and the half-matching threshold.
- Formalized cases for 1-regular graphs, individual cycles, disjoint-union closure, complete graphs, complete bipartite graphs, and a Petersen-graph witness.
- Original PDF and TeX manuscript, preserved unchanged.
- Python finite-check script.

## Priority and scope

No new mathematical proof is claimed. The original TxGraffiti Conjecture 3 is false: the public [counterexample repository](https://github.com/HirotadaIwane/independent-domination-counterexample) includes a connected 50-vertex cubic graph with (i(G)=16) and (mu^*(G)=15). A separate Lean formal disproof was merged in [Left to Solve PR #1190](https://github.com/lefttosolve2/open-math-agents/pull/1190).

This release is a scoped Lean-only artifact, not a proof or disproof of Conjecture 3. The exact first-formalization assessment for the auxiliary package remains provisional. See [README](README.md) and [priority/coverage errata](paper/ERRATA.md).

## Verification

GitHub Actions independently passed the Lean build, core declaration axiom audit, and all four Python verification suites before this release was published.
