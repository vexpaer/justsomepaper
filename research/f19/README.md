# F19 — research workspace (not part of the stable paper release)

The stable result lives in [papers/f19](../../papers/f19/). This directory preserves source snapshots from the previous repository.

- [non-diagonal-operator-bridge](non-diagonal-operator-bridge/): v4.1 operator-level sharp constant-one advance for two non-diagonal infinite families (arbitrarily squeezed single-photon states and vacuum–Fock two-level states with n≥46, including arbitrary Weyl displacements), with Lean 4 formalization. This is a scoped local advance, not a solution of general F19, and it does not replace the frozen baseline in [papers/f19](../../papers/f19/). Independent review accepted the main theorems and manuscript Proposition 2.1; a complete `lake exe cache get` build log is still pending.
- [pure-state](pure-state/): full tree of PR #4 at `9a9189cbc35c7bfaccf61e372a26b677088ca15f`. Prior CI failed; the finite-superposition and general pure-state inequality remain unresolved. Research notes and code are retained as work in progress.
- [history/lean-ci-audit](history/lean-ci-audit/): PR #1 snapshot, `f412525fe163f66bdc215663b28d0e7a2cd81d2b`.
- [history/release-v0.1.0](history/release-v0.1.0/): PR #3 snapshot, `cdbcb72734d551d189832d1fc475b66aceecfb18`.
- [history/diagonal-ci](history/diagonal-ci/): verified baseline snapshot, `ddeab5edf826752e1588932ac238f204d472ae57`.

Nested historical workflows are preserved only as files; they do not execute as GitHub Actions. Continue research on a separate branch or in this workspace. Move results into the stable paper only after verification.

## Research snapshot v1.1.0

See [release scope and limitations](RELEASE_NOTES_v1.1.0.md).

- [Degree-one Poisson–Gamma manuscript v3.1](poisson-gamma-bridge/n1_poisson_gamma_sharp_f19_proof_v3.1.md): reviewed manuscript; Lean pending.
- [Vacuum–two-photon manuscript v3.1](vacuum-two-photon/n2_vacuum_two_photon_v3.1.md): analytic endpoints and original 53-box certificate now locally reproduced and archived. [Uniform quantitative gap supplement](vacuum-two-photon/UNIFORM_GAP.md) independently covers all $s\ge 0$ with strict unnormalized gap > 1/5 (79 exact certificate boxes and analytic tail); no Lean or unrestricted F19 claim.
- [Lacunary multilevel v1.2.2](lacunary-multilevel/): reviewed v1.2.1 core, follow-up revision pending review; partial uncompiled Lean draft with three sorrys.
- [Quantitative adjacent Fock spans](adjacent-fock-quantitative/QUANTITATIVE_ADJACENT.md): exact proof of the three-quarter bound with uniform gap >1/250 for displaced adjacent pairs m=2…8 and their finite mixtures (36,700,160 paired radial cells). Prior ordinary two-level bounds credited; no Lean or unrestricted F19 claim.

- [Quantitative nonadjacent Fock spans](nonadjacent-fock-quantitative/QUANTITATIVE_NONADJACENT.md): complete 28 two-level pairs 2≤m<n≤9 including the adjacent certificate; uniform three-quarter deficit bound with gap >1/400 for all finite mixtures of displaced pair-supported states. 110,213,120 new exact leaf cells, 322 independent identities; no Lean or unrestricted F19 claim.
