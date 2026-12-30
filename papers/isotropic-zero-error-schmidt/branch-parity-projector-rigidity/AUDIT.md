# Verification audit — 2026-12-30

- Prior baseline pinned commit 12cb5f52bafd16f3b76017bafa174238e0fcdcbf. Independently reran exact parity-envelope and score-gap certificate (79,936 assertions, 1,500 aligned rational projections): pass. The prior script is retained at its original location, not duplicated.
- New exact active-set rational Gaussian elimination and interval certificate: 18 feasible vertex intervals on [0,1], 43 on [1,3], including multiplicities and endpoint degeneracies; all relevant quadratic inequalities verified by endpoints and interior minima.
- New analytic energy deficit uses outside row-energy conservation, Cauchy bounds grouped by the two full and five empty pairs, and exact scalar substitution. Independent 2,000 rational deviation tests and 2,000 exact rank-five projections (including paired opposite one-bit coherences in aligned coordinates) passed. Total 15,759 new exact assertions; see verification.log.
- Endpoint inequality evaluated using rational f interval and exact constants U, VA, V, not floating estimates. Unrestricted endpoint remains open; no Lean, release, DOI version, or external submission.
- O.W.L. v1.3: parent O/91 provisional retained, dimensions 23/23/18/14/8/5. Substantive new necessary structure, not an independent solution or separate O admission.
