# Priority & Baseline Positioning — R416

- **Target**: Target #47 — Woodall's Conjecture (1976) & Weighted Edmonds–Giles (1977)
- **Track / Seat**: Track 2 / G1-02 (`o2`)
- **Governance**: Audited and repaired revision. Prior merged baselines remain untouched.
- **Lean 4 Status**: **Unformalized (未形式化)**.

## Threshold comparison

| Result | Scope on $\Delta(H) \le 3$ | Threshold | Status |
| :--- | :--- | :--- | :--- |
| R398 | Unrestricted | $p, q \ge 23$ | Superseded |
| `a2500d42` | Induced-$H_7$-free only | $p, q \ge 17$ | Merged (`E/89`, Unformalized) |
| R413 (`0ea03e28`) | Unrestricted | $p, q \ge 18$ | Merged (`E/89`, Unformalized) |
| R414 (`ab4e3a75`) / R415 | Induced-$H_7$-free only | $p, q \ge 12$ | Merged (`ab4e3a75`) / Archived (R415) |
| **R416 (this work)** | **Unrestricted (permits $H_7$, $6$-chains, $K_{2,3}$, $K_{3,3}$)** | **$p, q \ge 12$** | **Independent proof audit passed** |

## Verification Summary (`verify_r416_delta3_unrestricted_12.py`, seed `20261226`)

- **Suite 1**: Exact biclique-overlap clique bound $|\mathcal{F}| \le 4$ across `2,000` dense $\Delta \le 3$ bipartite graphs (`max observed = 4`).
- **Suite 2**: Explicit $\tau \in \{2, 3\}$ unit & blow-up $H_7$ $(M_\vee, \mathrm{Red}) + (M_\wedge, \mathrm{Blue})$ plateaus at exact $p = q = 12$ (`4/4` resolved via 2-step $H_7$ pivots, `0` stalls).
- **Suite 3**: `60` end-to-end unrestricted $\Delta \le 3$ packings at exact $p = q = 12$ (multi-$H_7$, $K_{3,3}$, $K_{2,3}$, $6$-edge chains; unit & blow-ups; $\tau = 2, 3, 4$): `180` dijoins verified, `0` stalls.
- **Suite 4**: `120` adversarial forced-bad instances at exact $p = q = 12$ ($M_\vee, M_1, M_\wedge$ targets): `124` repairs, `0` stalls.

Independent audit repaired the global-common-edge assumption and the arbitrary-third-color wing identification. All new arguments apply to unrestricted degree-three deletion graphs, including three-wing ambient structure. 71,769 direct shores, 564 packings/1,680 dijoins, 413 repairs, 11,330 swap invariants and exhaustive 41,503 labelled 4×4 Δ≤3 graphs passed. No equivalent arbitrary-weight clustered-deletion side-12 theorem found in checked primary ACZ 2024 (different weighted degree parameter). General Woodall remains open. E/89 retained and unformalized.
