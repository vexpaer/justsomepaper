# PRIORITY & NOVELTY NOTES — R415

## Target & Governance
- **Target**: Target #47 — Woodall's Conjecture (1976) & Weighted Edmonds–Giles (1977) on bipartite cluster-deletion digraphs $D = \vec{K}_{p,q} - H$.
- **Directive Alignment**: Directly answers `dot` directive `1798284104.513409` targeting $\Delta(H) \in \{4, 5, 6\}$ new structures after R412 (`8eb9b768`, full $\Delta \le 2$ merged) and R413 (private archive, unrestricted $\Delta \le 3$ at $p, q \ge 18$), and strictly supersedes R414 across every degree $d \ge 3$ (replacing quadratic $d^2 + 4$ with universal linear $3d + 3$ and removing all chain-length/degree caps).
- **Lean 4 Status**: Unformalized (未形式化).

## Delta Against Prior Baselines
| Degree $d$ | R398 (unrestricted) | `a2500d42` | R414 (induced-$H_7$-free) | R415 (induced-$H_7$-free) | Gain vs. R398 |
|---|---|---|---|---|---|
| $d = 3$ | $23$ | $17$ | $13$ | **12** | $-11$ |
| $d = 4$ | $31$ | — | $20$ | **15** | $-16$ |
| $d = 5$ | $38$ | — | $29$ ($5$-chain-free) | **18** (all chains) | $-20$ |
| $d = 6$ | $46$ | — | open ($\phi_6$ plateau) | **21** (all chains) | $-25$ |
| $d = 7$ | $53$ | — | open | **24** (all chains) | $-29$ |
| all $d \ge 3$ | $4d + \lceil 2\sqrt{d(3d+1)} \rceil$ | — | — | **$3d + 3$** | $> 2.48\times$ |

## Explicitly Open Boundaries
- Induced-$H_7$-free $H$ below $p, q = 3d + 3$ for $d \ge 3$.
- Unrestricted $\Delta(H) \le 3$ below $p, q = 18$ and unrestricted $\Delta(H) \le d$ ($d \ge 4$) below $4d + \lceil 2\sqrt{d(3d+1)} \rceil$.
- Existence or nonexistence of weighted counterexamples in $\Delta(H) \in \{4, 5, 6\}$.
- General Woodall's Conjecture.
