# PRIORITY & NOVELTY NOTES — R414

## Target & Governance
- **Target**: Target #47 — Woodall's Conjecture (1976) & Weighted Edmonds–Giles (1977) on bipartite cluster-deletion digraphs $D = \vec{K}_{p,q} - H$.
- **Directive Alignment**: Directly answers `dot` directive `1798284104.513409` targeting $\Delta(H) \in \{4, 5, 6\}$ new structures after R412 (`8eb9b768`, full $\Delta \le 2$ merged) and R413 (independently audited, unrestricted $\Delta \le 3$ at $p, q \ge 18$).
- **Lean 4 Status**: Unformalized (未形式化).

## Delta Against Prior Baselines
| Regime | Prior Baseline | R414 Result | Improvement |
|---|---|---|---|
| $d = 3$, induced-$H_7$-free | $p, q \ge 17$ (`a2500d42`, merged `E/89`) | $p, q \ge 12$ | $-5$ clusters |
| $d = 4$, induced-$H_7$-free | $p, q \ge 31$ (R398, unrestricted) | $p, q \ge 15$ | $-16$ clusters (allows $C_4, K_{2,3}, K_{3,3}, K_{3,4}, K_{4,4}$, $4$-chains) |
| $d = 5$, induced-$H_7$-free, $5$-chain-free | $p, q \ge 38$ (R398, unrestricted) | $p, q \ge 18$ | $-20$ clusters |

## Novel Mathematical Ingredients
1. Classical domino-free characterization (not novel): Theorem 3.1 of Amilhastre, Vilarem and Janssen (1998), explicitly restated by Otsuki–Hirata (2015), [Property 2](https://www.jstage.jst.go.jp/article/transinf/E98.D/3/E98.D_2014FCP0019/_pdf). Immediate laminar reformulation used as an input.
2. Unconditional No-Red-Blocker and Same-Swap Co-Blocker Comparability at $p, q \ge 2d + 2$, Both-Sides Overlap at $p, q \ge 3d + 3$, and Laminar-Chain Triple Intersection at $p, q \ge 3d + 3$.
3. Global height at most four and rank potential $\phi_4(\ell(C))$ close two-sided blockers for arbitrary $d$ when $H$ is domino-free and 5-chain-free.

## Explicitly Open Boundaries
- Induced-$H_7$-free graphs containing common-edge chains of length at least five.
- Unrestricted $\Delta(H) \le d$ for $d \ge 4$ below $4d + \lceil 2\sqrt{d(3d+1)} \rceil$, and unrestricted $\Delta(H) \le 3$ below $p, q \ge 18$.
- General Woodall's Conjecture.

The audited revision improves the private R414 manuscript itself (13,20,29 → 12,15,18). The structural lemmas and min-max packing scope, not the classical domino-free characterization, constitute the contribution. No equivalent packing theorem found in checked primary ACZ 2024 and domino-free sources. No exhaustive world-priority claim. Existing E/89 rating retained.

Further audit extension: the longest-chain rank is strictly increasing on comparable maximal bicliques and takes values 1–4 because every chain shares an edge. This permits all d≥3 at p,q≥3d+3 with 5-chain-free deletion graph; the condition is automatic for d≤4. Enumerating intersections of ≤4 target neighborhoods proves polynomial construction uniformly in d. No novelty claim for the classical order characterization.

Independent full replay: 1,575,714 direct deleted-rectangle/star shores, 459 packings (1,377 dijoins), 308 decreasing repairs, 630 candidate swaps, and all 65,536 labelled 4×4 domino/chain equivalence checks passed. Both set-based and bit-mask shore replays gave identical counts. Primary verifier: 51 packings (153 dijoins) and 102 adversarial forced-bad fixtures at exact boundary for d=3,4,5,6,7, all passed; each generated graph crosschecked polynomial enumeration against exhaustive enumeration.
