# R414: Laminar-Chain Kempe Packing for Induced-$H_7$-Free Bipartite Cluster Blocks in Woodall's Conjecture

- **Author**: Ximing Wang (South China University of Technology)
- **Date**: December 26, 2026
- **Track / Target**: Track 2 / G1-02 (`o2`) — Target #47 (Woodall's Conjecture 1976 & Weighted Edmonds–Giles 1977)
- **Lean 4 Formalization Status**: **Unformalized** (未形式化; no Lean CI badge claimed)
- **Status**: Independently audited and strengthened; no Lean proof.

## Main Result

Deterministic polynomial-time weighted dijoin packing ($\nu(D, w) = \tau(D, w)$) for direct $S \to T$ bipartite cluster-deletion digraphs $D = \vec{K}_{p,q} - H$ with arbitrary nonempty vertex clusters ($|S_i|, |T_j| \ge 1$), arbitrary nonnegative integer arc weights $w : A(D) \to \mathbb{Z}_{\ge 0}$, and induced-$H_7$-free $H$ of maximum degree $\Delta(H) \le d$:

- **$d = 3$ (induced-$H_7$-free)**: $p, q \ge \mathbf{12}$ (improves merged baseline `a2500d42`'s $p, q \ge 17$ by $5$ clusters).
- **$d = 4$ (induced-$H_7$-free)**: $p, q \ge \mathbf{15}$ (improves prior unrestricted $d = 4$ threshold $p, q \ge 31$ of R398 by $16$ clusters, permitting $C_4, K_{2,3}, K_{3,3}, K_{3,4}, K_{4,4}$, and $4$-member biclique chains).
- **Every $d\ge5$ (induced-$H_7$-free, $5$-chain-free)**: $p,q\ge3d+3$; the $d=5$ threshold is 18, $d=6$ is 21, and $d=7$ is 24.

## Core Proof Architecture

1. **Classical Laminar-Chain Equivalence (Amilhastre, Vilarem and Janssen 1998, Theorem 3.1)**: $H$ is induced-$H_7$-free $\iff$ every common-edge maximal-biclique set $\mathcal{Q}(i^*, j^*)$ is a totally ordered inclusion chain (length $\le d$) $\iff$ $\{A : (A,B) \in \mathcal{M}(H),\, j^* \in B\}$ is a laminar family on $N_H(j^*)$.
2. **General Induced-$H_7$-Free Structural Lemmas (Section 4)**:
   - Unconditional No-Red-Blocker ($\mathcal{N}_{\mathrm{Red}}(e) = \varnothing$) and Same-Swap Co-Blocker Comparability for $p, q \ge 2d + 2$;
   - Both-Sides Overlap for Opposite Swaps for $p, q \ge 3d + 3$;
   - Laminar-Chain Triple Intersection for $p, q \ge 3d + 3$ ($12$ at $d=3$, $15$ at $d=4$, $18$ at $d=5$).
3. **Same-Side Elimination and global rank potential**: every maximal biclique chain shares an edge, so 5-chain-free implies global height ≤4. Let ℓ(C) be longest-chain rank, and use the fixed four-rank tent function (1,2,2,1), not raw shore sizes. This proves the result uniformly for arbitrary deletion degree d.
4. **Uniform polynomial algorithm**: every closed left shore is an intersection of at most four target neighborhoods. Enumerate these O(q^4) candidates and compute ranks by dynamic programming. There are at most 4|H| maximal bicliques, so at most O(τ²|H|²+1) potential-decreasing swaps. Polynomial in the explicit capacity-copy expansion.

## Files Included

- `paper.pdf` — Compiled 10-page manuscript (0 errors, 0 warnings, 0 hbox issues).
- `paper.tex` — Complete LaTeX source.
- `verify_r414_laminar_chain_packing.py` — Standalone zero-dependency Python 3 verification script (seed `20261226`).
- `verify.log` — Verification output (4/4 suites passed , 0 errors, 0 stalls).
- `PRIORITY.md` — Priority, novelty, baseline comparison, and open boundaries.
- `SHA256SUMS.txt` — SHA-256 checksums of all package files.

## Reproducing Verification

```bash
python3 verify_r414_laminar_chain_packing.py
```

Independent sharpening: the original 13,20,29 bounds first become 12,15,18. The global four-rank method then removes any upper bound on d for the domino-free, 5-chain-free class. Classical domino-free maximal-biclique characterization explicitly credited. The widened d=6,7 staircase fixtures have true degree d and nontrivial differences between actual shore cardinalities and ranks.

Independent full replay: 1,575,714 direct deleted-rectangle/star shores, 459 packings (1,377 dijoins), 308 decreasing repairs, 630 candidate swaps, and all 65,536 labelled 4×4 domino/chain equivalence checks passed. Both set-based and bit-mask shore replays gave identical counts. Primary verifier: 51 packings (153 dijoins) and 102 adversarial forced-bad fixtures at exact boundary for d=3,4,5,6,7, all passed; each generated graph crosschecked polynomial enumeration against exhaustive enumeration.
