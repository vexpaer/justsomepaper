# R416: Unrestricted $\Delta(H) \le 3$ Weighted Dijoin Packing at $p, q \ge 12$ via Exact Biclique-Overlap Bounds and Two-Step $H_7$ Simultaneous Repair

- **Author**: Ximing Wang (South China University of Technology)
- **Target**: Target #47 — Woodall's Conjecture (1976) & Weighted Edmonds–Giles (1977)
- **Lean 4 Formalization Status**: **Unformalized (未形式化)** — no Lean CI badge claimed.
- **Archive Status**: Independently audited and repaired revision; no Lean.

## Main Result

Let $D = \vec{K}_{p,q} - H$ be a bipartite cluster-deletion digraph with arbitrary nonempty vertex clusters ($|S_i|, |T_j| \ge 1$) and arbitrary nonnegative integer arc weights $w : A(D) \to \mathbb{Z}_{\ge 0}$, where $H \subseteq [p] \times [q]$ is **unrestricted** with maximum degree $\Delta(H) \le 3$ (explicitly permitting induced $H_7$ subgraphs, $6$-edge biclique chains, $K_{2,3}$, and $K_{3,3}$). Whenever $p, q \ge 12$, the weighted dijoin packing number equals the minimum weighted dicut size:
$$\nu(D, w) = \tau(D, w),$$
computed deterministically in polynomial time ($O(\tau^2 p^2)$ canonical directed Kempe swaps).

### Threshold Improvement

- Slashes the merged unrestricted $\Delta(H) \le 3$ baseline **R413** (`0ea03e28`, $p, q \ge 18$) by **6 clusters** (and R398, $p, q \ge 23$, by **11 clusters**).
- Beats merged induced-$H_7$-free baseline `a2500d42` ($p, q \ge 17$) by **5 clusters** without any $H_7$-free hypothesis.
- Matches the induced-$H_7$-free $3d + 3 = 12$ bound of R414 (`ab4e3a75`) / R415 **unconditionally** for all $\Delta(H) \le 3$.

## Key Proof Components

1. **Exact Biclique-Overlap Clique Bound (Lemma 3.1)**: Every pairwise both-sides-overlapping family $\mathcal{F} \subseteq \mathcal{M}(H)$ in any $\Delta(H) \le 3$ graph satisfies $|\mathcal{F}| \le 4$.
2. **Size-Priority Unconditional No-Red-Blocker (Lemma 3.2, $p, q \ge 8$)**: Repairing $|A| \in \{3, 1\}$ before $|A| = 2$ forces $\mathcal{N}_{\mathrm{Red}}(e) = \varnothing$ unconditionally, including on $H_7$ wings $M_1, M_2$.
3. **Opposite-Swap Overlap & Unrestricted Triple Intersection (Lemma 3.3 & Theorem 3.4, $p, q \ge 12$)**: For each pair of distinct Blue arcs and one blocker from each of the swaps, the corresponding triple with $C_0$ lies in some common-edge family. The entire union is not assumed to have a common edge, eliminating non-nested escape blockers at $p, q \ge 12$.
4. **Forced Dual Bad Pair & Two-Step $H_7$ Simultaneous Repair (Lemmas 4.1–4.2)**: Whenever $(M_\vee, \mathrm{Red})$ stalls with $\mathcal{N}_{\mathrm{Blue}}(e_1) = \{M_1\}$ and $\mathcal{N}_{\mathrm{Blue}}(e_2) = \{M_2\}$, $(M_\wedge, \mathrm{Blue})$ is forced to already lie in $\mathrm{bad}(c)$, and a 2-step canonical swap sequence repairs both $(M_\wedge, \mathrm{Blue})$ and the corresponding newly Blue-bad wing simultaneously, strictly decreasing $|\mathrm{bad}(c)|$ by $\ge 1$ for all $\tau \ge 2$ (dualized for $M_\wedge$).

## Contents

- `paper.pdf`: Compiled 9-page manuscript (0 LaTeX warnings/hboxes).
- `paper.tex`: Standalone LaTeX source.
- `verify_r416_delta3_unrestricted_12.py`: Pure Python stdlib independent verification suite (seed `20261226`, all suites PASS).
- `verify.log`: Recorded output of the verification run.
- `PRIORITY.md`: Novelty, positioning, and baseline comparison notes.
- `SHA256SUMS.txt`: SHA-256 checksums of all package files.

The independent proof repairs two gaps in the original handoff. Pairwise triple intersection is used only pair by pair, not promoted to a global common edge: same-swap overlap and opposite blocker types suffice for the wing case. At either extreme all blocked swaps have exactly one blocker. A surplus-color arc at the forced dual bad cut crosses at least one original wing, allowing the first flip to be chosen accordingly, then the dual repair removes both Blue defects and adds at most one. This handles third-wing ambient configurations too, not just an isolated H7. No sharpness below 12 is claimed.

Independent replay: 71,769 direct shores, 564 packings, 1,680 dijoins, 413 repairs and 11,330 candidate swaps; exhaustive 41,503 labelled Δ≤3 4×4 deletion graphs have maximum overlap clique exactly four. Added four unit/blowup multi-wing H7 plateaus to original four, all eight repaired with two-step pivots. All passed.
