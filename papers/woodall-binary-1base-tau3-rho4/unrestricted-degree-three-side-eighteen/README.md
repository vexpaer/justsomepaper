# Unrestricted Degree-Three Weighted Dijoin Packing at Side Size 18 (R413)

- **Author**: Ximing Wang (`South China University of Technology`)
- **Date**: December 26, 2026
- **Lean 4 Formalization Status**: **Unformalized (未形式化)** — no Lean formalization or Lean CI badge is claimed.
- **Target**: Woodall's Conjecture (1976) & Weighted Edmonds–Giles (1977) on direct $S \to T$ complete bipartite cluster-deletion digraphs $D = \vec{K}_{p,q} - H$ with arbitrary nonempty vertex clusters, **unrestricted** $\Delta(H) \le 3$ (allowing induced $H_7$, 6-edge chains, $K_{2,3}$, $K_{3,3}$), $p, q \ge 18$, and arbitrary nonnegative integer arc weights.

## Main Result & Key Repairs Over Prior Baselines

**Theorem 1.** For all $p, q \ge 18$, all unrestricted $\Delta(H) \le 3$, all nonempty cluster blow-ups, and all nonnegative integer arc weights $w : A \to \mathbb{Z}_{\ge 0}$, $\nu(D, w) = \tau(D, w)$ holds, with a deterministic polynomial-time algorithm in $|V(D)| + \sum_e w(e)$.

This removes the induced-$H_7$-free hypothesis from merged baseline `a2500d42` ($p, q \ge 17$) and strictly improves the prior unrestricted threshold $p, q \ge 23$ at $d = 3$, resolving both exact gaps flagged in `a2500d42/PRIORITY.md`:
1. **Six-edge common-edge chains**: Fully integrated into Lemma 4 (Blue–Blue elimination) alongside the 4-member $H_7$ diamond, with a tightened $\mathcal{N}_{\mathrm{Red}}(e_1) = \emptyset$ proof via $P_{u_1} \subseteq S_{i_2} \cup T_{j_1}$ covering both $C_0 = K$ and $C_0 = M_a$.
2. **Red–Blue residual $M_1 \in \mathcal{N}_{\mathrm{Blue}}(e_2)$ case**: Proposition 1 exhibits an explicit $\tau = 3$ $H_7$ plateau proving that max-$|A|$-only swaps genuinely stall at $\Psi_3 = (2, 3, 0)$ when $\mathcal{N}_{\mathrm{Blue}}(e_2) = \{M_\vee, M_1\}$. Lemma 5 then closes all subsets of $\{M_\vee, M_1, M_2\}$: proving $(M_\vee, \mathrm{Red}) \in \mathcal{F}(e_2)$ unconditionally, ruling out $\{M_1, M_2\}$ directly, ruling out $\{M_\vee, M_2\}$ via $S_3$, and ruling out $\{M_\vee, M_1\}$ via $|E_{M_\vee} \cap c^{-1}(\mathrm{Blue})| = 1 \implies \tau \ge 3$ and a deterministic third-color pivot on $(M_\vee, \mathrm{Red})$ (using Lemma 1(2), $\mathcal{N}_{\mathrm{Red}}(g) = \varnothing$).

## Verification & Contents

Run the standalone pure-Python standard-library audit script:

```bash
python3 verify_r413_delta3_unrestricted.py
```

- `paper.pdf`: Compiled audited manuscript (Ximing Wang, SCUT).
- `paper.tex`: Full LaTeX source.
- `verify_r413_delta3_unrestricted.py`: Pure-Python stdlib verification script (fixed seed `20261226`, `0.32s`, 5/5 PASS).
- `verify.log`: Recorded 5/5 PASS audit output.
- `PRIORITY.md`: Scope boundaries and baseline reconciliation.
- `SHA256SUMS.txt`: File integrity checksums.

Independent replay: `python3 independent.py` checks 155,417 deleted-rectangle and star shores, 725 packings, 2,177 dijoins, 550 repairs and 1,104 candidate swaps, using three seeds plus the plateau fixtures. All passed. This does not solve general Woodall or the weighted conjecture.
