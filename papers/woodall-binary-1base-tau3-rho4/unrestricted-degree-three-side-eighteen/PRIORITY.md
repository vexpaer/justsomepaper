# Scope, Baselines, and Priority Notes (R413)

- **Author**: Ximing Wang (`South China University of Technology`)
- **Date**: December 26, 2026
- **Lean 4 Formalization Status**: **Unformalized (未形式化)**.
- **Priority / Governance Note**: This package is the independently audited revision. No global priority claim ("first known") is asserted here; formal priority checks and any repository merge decisions are owned by `dot`.

## Prior Baselines Credited (`vexpaer/justsomepaper`)

- **`a2500d424b2d3d472318fcc958b38e41a059fff4` (`E/89`, R411 repaired scope)**: Proved $\Delta(H) \le 3$, **induced $H_7$-free**, $p, q \ge 17$ weighted packing, and symmetry-free Schrijver 3-path/4-shore architecture minimum deletion degree $7$. Explicitly identified the two gaps in the earlier R411 unrestricted draft: (i) omission of 6-edge common-edge chains and (ii) omission of $M_1 \in \mathcal{N}_{\mathrm{Blue}}(e_2)$ in the Red–Blue residual step.
- **Earlier unrestricted cutoff (`R398`)**: $p, q \ge 4d + \lceil 2\sqrt{d(3d+1)} \rceil$, giving $p, q \ge 23$ at $d = 3$.
- **Degree-two baselines**: `fbe4a295` ($\Delta(H) \le 2, p,q \ge 5$), `e598a8c0` (67/132 small-side templates), and merged R412 (`8eb9b768`) (unconditional $\Delta(H) \le 2$ for all $p, q \ge 1$).

## Exact Scope Closed by R413

- Proves $\nu(D, w) = \tau(D, w)$ deterministically for **unrestricted $\Delta(H) \le 3$** (including arbitrary induced $H_7$, 6-edge chains, $K_{2,3}$, $K_{3,3}$) at **$p, q \ge 18$**, all nonempty cluster blow-ups, and all nonnegative integer arc weights.
- Exhibits the exact $\tau = 3$ $H_7$ $\Psi_3$-plateau for max-$|A|$-only swaps (Proposition 1) and resolves it via the $(M_\vee, \mathrm{Red})$ third-color pivot (Lemma 1(2), Lemma 4(b), Lemma 5 Step 3(3)).

## Explicitly Open / Out of Scope

- General unweighted Woodall's conjecture (1976).
- Unrestricted $\Delta(H) \le 3$ with induced $H_7$ at $p, q \le 17$.
- Higher deletion degrees $\Delta(H) \ge 4$ at small side sizes (below the $4d + \lceil 2\sqrt{d(3d+1)} \rceil$ threshold).
- Lean 4 formalization (not performed).

## Independent audit
The complete proof was checked against the precise degree-three overlap, common-edge-chain, H7 diamond, and Red–Blue residual cases. The original source is refined to justify the dicut reduction, alternating-path backwards uniqueness and capacity-copy interpretation. In the literature, [Abdi–Cornuéjols–Zlatin (2024)](https://doi.org/10.1137/22M1506511) proves results in terms of a different weighted degree parameter, not this arbitrary-weight clustered deletion bound. No claim of exhaustive global priority. 155,417 direct shores, 725 packings/2,177 dijoins, 550 repairs and 1,104 candidate swaps passed an independent fixture replay. Prior E/89 rating retained; no Lean.
