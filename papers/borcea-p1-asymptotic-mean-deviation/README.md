# Borcea's p=1 Mean Deviation Conjecture — analytic repair candidate

**Status: revised analytic proof candidate, independent audit pending, partial Lean verification only.**

The target is the inequality `|a - ζ| ≤ σ₁(P)` for a critical point ζ associated with each root a of every complex polynomial P of degree n ≥ 10^3500, where σ₁(P) is the minimum mean distance of the roots to a complex center. If established, this implies the corresponding p-variance inequalities for all p ≥ 1.

The rewritten [manuscript](paper.tex) supplies analytic arguments for the small, compact and large offset ranges and replaces the earlier floating-point certificate dependencies. See [REPAIR.md](REPAIR.md) for the exact audit and formalization status. The [verified partial Lean core](lean/BorceaP1.lean) covers scalar inequalities, chord estimates and root-deletion entropy bounds; [CI run 48066786951](https://github.com/vexpaer/justsomepaper/actions/runs/48066786951) passed for the stated revision. Later changes must be checked separately. The original polynomial theorem is not yet Lean-verified.

- [Paper](paper.tex)
- [Repair and remaining obligations](REPAIR.md)
- [Partial Lean source](lean/BorceaP1.lean)
- [Historical priority assessment](PRIORITY.md) and [historical rating](RATING.md): provisional, pending the revised proof audit.
- [Legacy diagnostics](verify/): retained for reproducibility of the earlier approach; not part of the current analytic proof.

Build the partial Lean module using:

```bash
cd lean
lake update
lake exe cache get
lake build
```

Do not interpret successful partial Lean CI or legacy diagnostic output as certification of the main theorem.
