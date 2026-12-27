# Borcea's p=1 Mean Deviation Conjecture — Full Lean 4 Verification

**Status: full end-to-end unconditional Lean 4.36.0 verified (`BorceaP1.lean`, [CI run 52056968760](https://github.com/vexpaer/justsomepaper/actions/runs/52056968760)).**

The target is the inequality `|a - ζ| ≤ σ₁(P)` for a critical point ζ associated with each root a of every complex polynomial P of degree n ≥ 10^3500, where σ₁(P) is the minimum mean distance of the roots to a complex center, together with the simultaneous p-variance inequalities for all 1 ≤ p ≤ ∞.

The rewritten [manuscript](paper.tex) supplies purely analytic arguments for the small, compact, and large offset ranges without floating-point or interval-certificate dependencies. The [complete Lean 4.36.0 formalization](lean/BorceaP1.lean) (18,430 lines) unconditionally proves the full asymptotic main theorem (`BorceaP1.borcea_p1_asymptotic_mean_deviation`), all three offset regimes (`thm_small_normalized`, `thm_compact_normalized`, `thm_large_normalized`), and the simultaneous $1 \le p \le \infty$ corollary (`BorceaP1.borcea_p_variance_asymptotic`). In [CI run 52056968760](https://github.com/vexpaer/justsomepaper/actions/runs/52056968760) (commit `765ee77bebb83de44c3f565f4fd90b3bfb118973`), `lake build` and `lake env lean BorceaP1.lean` passed with 0 errors, 0 `sorry`/`admit`/custom `axiom`, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.

- [Paper](paper.tex)
- [Repair and verification audit](REPAIR.md)
- [Complete Lean 4 source](lean/BorceaP1.lean)
- [Priority assessment](PRIORITY.md) and [rating](RATING.md)
- [Legacy diagnostics](verify/): retained for historical reproducibility of the earlier numerical approach; not used by the current analytic proof or Lean formalization.

Build and verify the Lean module using:

```bash
cd lean
lake update
lake exe cache get
lake build
lake env lean BorceaP1.lean
```
