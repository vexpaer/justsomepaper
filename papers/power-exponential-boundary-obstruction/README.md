# Boundary obstruction for Coronel–Huancas power-exponential inequalities

**Scope:** Conjecture 3.3 and the general-n assertion in Theorem 1.4 of [Coronel–Huancas (2014)](https://doi.org/10.1186/1029-242X-2014-509). [Matejíčka (2016)](https://doi.org/10.1186/s13660-016-1092-2) has prior counterexamples to Conjectures 3.1 and 3.2 and the associated Lemma 3.1. No priority claim for those. Provisional priority for the following boundary result only.

## Theorem
For n>=2, n product_i x_i^(r x_i) >= sum_i (product_j x_j)^(r x_i) on (0,1]^n fails for r>e log(n/(n-1)). In particular it fails for r=2 for every n>=2, and for r=1 for every n>=4.

Proof: take x_1=e^(-1), x_2=...=x_n=t in (0,1). As t tends to zero, the left side tends to n exp(-r/e) because t log t tends to zero. Let P=e^(-1)t^(n-1); the first term P^(r/e) tends to zero while the remaining n-1 terms P^(rt) tend to one. The right side tends to n-1. The strict hypothesis is exactly n exp(-r/e)<n-1, so continuity gives a counterexample for sufficiently small t. For r=2 the hypothesis holds at n=2; for r=1 it holds at n=4 and thereafter by monotonicity. The n=3, r=1 case is not settled by this argument.

The source contains additional rational examples and non-original results. Its Lean export was not independently compiled; no Lean priority claim for the full boundary theorem. AI-assisted research (Gemini) and scoped review (ChatGPT).

[Original Drive archive](https://drive.google.com/drive/folders/1r-Erc0efYYCBf7xxT24FNOVbre910D-w).

## Lean 4 verification status

The shared [scoped Lean replay](https://github.com/vexpaer/justsomepaper/actions/runs/46648916332/job/142647479890) is now configured for this export (Lean 4.33.1 / Mathlib). The current build fails at multiple real-power rewrites, witness-product calculations, and asymptotic bounds; the four advertised disproof declarations still depend on `sorryAx` in Lean's error-recovery output. The export contains no literal `sorry`, but it is not kernel-verified and no Lean result is claimed.
