# Boundary obstruction for Coronel–Huancas power-exponential inequalities

**Author:** Ximing Wang.

**Scope:** Conjecture 3.3 and the general-n assertion in Theorem 1.4 of [Coronel–Huancas (2014)](https://doi.org/10.1186/1029-242X-2014-509). [Matejíčka (2016)](https://doi.org/10.1186/s13660-016-1092-2) has prior counterexamples to Conjectures 3.1 and 3.2 and the associated Lemma 3.1. No priority claim for those. Provisional priority for the following boundary result only.

## Theorem
For n>=2, n product_i x_i^(r x_i) >= sum_i (product_j x_j)^(r x_i) on (0,1]^n fails for r>e log(n/(n-1)). In particular it fails for r=2 for every n>=2, and for r=1 for every n>=4.

Proof: take x_1=e^(-1), x_2=...=x_n=t in (0,1). As t tends to zero, the left side tends to n exp(-r/e) because t log t tends to zero. Let P=e^(-1)t^(n-1); the first term P^(r/e) tends to zero while the remaining n-1 terms P^(rt) tend to one. The right side tends to n-1. The strict hypothesis is exactly n exp(-r/e)<n-1, so continuity gives a counterexample for sufficiently small t. For r=2 the hypothesis holds at n=2; for r=1 it holds at n=4 and thereafter by monotonicity. The n=3, r=1 case is not settled by this argument.

The source contains additional rational examples and non-original results.  AI-assisted research (Gemini) and scoped review (ChatGPT).

[Original Drive archive](https://drive.google.com/drive/folders/1r-Erc0efYYCBf7xxT24FNOVbre910D-w).

## Lean 4 verification status

Lean 4.33.1 and Mathlib v4.33.1 check `CoronelHuancas2014.boundary_obstruction`, the full strict-threshold theorem for all real exponents and all dimensions n ≥ 2. The proof gives a witness in (0,1]^n by comparing the limits of both sides at the right-hand boundary. Its dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The [scoped CI replay](https://github.com/vexpaer/justsomepaper/actions/workflows/scoped-extensions-lean-release.yml) also audits the four fixed-exponent results.
