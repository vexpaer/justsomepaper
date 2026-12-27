# OEIS A395523: Complete Resolution & Lean 4 Formalization of Jianing Song's Conjecture 2

**Author:** Ximing Wang.  
**Date:** November 27, 2026  
**Target Conjecture:** [OEIS A395523](https://oeis.org/A395523) (Jianing Song, Apr 27, 2026), Conjecture 2

## Main Results

Let $F : \mathbb{Z} \to \mathbb{Z}$ be the bilateral Fibonacci sequence ([OEIS A000045](https://oeis.org/A000045)) and $a(n)$ the minimal positive eventual period of $\{F^{(m)} \bmod n\}_{m \ge 1}$.

1. **Conjecture 2 of OEIS A395523 (`conjecture2_A395523`, `conjecture2_A395523_minimal`, `conjecture2_A395523_Z`):**  
   For every divisor $d \mid 24$ and every $e \ge 1$, $p$ is an eventual period of $\{F^{(m)} \bmod (d \cdot 5^e)\}$ (both on $\mathbb{N}$ and bilaterally on $\mathbb{Z}$) if and only if $4 \cdot 5^{e-1} \mid p$. In particular, $a(d \cdot 5^e) = 4 \cdot 5^{e-1}$ with uniform preperiod $m_0 = 4$.
2. **Companion $e = 0$ Classification (`period_div_24`, `period_div_24_Z`):**  
   For every divisor $d \mid 24$, $a(d) = 1$ when $d \in \{1, 2, 4\}$ and $a(d) = 2$ when $d \in \{3, 6, 8, 12, 24\}$.

## Included Files

- `395523.lean` — Complete, self-contained Lean 4 + Mathlib formalization (`lake build` 0 errors, 0 warnings, 0 `sorry`; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).
- `oeis_a395523_paper.tex` — Publication-ready English LaTeX source.
- `oeis_a395523_paper.pdf` — Compiled PDF (LuaLaTeX, 3 passes, 0 warnings/errors).
- `README.md` — This file.

## Verification

```bash
lake build FormalConjectures.OEIS.«395523»
```


## Reproducible audit (December 22, 2026)

The December 22 verification used exact finite functional graphs modulo 24*5^e for e=0–6 (468,744 states across seven graphs). Fibonacci pair periodicity was verified modulo each modulus, so every integer input is represented. Cycles were exhaustively traversed and their projected word periods combined by lcm; all 56 divisor/exponent cases passed, including 42 values in the public [b-file](https://oeis.org/A395523/b395523.txt). The maximum transient depth in each graph was four. The [CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46109710483) successfully audited eight named declarations in Lean 4.33.1. Source blob `bc1c2b79458564ec91447f06654e09f39219b32f` is identical on the release, CI commit and current branch. This verifies finite cases independently and confirms the earlier formal-check receipt, not a new proof of Conjecture 1.

Run `python audit_a395523.py b395523.txt` with the original b-file downloaded from OEIS. The shared CI checkout was `670025e4e00f39c349112dcd7c012c5a868437bc`; the build script pins Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` and allows only propext, Classical.choice and Quot.sound in the named theorem audit. No new OEIS edit was submitted during this verification.

## Fiber dynamics supplement (December 25, 2026)

[Fiber covering, exact transient and projected image distributions](FIBER-DYNAMICS.md) derive an all-e corollary of the original affine-fiber theorem. The companion [exact audit](VERIFY-FIBER-DYNAMICS.py) checks 468,744 states and 80 matrix lifting congruences. This supplementary result has not been separately formalized; the original Lean proof and OEIS submission status are unchanged.


## Complete cycle spectrum (December 26, 2026)

December 26: exact all-level individual cycle periods and cycle multiplicities over the mod-24 attractor; 949e−3304 cycles and 771 fixed vertices for e≥5. Rowland–Yassawi twisted interpolation and prior fiber proof credited; new displacement valuation and period-growth arguments. 2,343,744 residue-map vertices, 488,280 individual attractor periods, 6,325 fast-doubling displacement checks through e=80 PASS. New theorem not Lean-verified; previous verified Conjecture 2 unchanged, Conjecture 1 not solved, OEIS proposed status unchanged. Scoped project reassessment P/53.

[New proof](CYCLE-SPECTRUM.md) · [Verifier](VERIFY-CYCLE-SPECTRUM.py) · [Audit](cycle-audit.log) · [Rating](RATING.md)
