# A41 v1.0.0 — Unconditional quadratic lower bound for permutation-invariant qubit codes (Improved partial advance)

This is an **Improved partial advance** on [Open Quantum Problem A41](https://openquantumproblems.com/p/A41), **not a solution of A41**.

The manuscript proves
\[
n_{\min}(d)\ge\frac38 d^2
\]
for every permutation-invariant qubit code (\(K=2\)) and every \(d\ge 2\), and the sharper bound
\[
n_{\min}(d)\ge\bigl\lfloor 1.58\bigl(\lfloor(d-1)/2\rfloor+1\bigr)^2\bigr\rfloor
\]
for all \(d\ge 5\) (asymptotically about \(0.395d^2\)). This settles official residual sub-goal 2 (\(n_{\min}\ge c\cdot d^2\) for an explicit \(c>0\)). Equivalently, every single-logical-qubit PI code satisfies \(d=O(\sqrt{n})\). The exact conjectured formula \(\lceil(3d^2+1)/4\rceil\) and the associated construction family remain open.

The Lean 4.33.1 package `A41PICodes` is reported to build with 0 `sorry` and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The main theorems are **conditional** on three explicit hypotheses: `SU2MacWilliamsFeasible`, the quantum Singleton bound, and `CPTwirlingNonneg`. Do not describe the formalization as an unconditional machine-checked solution of A41.

A ChatGPT first-publication review judged the analytic \(\Omega(d^2)\) bound provisionally first, and the Lean formalization first but only as a conditional formalization (Accept with minor corrections; `verify_a41.py` 6/6). Yuxuan (Vincent) Zhang posted a public research record on 10 November 2026 asserting \(n_{\min}(5)=19\); that record has not been externally reviewed and has no Lean formalization.

v1.0 manuscript corrections relative to the Drive originals: bibliography titles of arXiv:2604.16023 and arXiv:2610.00561 corrected; Teixeira arXiv:2605.15372 cited; “good-qLDPC no-go” wording replaced by the single-logical-qubit statement \(d=O(\sqrt{n})\).

Attach a paper-only ZIP plus the PDF, following [PUBLICATION.md](https://github.com/vexpaer/justsomepaper/blob/main/PUBLICATION.md). After the GitHub release exists, move the working Drive folder into the existing archive and add one log row; do not archive beforehand.
