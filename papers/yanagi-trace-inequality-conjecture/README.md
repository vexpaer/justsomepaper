# Disproof of Yanagi's conjecture on left–right multiplication trace inequalities for density matrices

**Author:** Ximing Wang.

This directory contains a manuscript that disproves Kenjiro Yanagi's 2018 conjecture (restated as open in 2024) on trace inequalities for left–right multiplication superoperators acting on strictly positive definite density matrices, together with a *partial* Lean 4 formalization of selected algebraic and spectral calculations.

The official statement, for all $n \ge 3$ and all strictly positive definite density matrices $A,B \in M_{n,+,1}(\mathbb{C})$, was

$$
\operatorname{Tr}\bigl[|L_A-R_B|I_n\bigr] \le \operatorname{Tr}\bigl[|A-B|\bigr].
$$

Sources: Yanagi, *Linear and Nonlinear Analysis* 4(3) (2018), 361–370, Remark 2.1(2), [PDF](http://yokohamapublishers.jp/online-p/LNA/vol4/lnav4n3p361.pdf); Yanagi, *Kenkyū Kiyō* No. 98, Nihon University (March 2024), 71–83, Remark 2.5(3), [PDF](https://www.eco.nihon-u.ac.jp/wp-content/uploads/2024/03/98_11.pdf).

## Main mathematical results

1. **Theorem 1 ($n=2$)**. For equal-trace Hermitian $2\times 2$ matrices the inequality holds, and is equivalent to the exact identity
   $(\operatorname{Tr}|A-B|)^2 - (\operatorname{Tr}[|L_A-R_B|I_2])^2 = 16p(1-p)\min(s,r)^2$,
   with equality if and only if $[A,B]=0$. The identity is stronger than the original density-matrix setting: it does not require positive definiteness.
2. **Theorem 2 (disproof for all $n\ge 3$)**. An explicit family of strictly positive definite density matrices, beginning with the $3\times 3$ pair
   $A=\frac17\mathrm{diag}(4,2,1)$ and
   $B=\frac17\begin{pmatrix}2&1&0\\1&2&0\\0&0&3\end{pmatrix}$,
   satisfies
   $\operatorname{Tr}[|L_A-R_B|I_3]=5/7 > (2+2\sqrt{2})/7=\operatorname{Tr}|A-B|$.
   The same block pattern extends to every $n\ge 3$, giving
   $5/(n+4) > (2+2\sqrt{2})/(n+4)$.
3. **Theorem 3 (logarithmic unboundedness)**. There is no dimension-free constant $C>0$ for which the inequality holds in all dimensions: the ratio is $\Omega(\log n)$.

A ChatGPT Plus review (primary account, 2026-11-30, [conversation](https://chatgpt.com/c/6b0d3937-5828-83e9-b554-78ae59d2332d)) judged Theorems 1–3 of the manuscript mathematically correct, independently verified the $3\times 3$ counterexample, and found no earlier public resolution in a literature search through 2026-11-30 (including the 2018 and 2024 source papers, the 2020 IntechOpen chapter, later Yanagi q-uncertainty / ISITA 2024 / arXiv:2506.16850 / arXiv:2609.27426 papers, arXiv, zbMATH/MaRDI, Formal Conjectures, Palomar, Botnet, GitHub, and X). The 2020 IntechOpen examples are for general positive matrices and are not density-matrix counterexamples. Priority for the *proof* is therefore recorded as provisional. Private Drive files do not by themselves establish publication priority.

## Lean formalization status

The accompanying Lean 4 file is a **partial formalization draft**, not a Lean-verified proof of the original operator-trace theorems.

It formalizes:

- the two-dimensional *scalar* identity and inequality behind Theorem 1 (not the matrix / commutator formulation);
- the $3\times 3$ spectral calculations supporting the counterexample, together with a scalar inequality for the general-$n$ extension;
- two auxiliary lemmas used in the Theorem 3 argument (positive definiteness of a Cauchy perturbation, and a secular-root localization estimate).

It does **not** formalize the left–right superoperators $L_A,R_B$, the superoperator absolute value, or the full matrix-level statements of Theorems 1–3. There is no earlier public Lean proof of the full theorems in the review search; the formalization is still incomplete, so it is **not** recorded as a Lean first publication of those theorems.

The source contains no `sorry`, `admit`, or explicit `axiom`, but a successful `lake build` and `#print axioms` audit in this collection are provided only for the lemmas that are actually formalized. For Lean 4.33.1 / Mathlib (`0df444a`), the checked-in source includes small compile-time adjustments relative to the original draft: `noncomputable` markers on real-valued definitions, the Mathlib Chebyshev lemma `sq_sum_le_card_mul_sum_sq`, a `ring` form of the $n=2$ gap identity, and an inverse form of the $\sqrt{2}$ orthonormality calculation. These edits do not change the mathematical claims.

## Files

- [`Yanagi_Conjecture_Disproof.tex`](Yanagi_Conjecture_Disproof.tex) — manuscript
- [`Yanagi_Conjecture_Disproof.pdf`](Yanagi_Conjecture_Disproof.pdf) — compiled PDF
- [`YanagiConjectureDisproof.lean`](YanagiConjectureDisproof.lean) — partial Lean 4 source
- [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain) — Lean 4 / Mathlib project files

## Building

LaTeX:

```bash
lualatex -interaction=nonstopmode Yanagi_Conjecture_Disproof.tex
lualatex -interaction=nonstopmode Yanagi_Conjecture_Disproof.tex
```

Lean:

```bash
lake exe cache get
lake build YanagiConjectureDisproof
```

Lean CI: [yanagi-trace-inequality-conjecture-lean.yml](https://github.com/vexpaer/justsomepaper/actions/workflows/yanagi-trace-inequality-conjecture-lean.yml).

## Attribution

The conjecture is due to Kenjiro Yanagi (2018; restated 2024). This disproof and the partial Lean artifacts were produced in an AI-assisted research loop (Gemini manuscript and formalization draft; ChatGPT first-publication and mathematics review). A Lean build or GitHub release does not by itself establish novelty, peer review, or journal acceptance.
