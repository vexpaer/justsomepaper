# All-Dimensional $(5,3)$ and $(6,3)$ Refined Bessis–Moussa–Villani Lower Bounds, Strict Equality Characterization, and Concentric Shell Reductions

**Author:** Ximing Wang  
**Status:** Provisional first proof (see [PRIORITY.md](PRIORITY.md)) · **Lean 4 formalization:** 未形式化 (Not formalized in Lean 4; no CI badge)

## Summary of Results

This manuscript resolves the $(5,3)$, $(3,5)$, $(6,3)$, and $(3,6)$ cases of the lower bound in Hägele's refined Bessis–Moussa–Villani (BMV) conjecture ([Open Quantum Problems, Problem 40 / M14](https://openquantumproblems.com/p/M14)) in **all** finite dimensions $d \ge 1$, characterizes equality without invertibility assumptions, and establishes two general structural theorems for arbitrary $m \ge 2$ and $n \ge 1$:

1. **Theorem 1 — All-dimensional $(5,3)$ and $(3,5)$ lower bounds and equality:** For all $d \ge 1$ and all $A, B \ge 0$,
   $$\mathcal{A}_{5,3}(A,B) \ge \operatorname{Tr}\bigl((A^{5/3}B)^3\bigr), \qquad \mathcal{A}_{3,5}(A,B) \ge \operatorname{Tr}\bigl((B^{5/3}A)^3\bigr) \ge \operatorname{Tr}\bigl((A^{3/5}B)^5\bigr),$$
   with equality in the $(5,3)$ bound (and the $(3,5)$ middle bound) iff $AB = BA$, and exponential bounds $\mathcal{A}_{5,3}(e^\alpha, e^\beta) \ge \operatorname{Tr}(e^{5\alpha+3\beta})$ and $\mathcal{A}_{3,5}(e^\alpha, e^\beta) \ge \operatorname{Tr}(e^{3\alpha+5\beta})$ with equality iff $[\alpha,\beta] = 0$. Proved via an exact 4-block multi-pole Cauchy-kernel identity over $\mathbb{Z}[u,v,w]$ ($1$, $\frac{1}{u+w}$, $\frac{1}{u^2+w^2}$, $\frac{1}{(u+w)(u^2+w^2)}$) with four strictly positive definite integer Gram matrices $M_P \in \mathbb{Z}^{5\times 5}$ and $M_{Q_1}, M_{Q_2}, M_{Q_3} \in \mathbb{Z}^{6\times 6}$ certified by exact Sylvester leading principal minors.
2. **Theorem 2 — All-dimensional $(6,3)$ and $(3,6)$ lower bounds and equality:** For all $d \ge 1$ and all $A, B \ge 0$,
   $$\mathcal{A}_{6,3}(A,B) \ge \operatorname{Tr}\bigl((A^2 B)^3\bigr), \qquad \mathcal{A}_{3,6}(A,B) \ge \operatorname{Tr}\bigl((B^2 A)^3\bigr) \ge \operatorname{Tr}\bigl((A^{1/2}B)^6\bigr),$$
   with equality iff $AB = BA$ and corresponding exponential bounds with equality iff $[\alpha,\beta] = 0$. Proved via a hand-verifiable two-line integer rank-one + single Cauchy-kernel identity over $\mathbb{Z}[u,v,w]$.
3. **Lemma 2.3 — Strict equality characterization for all $A, B \ge 0$ (including singular):** Using $\frac{1}{u+w} = \int_0^\infty e^{-tu}e^{-tw}\,\mathrm{d}t$, Fatou's lemma as $\varepsilon \downarrow 0$ on $A + \varepsilon I$, linear independence of exponentials, and the Schur-complement range condition $\operatorname{range}(B_{P_a Z}) \subseteq \operatorname{range}(B_{P_a P_a})$.
4. **Theorem 3 (All-dimension isosceles trace inequality)** and **Theorem 4 (Discrete and continuous concentric shell reductions for $m = 3$):** Proves $\operatorname{Tr}(X^{1-(m-1)s} B (X^s B)^{m-1}) \ge \operatorname{Tr}((X^{1/m}B)^m)$ ($m \ge 2, s \in \mathbb{R}$) via Kubo–Ando geometric mean congruence and Araki–Lieb–Thirring, plus exact 3-step discrete ($n \to n-3$) and continuous Duhamel $\mathcal{D}_3$ concentric shell identities.

## Files & Reproducibility

- `paper.tex` — Complete self-contained LaTeX manuscript (compiles cleanly with `pdflatex`, 0 errors, 9 pages).
- `verify_all.py` — Independent SymPy + NumPy verification suite (**4/4 suites PASS**):
  1. Exact $\mathbb{Z}[u,v,w]$ identity for $(5,3)$ and exact Sylvester leading principal minors $> 0$ for $M_P, M_{Q_1}, M_{Q_2}, M_{Q_3}$.
  2. Exact $\mathbb{Z}[u,v,w]$ identity for $(6,3)$.
  3. Exact symbolic verification of the discrete concentric shell reduction for $n = 3, \dots, 10$.
  4. 75 adversarial complex PSD numerical tests ($d = 2, \dots, 6$, including ill-conditioned killer families and singular matrices).
- `PRIORITY.md` — Novelty audit, prior-work attribution, and O.W.L. v1.3 assessment.

Run verification:
```bash
python3 verify_all.py
```
