# Asymmetric Laser Lower Bounds for Small Coppersmith–Winograd Tensors, Dicke States, and the Aharonov Singlet

- **Status:** Research paper (unformalized / 未形式化; Lean 4 formalization not claimed)
- **Verification:** Independent symbolic (`SymPy`) and 55-digit arbitrary-precision (`mpmath`) verification script `verify_cw_dicke_asymptotic_rank.py` (5/5 suites passing); the revised manuscript source has not been rebuilt here.
- **Dependencies:** Conditional on the matrix multiplication exponent $\omega_{\mathbb{F}} = 9/4$ and exact rectangular exponent formula $\Gamma_{\mathbb{F}}(K_3(a,b,c))$ of OpenAI Preprint 379 (Nov 24, 2026) and Zhou (`arXiv:2611.38525v3`, Dec 8, 2026).

## Main Results

[Tomar, Remark 7.2](https://hexagonmath.org/pdf/2612.00226v4#page=21) already gives the balanced small-CW bound, including the Dicke consequence over the complex numbers. The [laser audit](LASER-AUDIT.md) gives the exact phase proof, optimization over all three block fractions, and a stronger explicit asymmetric lower bound for every integer $q\ge 8$. No first claim is made for the original conjecture refutations.

1. **Universal All-$q$ Lower Bound & Phase Transition (Theorem 1.2):** For every integer $q \ge 2$, every field $\mathbb{F}$, and every $W_3$-glued $\mathrm{EPR}_q$ tensor $T \in (\mathbb{F}^{q+1})^{\otimes 3}$ (subsuming all small Coppersmith–Winograd tensors $\mathrm{cw}_q$, all skew-symmetric small CW tensors $T_{\mathrm{skewcw}, q}$ for even $q \ge 2$, and all paired CW tensors $C_q$):
   $$\widetilde{\mathrm{R}}_{\mathbb{F}}(T) \ge \sup_{0 < t \le 1/3} 2^{h(t)} q^{\frac{(2-3t)^2}{4(1-2t)}} \ge \max\!\left\{\frac{3}{2^{2/3}} q^{3/4},\; (q+1)\,q^{\frac{1}{4(q^2-1)}}\right\} > q + 1,$$
   with explicit gap $\widetilde{\mathrm{R}}_{\mathbb{F}}(T) - (q+1) > \frac{\ln q}{4(q-1)} > 0$ and a sharp first-order phase transition between $q = 7$ (symmetric $t = 1/3$ optimal) and $q = 8$ (symmetric bound drops below $q+1$ while the asymmetric rectangular regime persists for all $q \ge 8$).
2. **Dicke, Aharonov and the two-parameter family; strict SLOCC irreversibility (Theorem 1.3):** Both the 3-qutrit Dicke state $D_{(1,1,1),3}$ (LU-equivalent over $\mathbb{C}$ to $\mathrm{cw}_2$, $\mathrm{rk} = 4$) and the inequivalent 3-qutrit Aharonov singlet $|A_3\rangle = e_0 \wedge e_1 \wedge e_2 = T_{\mathrm{skewcw},2}$ ($\mathrm{rk} = 5$), as well as the entire two-parameter $3 \times 3 \times 3$ tight family $T_{\lambda, \mu}$ ($\lambda \in \mathbb{F}^\times, \mu \in \mathbb{F}$), satisfy $\widetilde{\mathrm{R}}_{\mathbb{F}} \ge 3 \cdot 2^{1/12} \approx 3.178389 > 3$. Since $\widetilde{\mathrm{Q}}_{\mathbb{F}} = F_\theta = 3$, this proves $\omega(\mathrm{GHZ}_3, D_{(1,1,1),3}) \ge 1 + \frac{1}{12\log_2 3} \approx 1.052577 > 1$ (refuting $\omega(\mathrm{GHZ}_3, D_{(1,1,1),3}) = 1$) and recovers a minimal-format counterexample to Strassen's asymptotic rank prediction.
3. **Refutation of Minimal Asymptotic Rank for $\det_3$ and $\mathrm{perm}_3$ (Theorem 1.4):** Via $\mathrm{polar}(\mathrm{perm}_3) = D_{(1,1,1),3}^{\otimes 2}$ and $\mathrm{polar}(\det_3) = |A_3\rangle^{\otimes 2}$ in $(\mathbb{F}^9)^{\otimes 3}$, both tensors satisfy $\widetilde{\mathrm{Q}}_{\mathbb{F}} = F_\theta = 9 < 9 \cdot 2^{1/6} \approx 10.102158 \le \widetilde{\mathrm{R}}_{\mathbb{F}}$, settling the minimal-asymptotic-rank questions of Conner–Gesmundo–Landsberg–Ventura (ITCS 2020 / *FoCM* 2022) in the negative.

## Files

- `LASER-AUDIT.md` — Exact optimization, stronger lower bound, and attribution
- `paper.tex` — Complete LaTeX manuscript
- `verify_cw_dicke_asymptotic_rank.py` — Independent SymPy + 55-digit `mpmath` verification script (5 suites)
- `CITATION.cff` — Citation metadata
