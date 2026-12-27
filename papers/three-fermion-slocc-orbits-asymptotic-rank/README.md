# Asymptotic Rank and Asymptotic SLOCC Irreversibility Across the Three-Fermion Entanglement Classification

**Author:** Ximing Wang  
**Status:** Provisional original manuscript · **未形式化 (Unformalized — no Lean 4 formalization)** · O.W.L. **🐈 E — 80/100 (provisional)**

## Overview

This paper determines unconditional super-flattening asymptotic tensor rank lower bounds $\widetilde{R}_{\mathbb{F}}(\Phi) > d$ and strict asymptotic SLOCC irreversibility $\widetilde{Q}_{\mathbb{C}}(\Phi) \le F_\theta(\Phi) \le d < \widetilde{R}_{\mathbb{C}}(\Phi)$ across the classical classification of three-fermion pure quantum states $|\Psi\rangle \in \bigwedge^3 \mathbb{F}^d$ (Schouten 1931; Gurevich 1934/1935/1964; Vinberg–Élashvili 1978; Djoković 1983; Lévay–Vrana 2008; Vrana–Lévay 2009; Sárosi–Lévay 2014).

All lower bounds rely **solely** on the Euclidean spectral point $\phi_* \in \Delta(\mathbb{F}, 3)$ of OpenAI Preprint 379 (Nov. 24, 2026) with $\omega_{\phi_*} \ge 9/4$ and rectangular matrix multiplication exponent $\phi_*(\langle q^t, q^{(1-t)/2}, q^{(1-t)/2}\rangle) \ge q^{(2-3t)^2/(4(1-2t))}$ ($0 < t \le 1/3$).

## Main Results

1. **Theorem 1 (Universal Pfaffian-Slice & Skew-Symmetrization Lifting).**
   - *(a)* Every odd-dimensional $\Phi \in \bigwedge^3 \mathbb{F}^{2k+1}$ ($k \ge 1$) admitting a rank-$2k$ contraction $\iota_{v^*}(\Phi)$ degenerates in one step to $T_{\mathrm{skewcw},2k}$ and satisfies $\widetilde{R}_{\mathbb{F}}(\Phi) > 2k+1$.
   - *(b)* For any $T \in \mathbb{F}^{n_1}\otimes \mathbb{F}^{n_2}\otimes \mathbb{F}^{n_3}$, its skew-symmetrization $\mathcal{A}(T) = \sum_{\pi \in S_3} \operatorname{sgn}(\pi)\,\pi\cdot T \in \bigwedge^3 \mathbb{F}^{n_1+n_2+n_3}$ satisfies $\bar{\phi}_*(\mathcal{A}(T)) \ge 3\,\bar{\phi}_*(T)$. Taking $T = \langle m,m,m\rangle$ ($d = 3m^2$) produces explicit maximally mixed states $|\mathcal{A}_m\rangle \in \bigwedge^3 \mathbb{C}^{3m^2}$ with $\rho_A = \rho_B = \rho_C = d^{-1}I_d$, $F_\theta = d$, $\widetilde{R}_{\mathbb{F}}(|\mathcal{A}_m\rangle) \ge 3m^{9/4} = 3^{-1/8} d^{9/8}$, and unbounded polynomial asymptotic SLOCC irreversibility $\widetilde{R}_{\mathbb{C}}/\widetilde{Q}_{\mathbb{C}} \ge 3^{-1/8} d^{1/8} \to \infty$ (extending to Zariski-generic states in $\bigwedge^3 \mathbb{C}^d$ for all $d \ge 3$).

2. **Theorem 2 (Complete Exhaustive Classification for All $d \le 7$).** Every concise three-fermion SLOCC orbit in $\bigwedge^3 \mathbb{C}^d$ for $d \le 7$ (all 9 concise orbits across $d \in \{3,5,6,7\}$, including the 6-mode $W$-type Orbit IV $\cong W_3 \boxtimes |A_3\rangle$ with $\ge 9\cdot 2^{-7/12} \approx 6.00678 > 6$, and all 5 concise 7-mode orbits VI–X topped by the $G_2$-invariant octonionic Fano state $|\Phi_{G_2}\rangle$ with $\rho_A = I_7/7$, $F_\theta = 7$, and $\widetilde{R}_{\mathbb{F}} \ge 3\cdot 2^{-2/3} 6^{3/4} \approx 7.24516 > 7$) satisfies $\widetilde{Q}_{\mathbb{C}} \le d < \widetilde{R}_{\mathbb{C}}$.

3. **Theorem 3 (Eight Modes $\bigwedge^3 \mathbb{C}^8$: 11 of 13 Concise Orbits).** Explicit integer weight degenerations separate all 8 orbits XVI–XXIII via XVI $\cong |A_3\rangle \oplus T_{\mathrm{skewcw},4}$ ($\ge 8.52378 > 8$) and all 3 orbits XIII–XV via XIII $\cong \mathcal{A}(\langle 2,2,1\rangle)$ ($\ge 6\sqrt{2} \approx 8.48528 > 8$). The two deepest nilpotent orbits XI and XII remain honestly open (a 5-group tight laser witness yields $\ge 7.79972$).

4. **Theorem 4 (Nine Modes $\bigwedge^3 \mathbb{C}^9$: All 6 Non-Nilpotent Vinberg–Élashvili $E_8$ Families).** Every semisimple $Q_0(a,b,c,d) = a q_1 + b q_2 + c q_3 + d q_4 \ne 0$ has exact maximally mixed marginals $\rho_A = \rho_B = \rho_C = \frac{1}{9}I_9$ and $F_\theta = 9$. Every non-nilpotent $P = Q + R \unrhd Q \cong Q_0$ either lies on the $|A_3\rangle^{\oplus 3}$ orbit (including all 9 cube-root loci $(1,\omega^r,-\omega^s,0)$, explicitly unitarily diagonalized) giving $\ge 9\cdot 2^{1/12} \approx 9.53517 > 9$, or admits a rank-8 contraction certified by four exact symbolic determinants and the $S_4$ action of $\mathrm{GL}_2(\mathbb{F}_3)$, giving $P \unrhd T_{\mathrm{skewcw},8}$ and $\widetilde{R}_{\mathbb{C}}(P) \ge 9.09278 > 9$ (certified at $t = 17/125$).

## Verification & Files

- `paper.tex` — Complete LaTeX manuscript (8 pages; compiles cleanly with `pdflatex`, 0 errors).
- `verify_round20.py` — Independent SymPy + 60-digit `mpmath` + NumPy verification suite (all 4 suites PASS: exact determinants, $\mathrm{GL}_2(\mathbb{F}_3)$ $S_4$ action, unitary diagonalization of all 9 cube-root loci, integer weight degenerations for $d=8$, exact maximally mixed marginals for $|\Phi_{G_2}\rangle$, $Q_0(a,b,c,d)$, and $|\mathcal{A}(\langle 2,2,2\rangle)\rangle$, and 60-digit bounds).
- `CITATION.cff` — Citation metadata.

**Formalization status:** 未形式化 (Unformalized). No Lean 4 code or Lean CI workflow is included or claimed.
