# Strict Separation of Negative-Type Ptolemaic Geometry from the SDP Ceiling on $J(7,3)$

> **Formalization status:** 未形式化 (Unformalized). All algebraic identities and combinatorial obstructions are verified in exact integer/rational (`Fraction`) arithmetic via `verify_round26.py`.

## Problem Origin

In the *Euclidean Geometry in the Asymptotic Spectrum of Tensors* program (OpenAI Preprint 379; H. Zhou, `arXiv:2611.38525v3`; T. S. Tomar, `hexagon:2612.00226v4`), Lu–Teirlinck large sets of Steiner triple systems give $\tau(J(v,3)) = \mathrm{SDP}(J(v,3)) = \binom{v}{2}(v-2)^2/4$ for all $v \equiv 1,3 \pmod{6}$ with $v \ge 9$. The unique sporadic case $v = 7$ was posed explicitly as an open problem by Tomar (`hexagon:2612.00226v4`, Section 10.2, p. 52):

> *"An open question of the same kind, outside the reach of Theorem 8.23 since the cliques have size 5, concerns $J(7,3)$: is $\tau(J(7,3)) = \frac{525}{4}$? This value equals $\mathrm{SDP}(J(7,3))$ and $\kappa_m(J(7,3))$."*

## Five-Step Reduction Chain

1. **Original Problem (Quantum Information / Asymptotic Spectrum):** Does the asymptotic $\mathsf{GHZ}$-entanglement cost / asymptotic rank parameter $\tau(J(7,3)) = \Gamma_{\mathbb{F}}(J(7,3))$ of $J(7,3)$ attain the SDP and metric ceiling $\frac{525}{4}$?
2. **Tensor Object:** The $35$-party graph tensor $T_{J(7,3)}$ with $210$ edges partitioned into $21$ edge-disjoint $K_5$ pair-cliques.
3. **Allowed Transformations:** Asymptotic SLOCC / tensor restriction ($\le$) and asymptotic degeneration ($\trianglelefteq$) on $T_{J(7,3)}^{\otimes n}$ ($n \to \infty$), evaluated via spectral wire-price pseudometrics $d^{(\phi)}$ normalized to capacity $C(d^{(\phi)}) \le 1$.
4. **Concrete Geometric Inequality:** On the $70$-dimensional affine slice $\{M \in \mathrm{Sym}^2(V_{14a}) : \mathrm{diag}(M) = \frac{1}{2}\mathbf{1}\}$ with $D = \frac{1}{2}J - M$, the two $S_7$-invariant Ptolemy sums satisfy the exact Schur-product identities
   $$Q_{11}(D) = -7\,\mathrm{Tr}(P_{V_6} M^{\circ 2}) - 12\,\mathrm{Tr}(P_{V_{14b}} M^{\circ 2}), \qquad Q_{13}(D) = -14\,\mathrm{Tr}(P_{V_6} M^{\circ 2}) - 9\,\mathrm{Tr}(P_{V_{14b}} M^{\circ 2}),$$
   forcing $P_{V_6} M^{\circ 2} = P_{V_{14b}} M^{\circ 2} = 0$, rank collapse $r \le 4$ on $S^{r-1}(1/\sqrt{2})$, and via the **Ptolemaic Danzer–Grünbaum Theorem** ($m \le 3$ in $\mathbb{R}^2$, $m \le 4$ in $\mathbb{R}^3$, $m \le 5$ on $S^3$) reduction to an affine-independent coloring with constant ordered clique profile, contradicting Cayley (1850) and the ordered-$(2,2,1)$ obstruction.
5. **Conclusion:** Unconditionally,
   $$\kappa_{\mathrm{neg}\cap P}(J(7,3)) < \frac{525}{4} = \mathrm{SDP}(J(7,3)) = \kappa_m(J(7,3)).$$
   In particular, no Euclidean ($\ell_2$), hyperbolic ($\mathbb{H}^m$), or tree embedding attains $\frac{525}{4}$. Conditionally on Zhou's Spectral SPN Conjecture (`arXiv:2611.38525v3`, Problem 8.1), $\frac{2055}{16} \le \Gamma_{\mathbb{F}}(J(7,3)) < \frac{525}{4}$ over every field $\mathbb{F}$.

## Scope Note

- **Asymptotic vs. finite-copy:** All tensor-rank and $\mathsf{GHZ}$-entanglement conclusions are strictly asymptotic ($n \to \infty$); no finite-copy claim is made.
- **Unconditional vs. conditional:** Theorems 2.1 and 3.2 are unconditional; Corollary 3.3 explicitly assumes Zhou's Spectral SPN Conjecture (Problem 8.1).

## Files & Reproduction

- `paper.tex`: Complete LaTeX manuscript (compiles with `pdflatex` with 0 errors and 0 warnings).
- `verify_round26.py`: Six exact integer/rational (`Fraction`) verification suites covering the $J(7,3)$ Bose–Mesner algebra, Tomar's extremal metric $\bar{D}$, the exact proof over $\mathbb{Q}$ of Lemma 3.1 across all $\binom{71}{2} = 2485$ basis pairs, exhaustive combinatorial obstructions across all $30$ $\mathrm{STS}(7)$s, the Ptolemaic Danzer–Grünbaum identities, and explicit lower bounds ($\mathrm{MaxCut} = 126$, $L_3 \ge \frac{2055}{16}$).

```bash
python3 verify_round26.py
```
