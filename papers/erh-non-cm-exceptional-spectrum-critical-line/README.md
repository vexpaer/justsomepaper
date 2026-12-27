# Exceptional-Spectrum Level Averaging, Unconditional Mollifier Length $\frac{25}{107}$, Distinct Critical-Line Zeros, and Improved Selberg Zero-Density on $\mathrm{GL}_2$ and Non-CM Number Fields

**Author:** Ximing Wang  
**Date:** December 2, 2026  
**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex), bibliography: [`references.bib`](references.bib))  
**Verification:** [`verification.py`](verification.py) (standalone Python 3 standard-library 150-digit certification suite)  
**Lean 4 Formalization:** [`lean/`](lean/) (standalone Lean 4.33.1, zero Mathlib, 2,480 lines, 155 theorems/lemmas, 0 `sorry`, 32 `#print axioms` checks in [`lean/Audit.lean`](lean/Audit.lean))  
**Audit & Novelty:** [`proof_audit.md`](proof_audit.md), [`novelty_check.md`](novelty_check.md)

---

## Abstract & Main Results

We break the Kim–Sarnak barrier $\nu < \frac{1}{4} - \frac{\theta}{2} = \frac{25}{128}$ ($\theta = \frac{7}{64}$) for the unconditional mollifier length of every primitive $\mathrm{GL}_2(\mathbb{Q})$ cuspidal automorphic $L$-function $L(s,f)$ — covering holomorphic cusp newforms of arbitrary integer weight $k \ge 1$ (including weight-$1$ Artin forms) and Hecke–Maaß cusp newforms of weight $k \in \{0,1\}$, arbitrary level $N_f \ge 1$, and arbitrary unitary nebentypus $\xi$.

- **Theorem A (Stage 1 — Pointwise fixed-level shifted convolution via Pascadi 2026, Theorem 1.5):**
  $$N_{a,b}^\pm(\alpha, \beta) \ll_{f,\varepsilon} \left[\left(\frac{ab}{\gcd(a,b)}\right)^{\frac{1}{2}-\theta} T^{\frac{1}{2}+\theta} + (ab)^{\frac{1}{2}} T^{\frac{1}{2}}\right](abT)^\varepsilon,$$
  extending the admissible mollifier length to $\nu < \frac{1-2\theta}{4(1-\theta)} = \frac{25}{114}$ (closing $\frac{25}{57} = 43.86\%$ of the gap to GRC $\frac{1}{4}$), with $\kappa_f > 7.866\%$ and $\kappa_f^* > 0.101\%$.
- **Theorem B (Stage 2 — Dyadic level averaging via Deshouillers–Iwaniec 1982, Theorem 7; 100% classical dependencies):**
  The summed off-diagonal contribution is $\ll_{f,\nu} T^{1-\eta}$ for arbitrary bounded mollifier weights $|P_a|, |P_b| \le 1$ and every
  $$0 < \nu < \frac{1 - 2\theta}{4 - 6\theta} = \frac{25}{107} \approx 0.23364486,$$
  closing $\frac{75}{107} \approx 70.09\%$ of the entire gap between Andersen–Thorner ($\frac{25}{128}$) and GRC ($\frac{1}{4}$).
- **Theorem C (Universal $\mathrm{GL}_2$ critical-line & explicit distinct critical-line zeros):**
  For every primitive $\mathrm{GL}_2(\mathbb{Q})$ cusp newform $f$ of arbitrary weight, level, and unitary nebentypus:
  - $\kappa_f \ge 0.08381117 > \mathbf{8.381\%}$ (150-digit certified odd-Chebyshev Levinson polynomials, closing $70.08\%$ of the Paper 4 $\to$ GRC gap);
  - Unconditionally crosses the Sylvester–Levinson threshold $\kappa_{\mathrm{thresh}} = 1 - 2/R_{1/2}^* = 0.076623555\ldots$ **without GRC and without RH**, yielding the first explicit uniform unconditional proportion of simultaneously critical-line and distinct zeros:
    $$\kappa_f^* := \liminf_{T\to\infty} \frac{N_{0,f}^*(T,2T)}{N_f(T,2T)} \ge 0.0035938 > \mathbf{0.359\%}.$$
- **Theorem D (Upgraded unconditional Selberg zero-density on $\mathrm{GL}_2$):**
  Upgrades Beckwith–Liu–Thorner–Zaharescu (*Math. Proc. Cambridge Philos. Soc.* 174(3), 2023, Theorem 1.1) from $c < \frac{25}{128}$ to
  $$N_\pi(\sigma, T) \ll_{\pi,c} T^{1 - c(\sigma - 1/2)} \log T \qquad \text{for every } 0 < c < \frac{25}{107}$$
  (a $+19.63\%$ exponent increase, closing $70.09\%$ of the gap to Selberg's $\zeta(s)$ exponent $c < \frac{1}{4}$).
- **Theorem E (Non-CM number field Dedekind zeta records):**
  - **Non-CM $D_4$-quartics** ($K_1 = \mathbb{Q}(2^{1/4})$, $K_5 = \mathbb{Q}(\sqrt{(1+\sqrt{5})/2})$, totally imaginary non-CM $K_{1+i} = \mathbb{Q}(\sqrt{1+i})$, and degree-$8$ Galois closures):
    - Purely classical: $\kappa(K) > \mathbf{23.76\%}$ (PRZZ + Bauer), or $> \mathbf{25.05\%}$ (via Wu 2022, crossing $1/4$ classically);
    - With Nov 2026 CM-core ERH: $\kappa(K), \kappa(\widetilde{K}) > \mathbf{54.19\%}$;
    - Unconditional distinct critical-line zeros from $L(s,f_K)$ alone: $> 0.1796\%$ of all $\zeta_K$-zeros.
  - **Mixed-signature $S_3$-cubics** ($K_{23} = \mathbb{Q}(\alpha^3-\alpha-1)$, $K_2 = \mathbb{Q}(2^{1/3})$, and degree-$6$ Galois closures):
    - Purely classical: $\kappa(K) > \mathbf{19.49\%}$ (PRZZ);
    - With Nov 2026 CM-core ERH: $\kappa(K), \kappa(\widetilde{K}) > \mathbf{38.92\%}$;
    - Unconditional distinct critical-line zeros from $L(s,f_K)$ alone: $> 0.2395\%$ of all $\zeta_K$-zeros.
  - **Non-CM odd-prime dihedral fields $D_p$:** $\kappa(K) \ge \frac{1}{p}\kappa_{\mathrm{PRZZ}} + \frac{p-1}{p}\cdot 0.08381117$ classically ($>15.05\%$ for $D_5$) and $\ge \frac{1}{p} + \frac{p-1}{p}\cdot 0.08381117$ with Nov 2026 RH ($>26.70\%$ for $D_5$).

Full ERH for an individual non-CM number field remains open.

---

## Reproducing All Certifications

### 1. Lean 4.33.1 Formal Verification (Algebraic, Spectral-Exponent, Chebyshev, Sylvester, Gabriel & Non-CM Core)

Standalone Lean 4.33.1 (zero Mathlib, zero external dependencies):

```bash
cd lean
lake clean && lake build
```

See [`lean/README.md`](lean/README.md) for the module breakdown and explicit scope boundary separating machine-verified Lean 4 proofs from classical analytic / 150-digit transcendental inputs.

### 2. Python 150-Digit Transcendental & Variational Certification

No external Python packages are required (standard library only; runs in `< 1s`):

```bash
python3 verification.py
```
