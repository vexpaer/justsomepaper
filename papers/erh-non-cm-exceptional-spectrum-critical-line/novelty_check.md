# Novelty & Literature Comparison — Paper 6

**Paper:** *Exceptional-Spectrum Level Averaging, Unconditional Mollifier Length $\frac{25}{107}$, Distinct Critical-Line Zeros, and Improved Selberg Zero-Density on $\mathrm{GL}_2$ and Non-CM Number Fields*
**Author:** Ximing Wang
**Date:** December 2, 2026

---

## 1. Summary of Original Contributions

No prior paper in the literature establishes an unconditional mollifier length exceeding the Kim–Sarnak barrier $\nu < \frac{1}{4} - \frac{\theta}{2} = \frac{25}{128}$ for the second moment of general $\mathrm{GL}_2(\mathbb{Q})$ automorphic $L$-functions, nor uses exceptional-spectrum large sieve inequalities (fixed-level or level-averaged) inside Blomer–Harcos's shifted convolution decomposition for Levinson's method or Selberg's $\mathrm{GL}_2$ zero-density theorem.

Specifically, Paper 6 establishes five original positive advances:

1. **Breaking the Kim–Sarnak mollifier-length barrier $\frac{25}{128} \to \frac{25}{114} \to \frac{25}{107}$ unconditionally (Theorems A & B):**
   - **Prior state of the art:** Bernard (*Acta Arith.* 2015) achieved $\nu < \frac{1-2\theta}{4+2\theta} = \frac{25}{135}$ for holomorphic even-weight squarefree-level trivial-nebentypus forms. Andersen–Thorner (*Forum Math.* 33, 2021) improved this to $\nu < \frac{1}{4} - \frac{\theta}{2} = \frac{25}{128}$ for holomorphic even-weight and weight-$0$ Maaß forms of arbitrary level and trivial nebentypus, extended to arbitrary weight $k \ge 1$ and arbitrary unitary nebentypus $\xi$ in Paper 4 (Wang, Dec 2026).
   - **New technical breakthroughs:**
     - Individual-$\theta_g$ Blomer–Harcos spectral inequality (eliminating $\theta$ from the tempered discrete and continuous spectra);
     - Exact adelic-to-classical Gram–Schmidt normalization bridge $|\rho_{u_{g,1}}(1)|^{-2} \asymp_\varepsilon q^{1\pm\varepsilon}$ with trivial central character $\xi\bar{\xi}=1$;
     - Exact $t = y\tau$ Taylor $h$-separation fixing the hidden $h$-dependence in Andersen–Thorner (2021, eq. (4.5)) with zero power loss;
     - Self-contained four-line classical proof of $\sum_{a\le X}|\mu_f(a)|^4 \ll_{f,\varepsilon} X^{1+\varepsilon}$ via Gelbart–Jacquet $\operatorname{Ad}^2$ functoriality (abscissa $\frac{15}{16} < 1$);
     - **Stage 1 (Theorem A):** Pointwise fixed-level shifted convolution improvement via Pascadi (*Forum Math. Pi* 14, 2026, Theorem 1.5), reaching $\nu < \frac{25}{114}$ (closing $\frac{25}{57} = 43.86\%$ of the gap to GRC $\frac{1}{4}$);
     - **Stage 2 (Theorem B):** Dyadic level-averaged exceptional-spectrum bound via split Abel summation and Deshouillers–Iwaniec (*Invent. Math.* 70, 1982, Theorem 7), reaching $\nu < \frac{1-2\theta}{4-6\theta} = \frac{25}{107}$ (closing $\frac{75}{107} = 70.09\%$ of the entire gap to GRC $\frac{1}{4}$, using 100% classical peer-reviewed dependencies).

2. **New universal $\mathrm{GL}_2$ critical-line zero record: $\kappa_f > 8.381\%$ (Theorem C(a)):**
   - Improves unconditionally upon Bernard ($>2.97\%$), Andersen–Thorner ($>6.96\%$), and Paper 4 ($>7.005\%$) to $\kappa_f \ge 0.08381117 > 8.381\%$ across all primitive holomorphic ($k \ge 1$) and Hecke–Maaß ($k \in \{0,1\}$) newforms of arbitrary level and unitary nebentypus, closing $70.08\%$ of the gap to the GRC limit $0.089686$.

3. **Unconditional crossing of the Sylvester–Levinson threshold for explicit distinct critical-line zeros (Theorem C(b)):**
   - **Prior state of the art:** Selberg's method (Hafner 1983/1987 for $N_f=1$; Rezvyakova 2025 for general level, trivial nebentypus) proved an unspecified tiny positive proportion of odd-order critical-line zeros; de Faveri (`arXiv:2109.15311v2`, 2024) established $\Omega(T^{2/27-\varepsilon})$ simple zeros for holomorphic forms; Paper 4 established the exact Sylvester–Levinson coupling threshold $\kappa_{\mathrm{thresh}} = 1 - 2/R_{1/2}^* \approx 0.0766236$, which previously could only be crossed *conditionally* under GRC ($\kappa_f > 0.089686$).
   - **New result:** Both Stage 1 ($\kappa_f > 0.078660$) and Stage 2 ($\kappa_f > 0.083811$) cross $\kappa_{\mathrm{thresh}}$ **unconditionally without GRC and without RH**, yielding the first explicit uniform unconditional lower bound $\kappa_f^* > 0.003593 > 0.359\%$ (Stage 1: $>0.101\%$) across all arbitrary-weight, arbitrary-level, arbitrary-nebentypus $\mathrm{GL}_2(\mathbb{Q})$ newforms.

4. **Upgraded unconditional Selberg zero-density theorem on $\mathrm{GL}_2$ (Theorem D):**
   - **Prior state of the art:** Beckwith–Liu–Thorner–Zaharescu (*Math. Proc. Cambridge Philos. Soc.* 174(3), 2023, Theorem 1.1) proved $N_\pi(\sigma, T) \ll_\pi T^{1 - c(\sigma - 1/2)}\log T$ for every $0 < c < \frac{25}{128}$.
   - **New result:** Unconditionally upgrades the exponent to every $0 < c < \frac{25}{107}$ — a $+\frac{21}{107} \approx +19.63\%$ exponent increase closing $70.09\%$ of the gap to Selberg's $\zeta(s)$ exponent $c < \frac{1}{4}$.

5. **New classical and CM-ERH-combined critical-line records for non-CM Dedekind zeta functions (Theorem E):**
   - Non-CM $D_4$-quartics ($K_1 = \mathbb{Q}(2^{1/4})$, $K_5 = \mathbb{Q}(\sqrt{(1+\sqrt{5})/2})$, totally imaginary non-CM $K_{1+i} = \mathbb{Q}(\sqrt{1+i})$, and degree-$8$ Galois closures): $>23.76\%$ purely classically via PRZZ + Bauer ($>25.05\%$ via Wu, crossing $1/4$ classically!), and $>54.19\%$ with Nov 2026 CM-core ERH (up from $53.50\%$ in Paper 4).
   - Mixed-signature $S_3$-cubics ($K_{23}$, $K_2$, and degree-$6$ Galois closures): $>19.49\%$ purely classically via PRZZ, and $>38.92\%$ with Nov 2026 CM-core ERH (up from $38.00\%$ in Paper 4).
   - Non-CM odd-prime dihedral fields $D_p$: $\kappa(K) \ge \frac{1}{p}\kappa_{\mathrm{PRZZ}} + \frac{p-1}{p}\cdot 0.08381117$ classically ($>15.05\%$ for $D_5$) and $\ge \frac{1}{p} + \frac{p-1}{p}\cdot 0.08381117$ with Nov 2026 RH ($>26.70\%$ for $D_5$).

---

## 2. Attribution & Priority Status

- **Priority status:** Provisional (no prior equivalent level-averaged exceptional-spectrum Blomer–Harcos mollifier bound $\nu < \frac{25}{107}$, Selberg $\mathrm{GL}_2$ zero-density exponent $c < \frac{25}{107}$, or explicit unconditional Sylvester–Levinson distinct critical-line zero proportion on $\mathrm{GL}_2$ found in literature through December 2, 2026).
- **Primary literature credited:** Gelbart–Jacquet (1978), Jacquet–Shalika (1981), Deshouillers–Iwaniec (1982), Hafner (1983, 1987), Conrey (1989), Hoffstein–Lockhart (1994), Bauer (2000), Kim–Sarnak (2003), Watt (2005), Blomer–Harcos (2008, 2010 + 2013 Erratum), Young (2010), Bernard (2015), Blomer–Milićević (2015), PRZZ (2020), Andersen–Thorner (2021), Wu (2022), Beckwith–Liu–Thorner–Zaharescu (2023), de Faveri (2024), Rezvyakova (2025), Pascadi (*Forum Math. Pi* 14, 2026), Alpöge–Furman (2026), Alpöge–Claude (Nov 2026), Axiom Math (Nov 2026), Baiying Liu (Nov 2026), and Papers 1–5 (Wang 2026).
- **Transparency note:** AI-assisted mathematical research. Full ERH for an individual non-CM number field remains open.
