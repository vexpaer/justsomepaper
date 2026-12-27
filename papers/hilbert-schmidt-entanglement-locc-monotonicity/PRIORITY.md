# Priority and Prior-Work Audit: Hilbert–Schmidt Entanglement under LOCC

**Date:** 2026-12-12  
**Mathematical Priority:** 🟡 Provisional first complete resolution  
**Lean Priority:** Not applicable (未形式化 / not Lean-formalized)

## Open-Problem Lineage Verified

1. **Witte & Trucks (1999)**, *Phys. Lett. A* 257, 14–20: introduced $E_{\mathrm{HS}}(\rho) = \min_{\sigma\in\mathcal{S}_{\mathrm{sep}}}\|\rho-\sigma\|_2^2$ and claimed CPTP contractivity of the Hilbert–Schmidt distance.
2. **Ozawa (2000)**, *Phys. Lett. A* 268, 158–160: disproved CPTP contractivity of the pairwise Hilbert–Schmidt distance $\|\rho-\sigma\|_2$, leaving monotonicity of $E_{\mathrm{HS}}(\rho)$ and $D_{\mathrm{HS}}(\rho)$ open (Ozawa's map sends all two-qubit states into $\mathcal{S}_{\mathrm{sep}}$).
3. **Bengtsson & Życzkowski (2006)** (`quant-ph/0606228`), **Streltsov, Kampermann & Bruß (2014)** (*Phys. Rev. A* 89, 042305), and **Consiglio, Apollaro & Wieśniak (2022)** (*Phys. Rev. A* 106, 062413): all explicitly recorded LOCC monotonicity of $D_{\mathrm{HS}}$ / $E_{\mathrm{HS}}$ as open.
4. **Yu Guo (26 Dec 2025)**, *Measure of entanglement and the monogamy relation: a topical review*, `arXiv:2512.21992` (§2.2.20, Eq. 62): explicitly states *"It is unknown whether it is nonincreasing on average under LOCC, but numerical investigations have not given any counterexamples."*
5. **Palash Pandya (24 Nov 2026)**, *Minimum Hilbert–Schmidt distance for pure states of Schmidt rank two*, `arXiv:2308.06245v3`: proved only deterministic LOCC monotonicity between pure states of Schmidt rank $\le 2$, explicitly stating *"Our monotonicity statement concerns deterministic LOCC conversions between specified pure states. We make no mixed-state or on-average selective-LOCC monotonicity claim."*

## Novelty Screening (Multi-Channel, 2026-12-12)

Targeted searches across arXiv (`quant-ph` through December 2026), APS Journals, ResearchGate, and Google Scholar found no prior proof or counterexample establishing:
- failure of weak deterministic LOCC monotonicity for $D_{\mathrm{HS}}$ or $E_{\mathrm{HS}}$ (either via ancilla reset on $\mathbb{C}^{2d}\otimes\mathbb{C}^2$ with exact ratio $\sqrt{d}$ / $d$, or without ancilla on $\mathbb{C}^3\otimes\mathbb{C}^2$ with exact ratio $4/\sqrt{15}$ / $16/15$);
- failure of strong projective-LOCC monotonicity for unsquared $D_{\mathrm{HS}}$ on $\mathbb{C}^3\otimes\mathbb{C}^2$;
- unbounded failure of strong selective-LOCC monotonicity for $E_{\mathrm{HS}}$ on two qubits $\mathbb{C}^2\otimes\mathbb{C}^2$;
- analytic strict concavity and strong selective-LOCC monotonicity of both $D_{\mathrm{HS}}$ and $E_{\mathrm{HS}}$ on pure states of Schmidt rank $\le 2$.

Related prior results credited in the manuscript: Piani (2012, *Phys. Rev. A* 86, 034101) for the local-ancilla criticism of geometric quantum discord; Pérez-García–Wolf–Petz–Ruskai (2006) for unital CPTP contractivity in $\|\cdot\|_2$; Vidal (2000) for the pure-state selective-LOCC monotonicity criterion; Pandya (2026) for the two-branch formula and embedding invariance on Schmidt-rank-two pure states.
