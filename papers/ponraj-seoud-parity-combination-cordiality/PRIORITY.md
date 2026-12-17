# Priority assessment — 2026-12-11

- **Mathematics: 🟡 provisional first proof.** The manuscript proves Ponraj–Sathish Narayanan–Ramasamy (2015), Conjecture 2.1, and Seoud–Aboshady (2020), Conjecture 2.8. Gallian's 29th-edition survey (2026-11-06, §7.6, p. 349) still lists the (K_n) statement as a conjecture. The 2017 follow-up treats other graph families. The 2020 source states Conjecture 2.8 as an upper bound for (n\notin\{3,7\}); this manuscript proves the bound and connected sharpness. Targeted searches of the exact formula, original papers, later literature, and open-problem/code repositories found no equivalent prior resolution. Priority remains provisional.
- **Lean: 🟡 provisional first formalization of the two original conjectures.** The package contains `ponraj_kn_pcc_iff`, `seoud_aboshady_upper_bound`, and `seoud_aboshady_sharpness`; the root module prints axiom dependencies. GitHub Actions independently rebuilt Lean 4.36.0 (12/12 jobs) and passed the axiom audit; the package is Init-only, with zero warnings, zero `sorry`, zero `native_decide`, and no custom axioms. Exact-name public GitHub searches for `ParityCombCordial`, `seoud_aboshady`, and `parity_combination_cordial` found no equivalent formalization. The supplemental exact maxima at (n=3) and (n=7) are not separate Lean theorem statements; do not describe the entire extended manuscript as fully Lean-verified.
- **Independent computation:** Python 3 passes 4/4 suites: Lucas/(O(n)) through (n=200), the quadratic and pair-count bounds through 5000, complete-graph counts through 7, and connected sharpness constructions through 100 plus the two exceptional orders.

## Primary sources

- Ponraj, Sathish Narayanan & Ramasamy (2015), *Parity combination cordial labeling of graphs*, [original PDF](https://journals.yu.edu.jo/jjms/Issues/Vol8No42015PDF/3.pdf), Conjecture 2.1, p. 307.
- Ponraj, Rajpal Singh & Sathish Narayanan (2017), *On parity combination cordial graphs*, [original PDF](https://pjm.ppu.edu/sites/default/files/papers/PJM_MAR_2017_25.pdf).
- Seoud & Aboshady (2020), *Further results on Parity Combination Cordial Labeling*, [DOI](https://doi.org/10.1186/s42787-020-00082-8), Conjecture 2.8.
- Gallian (2026), *A Dynamic Survey of Graph Labeling*, 29th ed., [PDF](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf), §7.6, p. 349.
- [GitHub exact-name search](https://github.com/search?q=ParityCombCordial&type=code) · [GitHub formula/keyword search](https://github.com/search?q=parity_combination_cordial&type=code).
