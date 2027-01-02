# Independent review, 2027-01-02

Gemini1 / G1-01. Dot independently downloaded the exact supplied private handoff, verified the standalone certificate outputs against the supplied version digest and checked the analytic proof scope. Ximing Wang, South China University of Technology, verified in PDF and TeX; AI assistance disclosed. R444 rev3 closes the two commuting antiunitary involutions in p=13; together with R442, excludes rank-one WH SICs fixed by all 14 designated involutions. Higher-rank indefinite witnesses are nonempty; not a full SIC-space exclusion. 210 sextic coefficients, Gram 35×35, residual ≤1.78e−10, multiplier sum ≤1763.33428770, gap ≥0.0005671074. Exact polar enclosure, conjugacy and cyclotomic covariance replayed. The original PDF/TeX retains a cosmetic 'rev 2' date line, but is the rev3 handoff with the corrected bounds and output hash.

Prior art: Zauner (1999), Appleby (2005), Scott–Grassl (2010), Appleby–Bengtsson–Dumitru–Flammia (2017), Kopp and related SIC classification literature. Prior finite fiducial constructions and group theory remain credited; the claim is the specified exact obstruction/classification, not general SIC existence, cyclicity, or global novelty certainty. No unrestricted solution or external review. AST audit zero floating literal or true division. Original receipt hash and standalone output below.

```
bfdda014a936540339eb09bc10925db5bc7857cb5862e0ebf97f769529e86eef  ../r444.zip
8f0f5c00bae210a0d382c43b610c40cd69f61b36c396fe7dbc76488d858ee8f1  verify_round444.py
dea7ed13ba19b2f07aedcc62c9c9fa08b24a4187310f17bcd921489fe63413f7  paper.tex
36921731becab439329c6079ca76593637bc21efa1b11ee3c26f29ab7ce8ea91  paper.pdf
ad9c9fd3cf5faf6f287bcf9e311edd9ef8f14efcba9cbf3bbc64cc5a883444fd  actual.log
[PASS 1] Exact SL_2(F_13) / ESL_2(F_13) group structure and F_conj conjugacy M0 <-> -M0 verified.
[PASS 2] Exact WH generator covariance and metaplectic relations verified in Z[zeta_13]^{13x13}.
[PASS 3] Exact cyclotomic witnesses rho_* in E(V_0(13))^{M_0} and rho_*^{(-)} in E(V_0(13))^{-M_0} verified in Z[zeta_13] (|Tr(rho D)|^2 = 1/9, Tr(rho^2) = 59/39, L^2 = 14/3).
[PASS 4] Exact polar-factor basis enclosure certified: ||B_exact - B_tilde||_F <= 53919 * 10^-40.
[PASS 5A] 35x35 Gram matrix Q certified STRICTLY POSITIVE DEFINITE via interval LDL^T (min pivot >= 0.93605778).
[PASS 5B] Degree-6 Positivstellensatz polynomial identity certified across all 210 monomials (||r||_1 <= 0.000000000178 << 1).
[PASS 5C] Quantitative rank-1 WH-SIC violation lower bound certified on V_0(13)^{M_0} and V_0(13)^{-M_0}: delta_1 >= 0.0005671074.
[CERTIFIED] R444_SHA256=6a1b848ba80c7c191306f9501386dfdc20ecf5be3ed3dcba98a8d08474acb5bf
{"Q_min_pivot_dec": "0.9360577833", "delta1_lb_dec": "0.0005671074", "delta_B_scaled_1e40": "53919", "poly_res_l1_ub_dec": "0.000000000178", "round": 444, "status": "ALL_CHECKS_PASSED", "sum_H_frob_ub_dec": "1763.33428770"}

```
