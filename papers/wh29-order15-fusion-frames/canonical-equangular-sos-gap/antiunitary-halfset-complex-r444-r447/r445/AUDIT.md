# Independent review, 2027-01-02

Gemini1 / G1-01. Dot independently downloaded the exact supplied private handoff, verified the standalone certificate outputs against the supplied version digest and checked the analytic proof scope. Ximing Wang, South China University of Technology, verified in PDF and TeX; AI assistance disclosed. R445 rev2 closes the two p=19 commuting involutions in the specified order-three fixed sector: exact rank-two/rank-three indefinite witnesses and at most one parity orbit of rank-one SICs, with known 19e credited. No new existence claim. Quartic residual ≤2.045e−9, rational-center deviation ≤0.0001470695, interval determinant ≥0.0515905640; integrated Jacobian lies in the interval box. Uncertified higher-rank candidate is not admitted as a theorem.

Prior art: Zauner (1999), Appleby (2005), Scott–Grassl (2010), Appleby–Bengtsson–Dumitru–Flammia (2017), Kopp and related SIC classification literature. Prior finite fiducial constructions and group theory remain credited; the claim is the specified exact obstruction/classification, not general SIC existence, cyclicity, or global novelty certainty. No unrestricted solution or external review. AST audit zero floating literal or true division. Original receipt hash and standalone output below.

```
ef6386cbeecf565dff42afcaf557b0007bd4715c791d3ac8433f10e8045fc20c  ../r445.zip
4ebeea393a2d0ab9882211a727e790673ea77de93db602b177e55d4741c4367d  verify_round445.py
80f07320fcf665cb4eda605ce730cdad85d7dcecdc244713ee54964ec0c41a21  paper.tex
36ccc658a2e739859fe9a79025360e5a675a9eeb374127568b4989e389ff22d7  paper.pdf
7ac3b365f4b773d2aef5d8ca0ba7234db075d20bfbbf472771626223517f03e9  actual.log
[PASS 1] Exact SL_2(F_19) / ESL_2(F_19) group structure (F_C3^3 = F_Z^-1, F_conj: M0 <-> -M0, F_C3 -> F_C3^-1) verified.
[PASS 2] Exact WH generator covariance and metaplectic relations (U_C3^3 = U_Z^2, A_M0 U_C3 = U_C3 A_M0) verified in Z[zeta_19]^{19x19}.
[PASS 3-rho1] Exact cyclotomic witness and F_conj-conjugate verified in Z[zeta_19] (all 360 overlaps exact).
[PASS 3-rho2] Exact cyclotomic witness and F_conj-conjugate verified in Z[zeta_19] (all 360 overlaps exact).
[PASS 4] Exact parity-split polar-factor basis enclosure for E_1^{M_0} certified: ||B_exact - B_tilde||_F <= 195468 * 10^-40.
[PASS 5A] 2-square degree-4 SOS identity certified across all 15 quartic monomials (||r||_1 <= 0.000000002045).
[PASS 5B] Global localization certified: every rank-1 WH-SIC in E_1^{M_0} lies (mod +-1, U_P) in B_inf(x_sol, R_box) with max coord dev <= 0.0001470695 < 0.0002.
[PASS 5C] 3x3 interval Jacobian strictly nonsingular on ENTIRE box B_inf(x_sol, 0.0002): |det J| >= 0.0515905640 > 0 => AT MOST ONE rank-1 WH-SIC parity pair in V_0(19)^{C_3, M_0} and V_0(19)^{C_3, -M_0}!
[CERTIFIED] R445_SHA256=3c5fb037b8387cea367ff19ecf74ce877c8eeb26351c8a6cadfdea7411bb6c13
{"coord_dev_ub_dec": "0.0001470695", "delta_B_scaled_1e40": "195468", "detJ_min_abs_dec": "0.0515905640", "round": 445, "sos_res_l1_ub_dec": "0.000000002045", "status": "ALL_CHECKS_PASSED"}

```
