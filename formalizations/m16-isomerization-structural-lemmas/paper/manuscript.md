Center-of-Mass Lagrange Geometry, Dipole–Dipole Harmonicity, and Sub-Dissociation Mountain-Pass Compactness for Molecular Isomerization (Open Quantum Problem M16)

Catalogue Entry: M16 · Isomerization without dissociation (Sharp · Open, Spectral Theory)

Classification & Scope Notice: Improved (Geometric, Multipole & Mountain-Pass Formalization Progress — Not a Complete Resolution of M16). Proving compactness modulo translation of min-maxing reaction paths for general flexible neutral Born–Oppenheimer molecules (Conjecture 1.2 of Anapolitanos & Lewin, Arch. Ration. Mech. Anal. 236, 505–576 (2020); Open Problem 3 of Lewin, C. R. Physique 26, 369–380 (2025)) remains open. This manuscript establishes and machine-verifies in standalone Init-only Lean 4.36.0 (M16_Isomerization_MountainPass.lean, 503 lines, 27 theorems, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide) the exact center-of-mass Lagrange geometry, dipole–dipole interaction harmonicity and head-to-tail attraction sign structure, and discrete mountain-pass sub-dissociation ball confinement criterion underlying M16, paired with an independent Python 3 verification suite (verify_M16_isomerization.py).

1. Background and State of the Art

On the Born–Oppenheimer energy surface $E(Y)$ of a neutral molecule with $M \ge 2$ classical nuclei of positive integer charges $z_1, \dots, z_M$ ($Z = \sum_m z_m = N$), isomerization between two local minima $Y_0, Y_1$ is a mountain-pass problem with min-max energy $c = \inf_\gamma \max_{t \in [0, 1]} E(\gamma(t))$. Problem M16 asks whether there always exists a min-maxing sequence of paths staying inside a fixed ball after a common translation (no dissociation into separated fragments).

Key milestones in the literature include:

Two rigid sub-molecules & one free atom: Lewin (Ann. Henri Poincaré 5, 477–521 (2004)) proved compactness for two rigid fragments with nonzero dipoles using the Morse index $\ge 2$ of positive-energy critical points of the dipole–dipole interaction, and (Ann. Henri Poincaré 7, 365–379 (2006)) settled the single free atom case (e.g., $\mathrm{HCN} \to \mathrm{CNH}$) via van der Waals attraction.

General multipole rigidity & semirelativistic extension: Anapolitanos & Lewin (ARMA 2020, arXiv:1809.06110) proved path boundedness for two rigid sub-molecules under multipole assumptions, and Anapolitanos, Olivieri & Zalczer (J. Funct. Anal. 288, 110713 (2025), arXiv:2212.11938) relaxed ground-state eigenspace hypotheses and included semirelativistic kinetic energy. General flexible molecules remain open.

2. Main Formalized Theorems (1-to-1 with M16_Isomerization_MountainPass.lean)

Theorem 1: Nuclear Translation Invariance and Exact Center-of-Mass Lagrange Geometry

For $M$ nuclei with charges $z_j$ ($Z = \sum_{j < M} z_j$) and positions $y_j$:

Exact Translation Invariance (inter_diff_trans_inv, sqDist3_trans_inv): Shifting every nucleus by $t \in \mathbb{Z}^3$ leaves every internuclear vector $y_j - y_k$ and squared distance $|y_j - y_k|^2$ unchanged.

Exact Zero-Sum Centering (centered_charge_sum_zero): With charge-weighted center-of-mass numerator $C = \sum_{j < M} z_j y_j$, $\sum_{j < M} z_j (Z y_j - C) = 0$.

Exact Weighted Lagrange Identity (lagrange_com_1d): $$2 \sum_{j = 0}^{M - 1} z_j (Z y_j - C)^2 = Z \sum_{j = 0}^{M - 1} \sum_{k = 0}^{M - 1} z_j z_k (y_j - y_k)^2.$$

Diameter Controls Centered Inertia (diameter_controls_com_inertia): Whenever $z_j \ge 0$ and $(y_j - y_k)^2 \le D^2$ for all $j, k < M$, $2 \sum_{j < M} z_j (Z y_j - C)^2 \le Z^3 D^2$.

Theorem 2: Dipole–Dipole Harmonicity and Head-to-Tail Attraction Sign Structure

Define the cleared-denominator dipole–dipole interaction energy for separation $r \in \mathbb{Z}^3$ and dipoles $d_1, d_2 \in \mathbb{Z}^3$: $$W_{\mathrm{dd}}(r; d_1, d_2) = |r|^2 (d_1 \cdot d_2) - 3 (d_1 \cdot r)(d_2 \cdot r).$$

Zero Spherical Average Over Orthonormal Axes (dipole_orthogonal_sum_zero, dipole_cannot_be_pos_all_axes): $$W_{\mathrm{dd}}(e_1; d_1, d_2) + W_{\mathrm{dd}}(e_2; d_1, d_2) + W_{\mathrm{dd}}(e_3; d_1, d_2) = 0,$$ so $W_{\mathrm{dd}}$ can never be strictly positive along all three orthogonal axes simultaneously.

Antipodal Evenness & Quadratic Scaling (dipole_even_in_r, dipole_scaling): $W_{\mathrm{dd}}(-r; d_1, d_2) = W_{\mathrm{dd}}(r; d_1, d_2)$ and $W_{\mathrm{dd}}(\lambda r; d_1, d_2) = \lambda^2 W_{\mathrm{dd}}(r; d_1, d_2)$.

Strict Head-to-Tail Attraction vs. Orthogonal Repulsion (dipole_aligned_attraction, dipole_ortho_repulsion): For any nonzero dipole $d \ne 0$, $W_{\mathrm{dd}}(d; d, d) = -2 |d|^4 < 0$, whereas for $r \perp d$, $W_{\mathrm{dd}}(r; d, d) = |r|^2 |d|^2$.

Theorem 3: Discrete Mountain-Pass Bounds and Sub-Dissociation Ball Confinement

Endpoint Lower Bound (pathPeak_ge_mem, mountain_pass_ge_endpoints): Every discrete path $\gamma$ containing $Y_0$ and $Y_1$ satisfies $\max(E(Y_0), E(Y_1)) \le \mathrm{pathPeak}(E, \gamma)$.

Sub-Dissociation Confinement (sub_dissociation_stays_in_ball): If every escaping configuration outside InBall has $E(y) \ge e_{\mathrm{diss}}$ and a reaction path $\gamma$ satisfies $\mathrm{pathPeak}(E, \gamma) < e_{\mathrm{diss}}$, then every vertex of $\gamma$ lies strictly inside InBall.

Theorem 4: Zero-Axiom Finite Certificates (decide)

cert_m16_hcn_com_identity: Concrete 3-nucleus neutral HCN model ($z = (1, 6, 7)$, $Z = 14$, $y = (0, 2, 5)$) verifying $Y_{\mathrm{cm}} = 47$, zero-sum centering, and exact Lagrange identity $16156 = 16156$.

cert_m16_dipole_axes_cancel: Concrete dipoles $d_1 = (2, -1, 3)$, $d_2 = (1, 4, -2)$ verifying orthogonal axis cancellation ($= 0$) and head-to-tail attraction $W_{\mathrm{dd}}(d_1; d_1, d_1) = -392$.

cert_m16_mountain_pass_ball: Concrete 5-step reaction path with peak $-4 < -2 = e_{\mathrm{diss}}$.

3. Verification and Axiom Audit

Lean 4.36.0 ($HOME/.elan/bin/lean): M16_Isomerization_MountainPass.lean compiles cleanly (exit code 0, 503 lines, 27 theorems, 0 sorry, 0 warnings, 0 native_decide). All 16 audited top-level theorems use only standard Lean core axioms, with dipole_scaling and dipole_ortho_repulsion using only [propext] and all three certificates using no axioms.

Python 3 (verify_M16_isomerization.py): Independently validates Theorems 1–4 across randomized $M$-nucleus configurations, dipole vectors, mountain-pass paths, and the HCN certificate.
