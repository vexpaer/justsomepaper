# A Purely Analytic Proof of L. Fejes Tóth's Sausage Conjecture for All Dimensions $d \ge 8$

> **Priority update (2026-12-12):** An earlier broader public proof claim by [Stolzenberg, arXiv:2612.12173](https://arxiv.org/abs/2612.12173) was submitted on 2026-12-07 and covers all dimensions d >= 5 with reported Lean verification. First-resolution priority is not established; the independent analytical method requires comparison.


- **Author**: Ximing Wang (with AI research assistance)
- **Date**: December 2026
- **Status**: Complete purely analytic manuscript (`paper.tex`) + standalone Python numerical verification suite (`verify_sausage_d8.py`) + standalone zero-Mathlib **Lean 4.33.1** formalization (`lean/`, 7 `.lean` files, 4,008 lines, 237 theorems/lemmas, 48 axiom-audited flagship theorems, 0 errors, 0 warnings, 0 `sorry`, standard axioms only; verified locally in `lean/lake_build.log` and automatically by `.github/workflows/fejes-toth-sausage-conjecture-d-ge-8-lean.yml`).
- **Provisional O.W.L. Rating (v1.3)**: 🐈 **E** (score **79**, see [RATING.md](RATING.md))
- **Priority Assessment (updated):** An earlier broader public proof claim by [Stolzenberg, arXiv:2612.12173](https://arxiv.org/abs/2612.12173) was submitted on 2026-12-07 and covers all dimensions d >= 5 with reported Lean verification. First-resolution priority is not established; the independent analytical method requires comparison. See [PRIORITY.md](PRIORITY.md).

## December 22 supplement: analytic method extended to $d \ge 6$

[Disjoint transverse caps in the local sausage inequality (PDF)](supplement-d6-d7.pdf) ([LaTeX](supplement-d6-d7.tex), [exact rational certificate](verify_sausage_d6_d7.py)) closes dimensions 6 and 7 for the companion method. The negative angular slices fall into disjoint caps; the integrated excess on each cap is positive, with exact rational Taylor bounds. Together with the original far-ray argument this proves the volume inequality and equality characterization for $d\ge6$ by this route. This is an independent proof-method extension, not first resolution: [Stolzenberg's earlier preprint](https://arxiv.org/abs/2612.12173) claims $d\ge5$. The supplement is not Lean-verified; the existing standalone Lean project and its explicit analytic interfaces still concern $d\ge8$ only. Dimension five is not covered by this method.

## Original Main Result

Let $B^d \subset \mathbb{R}^d$ be the closed Euclidean unit ball of volume $\kappa_d$. For every dimension **$d \ge 8$** and every finite unit-ball packing $C = \{x_1, \dots, x_n\} \subset \mathbb{R}^d$ ($\|x_i - x_j\| \ge 2$ for $i \neq j$) with $P = \operatorname{conv}(C)$,

$$\operatorname{vol}_d(P + B^d) \ge \kappa_d + 2(n - 1)\kappa_{d-1},$$

with equality if and only if $n = 1$ or the centers $C$ are collinear and equally spaced at consecutive distance $2$.

The original manuscript provides an analytic route for $d \ge 8$; the earlier historical thresholds were $d \ge 42$ (Betke–Henk 1998) and $d \ge 40$ (Chun–Henk 2026). The Dec 7 broader proof claim supersedes any first-resolution claim. The December 22 supplement extends this route to $d \ge 6$.

## Proof Architecture

1. **Local Voronoi Reduction & Near-Neighbor Gabriel Property** (§2): Partitions neighbors into $C_{\mathrm{near}}$ ($\|x_j\| \le 2\sqrt{2}$) and $C_{\mathrm{far}}$ ($\|x_j\| > 2\sqrt{2}$), establishing $D_0 \cap B^d(0, \sqrt{2}) = D_0^{\mathrm{near}} \cap B^d(0, \sqrt{2})$, the midpoint containment $p_j = \frac{1}{2}x_j \in F_j$, and the 1-line AM–GM circumradius bound $\|y\| \ge 2/\sqrt{4 - d_j^2}$ on $\partial_{H_j} F_j$.
2. **Near-Neighbor Cap Bound (Theorem B, §3)**: Integrates slice-by-slice in $2$-dimensional polar coordinates around $u_j$ (avoiding spherical rearrangement altogether), proving unimodality of the angular average $\Phi_d(\Theta; d_j)$ and the closed-form analytic bound
   $$\Phi_d(\Theta_{\min}(d_j); d_j) \ge d_j^2 \left(\frac{4}{4 - d_j^2}\right)^{(d-2)/2} \ge \left(\frac{4}{3}\right)^{(d-2)/2} > \frac{2\kappa_{d-1}}{\kappa_d} \qquad (\forall\, d \ge 8).$$
3. **Moreau Wall-Free Exterior Lemma (Theorem CD, §4)**: Uses Moreau's orthogonal cone decomposition on $(K_1, N_1)$ to show $B^d(0, \sqrt{2}) \setminus (K_1 + B^d) \subseteq D_0 \cap B^d(0, \sqrt{2})$ for all $d \ge 2$.
4. **Telescoping Star-of-Rays & Single-Ray Conic Extrusion (Theorem E', §5)**: Adds far rays sequentially inside $\bigcup_{x_j \in C_{\mathrm{far}}} [0, x_j] \subseteq P$ without any geometric separation assumption on $\operatorname{conv}(C \setminus \{0\})$, bounding each disjoint extrusion slice via $2$-dimensional cylindrical slicing, a two-halfspace outer wedge bound, and strict $\mathrm{TP}_2$ first-order stochastic dominance ($d \ge 3$), together with the strict inscribed-cylinder constant $2(W_{d,1}^{\mathrm{one}} - \kappa_d) > 2\kappa_{d-1} - \kappa_d$ ($d \ge 2$).
5. **Exact Equality Characterization & Sharpness** (§6–§7): Strictness of the cylinder bound and Theorem B forces $\alpha_1 = \alpha_2$ and every positive-area near facet to be a full hyperplane at $d_j = 1$, forcing collinearity and equal spacing $2$. The single-facet bound $\Phi_d(\pi/6; 1) \ge 2\kappa_{d-1}/\kappa_d$ fails for $d \in \{5, 6, 7\}$, so $d = 8$ is sharp for this method.

## Files & Verification Scope

- `paper.tex`: Complete 9-page self-contained LaTeX manuscript (compiled cleanly with `pdflatex`, zero errors).
- `verify_sausage_d8.py`: Standalone Python numerical verification script (`ALL 5 VERIFICATION SUITES PASSED`, checking the $d \ge 8$ analytic threshold and $d \in \{5, 6, 7\}$ sharpness, Theorem B slice functional across $d_j \in [1, \sqrt{2}]$, Theorem E' $2$-D slice inequality across $d \in \{3, 5, 8, 10, 12, 16, 20\}$, the cylinder constant for $d = 2..40$, and adversarial $d = 8$ Monte Carlo stress tests).
- `lean/`: Pure standalone **Lean 4.33.1** formalization (zero Mathlib, zero external dependencies, 5 library modules + root + `Audit.lean`, 4,008 lines, 237 theorems/lemmas, 48 axiom-audited flagship theorems covering Lemmas 2.1, 2.2(a)–(c), Theorem 3.1 / Theorem B polar-ray/unimodal/endpoint bridges & all-$d \ge 8$ analytic threshold, Section 7 sharpness at $d \in \{5, 6, 7\}$, Theorem 4.1 / Theorem CD, Lemmas 5.1–5.2, Theorem 5.3 / Theorem E' outer-wedge/$\theta_2\to\pi/2$/$h(\phi)$/$\mathrm{TP}_2$-MLR bridges, Main Theorem 1.1, and Section 6 full Euclidean equality rigidity; see [`lean/README.md`](lean/README.md), [`lean/lake_build.log`](lean/lake_build.log), and `.github/workflows/fejes-toth-sausage-conjecture-d-ge-8-lean.yml`; classical real-analytic interfaces explicit).
