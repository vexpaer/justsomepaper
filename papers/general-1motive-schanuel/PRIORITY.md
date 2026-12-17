# Priority and Prior-Art Review — `papers/general-1motive-schanuel`

- **Assessment**: 🟡 **Provisional first** (mathematics, conditional on OpenAI's Dec. 11, 2026 *Monodromy* preprint, plus *Mumford–Tate* for general $g_0 \ge 4$); **未形式化** (no Lean formalization or Lean priority claim).
- **Date of Review**: December 13, 2026.

## Original Problem Sources

1. **A. Grothendieck (1966)**, *On the de Rham cohomology of algebraic varieties*, Publ. Math. IHÉS **29**, 95–103 (Period Conjecture).
2. **P. Deligne (1974)**, *Théorie de Hodge: III*, Publ. Math. IHÉS **44**, 5–77 (1-motives).
3. **C. Bertolin (2002, 2003)**, *Périodes de 1-motifs et transcendance*, J. Number Theory **97**, 204–221; *The Mumford–Tate group of 1-motives*, Ann. Inst. Fourier **52**, 1041–1059.
4. **Y. André (2004, 2021)**, *Une introduction aux motifs* §23.4; *A note on 1-motives*, IMRN 2021 (`arXiv:1807.09121`), proving $G_{\mathrm{mot}}(M) = \operatorname{MT}(M)$ unconditionally.
5. **C. Bertolin, P. Philippon, B. Saha, E. Saha (2022)**, *Semi-abelian analogues of Schanuel conjecture and applications*, J. Algebra **596**, 250–288 (`arXiv:2010.15170`).

## Multi-Channel Prior-Art Search (2024–2026)

Searched arXiv (`math.NT`, `math.AG`), Hexagon (`hexagonmath.org`), ProofAtlas, MathOverflow, GitHub (`openai/math`, `google-deepmind/formal-conjectures`, `trureturing`, `mathdb`), Zenodo, and recent 2025–2026 preprints:
- **Huber–Wüstholz (2022)**: Proved only *linear* relations among 1-periods of 1-motives over $\overline{\mathbb{Q}}$; arbitrary polynomial relations remained open (explicitly noted by ProofAtlas and Mohajer–Sebbar `arXiv:2507.15020`).
- **Jossen (2014, *Invent. Math.* 195, `arXiv:1107.5259`)**: Proved the $\ell$-adic Mumford–Tate conjecture for 1-motives assuming it for abelian varieties; does not establish period transcendence or Grothendieck's period conjecture.
- **Mohajer–Sebbar (`arXiv:2507.15020`, Jul. 2025)**: Local $p$-adic period conjectures for 1-motives (linear relations / depths 1–2); complex algebraic independence remains open.
- **Hexagon `2612.01575v1` (Dec. 12, 2026)**: Mixed Tate motives over number fields (no abelian part, $g = 0$).
- **Our prior papers (`papers/split-semi-abelian-schanuel/`, `papers/non-split-semi-elliptic-schanuel/`)**: Resolved the split semi-abelian case ($G = \mathbb{G}_m^r \times A$, abelian unipotent radical) and the $g = 1$ non-split semi-elliptic case (relying on $H^2(U_E) = 0$ and explicit Weierstrass $\wp, \zeta, \sigma$ formulas).

## Core New Mechanisms Beyond Prior Work

1. **Theorem-of-the-Cube biextension realization** $\mathcal{L}_\nu^{\otimes 2} \cong (\mathrm{id}_B, H_\nu)^*\mathcal{P}_B$ and **exact genus-$g$ Riemann theta Maurer–Cartan cancellation** $d\log F_{z_2}(z_1) - (d\ell_{z_2}^T J_{2g})\ell_{z_1} = (\nabla\log\theta(z_1+z_2) - \nabla\log\theta(z_1) - \nabla\log\theta(z_2))^T(dz_1 + dz_2)$.
2. **Smooth affine relative cohomology presentation** $H^1(U_G, \{1_G, \widetilde{X}\})$ over an ample complement $U_B = B \setminus D$, bypassing $H^2(U_B) \neq 0$ in dimension $g \ge 2$ by exploiting $c_1(\mathcal{M}_\nu) = 0$ on $\operatorname{Pic}^0(B)$ fibers.
3. **Coordinate-free Néron–Severi Poincaré Divisor Monodromy & Central Descent** proving $H_\nu|_{B_{\mathrm{ab}}} = 0$ for arbitrary $B$ via $H^2(B_{\mathrm{ab}}) = \bigwedge^2 H^1(B_{\mathrm{ab}})$, $\operatorname{Pic}^{\mathrm{sym}} \cap \operatorname{Pic}^0 = B_{\mathrm{ab}}^\vee[2]$, $\overline{\mathbb{Z} X}^{\mathrm{Zar}} = B$, and Rosati duality $(H_\nu \circ \iota)^\vee = \iota^\vee \circ H_\nu$, with canonical $\mathcal{L}_\nu^{\otimes 4} \cong q^*((\mathcal{L}'_\nu)^{\otimes 2})$ descent to $B / B_{\mathrm{ab}}$.
4. **Higher-dimensional $2$-step nilpotent Kummer image** over function fields identifying $[\operatorname{Lie} U_M, \operatorname{Lie} U_M] = \operatorname{im}(\mathbb{Q}^N \to \operatorname{NS}(B)_\mathbb{Q})^\vee$ + multiplicative Kummer on the split kernel.
5. **Exact saturation reduction** reducing any arbitrary Deligne 1-motive $M/\overline{\mathbb{Q}}$ to a non-degenerate symmetric line-bundle datum of exact dimension $\dim \operatorname{MT}(M) = \dim \operatorname{MT}(A_0) + 2\dim B + N$.
