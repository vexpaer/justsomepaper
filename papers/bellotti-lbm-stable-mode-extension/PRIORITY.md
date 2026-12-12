# Priority audit — Round 67

Assessment date: 2026-12-12.

## Mathematical priority

**🟡 Provisional first, narrowly scoped.**

The primary source is Thomas Bellotti, *Stability of lattice Boltzmann schemes for initial boundary value problems in raw formulation*, arXiv:2507.13108v3, Section 5; journal version: ESAIM: M2AN (2026), DOI [10.1051/m2an/2025098](https://doi.org/10.1051/m2an/2025098). Section 5 explicitly presents the relaxation-parameter restriction as a conjecture/open question.

Targeted prior-art checks:

1. Read the arXiv/journal paper, including its raw-formulation assumptions, normalized stable-mode discussion, and Section 5 conjecture.
2. Inspected the five notebooks in [Thomas Bellotti's GKS-LBM repository](https://github.com/thomasbellotti/GKS-LBM): D1Q2, D1Q3 Lax–Wendroff, and fourth-order D1Q3 calculations. The notebooks cover the standard moment/equilibrium choices and the known endpoint behavior; no copy of the rational non-orthogonal matrix and parameter choice in this result was found.
3. Searched public GitHub code for the arXiv identifier, stable-vector-bundle terminology, observable-kernel terminology, and the exact endpoint certificate identifiers. No equivalent construction was found.
4. Checked the existing [Round 65 VLBM project](https://github.com/vexpaer/justsomepaper/tree/main/papers/vlbm-hyperbolicity-entropy); it concerns hyperbolicity versus kinetic entropy stability and is a different question.

The new exact scheme uses \(M=\begin{pmatrix}1&1&1\\1&3&0\\0&2&1\end{pmatrix}\), \(\varepsilon=(1,1/2,1/2)^T\), \(c=(0,1,-1)\), \(s_2=1\), and \(s_3=9/5\). It satisfies the consistency relation with \(C=-1/2\) and has exact unit-circle bulk stability certificates.

**Scope caveat:** a pole in the representative normalized by \(e_1^T\varphi_s=1\) does not imply that the projective eigenspace line fails to extend. In this example the line extends, with finite representative \((0,3/5,1)^T\). The priority claim is only for the componentwise/conserved-density-normalized extension question. It is not a claim that the underlying projective line bundle is discontinuous.

No exact prior counterexample was located in the targeted searches. Worldwide priority remains provisional pending independent literature review.

## Lean priority

**🟡 Partial first formalization.**

No equivalent Lean artifact was found in the inspected author repository or targeted public GitHub code searches. The supplied Lean project reports a successful 22/22 build and contains no sorry or admit. It formalizes the exact algebraic rigidity, matrix, determinant, Schur–Cohn/SOS, endpoint-kernel, and rational residue identities.

The analytic implicit-function branch, actual meromorphic limit, projective-line continuity argument, and full boundary-response argument are not formalized. Accordingly, this is not an end-to-end Lean formalization of the manuscript. Repository CI checks the supplied formalized declarations and allowed axioms.

## Sources and search links

- [Bellotti, arXiv:2507.13108](https://arxiv.org/abs/2507.13108)
- [Bellotti, journal version](https://doi.org/10.1051/m2an/2025098)
- [Author's GKS-LBM notebooks](https://github.com/thomasbellotti/GKS-LBM)
- [GitHub search: arXiv identifier](https://github.com/search?q=%222507.13108%22&type=code)
- [GitHub search: stable vector bundle and lattice Boltzmann](https://github.com/search?q=%22stable+vector+bundle%22+%22lattice+Boltzmann%22&type=code)
- [GitHub search: exact endpoint certificate](https://github.com/search?q=%22cex_roots_at_minus_one%22&type=code)
