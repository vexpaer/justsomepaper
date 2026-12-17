# Priority and Prior Work Assessment

**Project:** `papers/canonical-stiefel-injectivity-radius`  
**Title:** Exact Injectivity Radius and Conjugate-Point Rigidity of the Canonical Stiefel Manifold  
**Assessment date:** 2026-12-11  
**Mathematical priority:** 🟡 Provisional first complete proof  
**Lean formalization priority:** None (未形式化 / Not Lean-formalized)

## Target Open Problem

- **AIM Open Problem #666:** `MColbrook/AIM/problems/666-canonical-stiefel-manifold-injectivity-radius.md` (status `🔵 OPEN` as of last audit on 2026-12-11).
- **Absil & Mataigne (2025), Conjecture 8.4 ($\beta = 1/2$):** *The Ultimate Upper Bound on the Injectivity Radius of the Stiefel Manifold*, *SIAM J. Matrix Anal. Appl.* 46(2), 1145–1167 (`arXiv:2403.02079v3`, DOI `10.1137/24M1644808`).

## Multi-Channel Novelty Screening (2026-12-11)

Targeted searches were conducted across:
- **arXiv** (`math.DG`, `math.NA`, `math.OC`, `2025–2026` preprints on Stiefel injectivity radius, conjugate radius, canonical metric, normal homogeneous conjugate points)
- **Zenodo, viXra, Cambridge Engage, Hexagon**
- **MathOverflow & MathDB & TruReturing**
- **GitHub** (`MColbrook/AIM`, `google-deepmind/formal-conjectures`, `openai/math`, `vexpaer/justsomepaper`)

**Result:** Zero prior proofs, preprints, or formalizations were found resolving the canonical Stiefel injectivity radius $\operatorname{inj}(\operatorname{St}(n,p), g^{\mathrm{can}}) = \sqrt{2}\,\tau$ (nor the Schur-complement isotropy reduction $P_{\mathfrak{h}}\frac{H}{2}\cot(\frac{tH}{2})P_{\mathfrak{h}}$ yielding Theorem 1.2 and Theorem 1.3).

## Closest Prior Work (Explicitly Credited)

1. **Edelman, Arias, & Smith (1998)** (*SIAM J. Matrix Anal. Appl.* 20(2), 303–353): Introduced the canonical Riemannian metric $g^{\mathrm{can}}$ on $\operatorname{St}(n,p)$ and its normal homogeneous submersion structure $O(n)/O(n-p)$.
2. **Rentmeesters (2013)** (Ph.D. thesis, UCLouvain) & **Zimmermann & Stoye (2025)** (*SIAM J. Matrix Anal. Appl.* 46(1), 748–779, `arXiv:2403.01879v3`): Proved the sharp sectional curvature upper bound $K_{\max} = 5/4$, yielding the curvature-based lower bound $\operatorname{inj}(\operatorname{St}(n,p), g^{\mathrm{can}}) \ge \sqrt{4/5}\,\pi \approx 0.894427\,\pi$.
3. **Absil & Mataigne (2025)** (*SIAM J. Matrix Anal. Appl.* 46(2), 1145–1167, `arXiv:2403.02079v3`) & **Stoye & Zimmermann (2024)** (`arXiv:2403.03782v2`): Constructed explicit conjugate points at distance $\sqrt{2}\,\tau \approx 0.913261891591\,\pi$, establishing the upper bound $\operatorname{inj} \le \sqrt{2}\,\tau$ and formulating Conjecture 8.4.
4. **Zimmermann & Stoye (2025)** (*SIAM J. Matrix Anal. Appl.* 46(1), 298–309, `arXiv:2405.02268`): Determined $\operatorname{inj}(\operatorname{St}(n,p), g^{\mathrm{eucl}}) = \pi$ for the Euclidean metric ($\beta = 1$).
5. **Stoye, Mataigne, Absil, & Zimmermann (2026)** (*BIT Numerical Mathematics* 66, article 42, 22 June 2026, `arXiv:2511.01563v2`, Theorem 3.4): Proved that the shortest nontrivial geodesic loop on $(\operatorname{St}(n,p), g^{\mathrm{can}})$ has length $\ell_{\min} = 2\pi$ and determined $\operatorname{inj}$ for $\beta \in (0, 1/3] \cup [2/3, \infty)$, explicitly leaving the canonical metric $\beta = 1/2 \in (1/3, 2/3)$ open because conjugate points strictly precede half-loops.

## Scope & Open Extensions

- The present paper completely settles $\beta = 1/2$ (both $\operatorname{conj}$ and $\operatorname{inj}$, plus full rigidity) for all $n \ge 4$ and $2 \le p \le n-2$, as well as $\operatorname{conj}(\operatorname{St}_{\mathbb{C}}(n,p), g^{\mathrm{can}}) = \tau$ for all $n \ge 2, 1 \le p \le n-1$.
- Non-canonical $\beta \in (1/3, 2/3) \setminus \{1/2\}$ (where the metric is no longer normal homogeneous) remains outside the scope of this paper.
