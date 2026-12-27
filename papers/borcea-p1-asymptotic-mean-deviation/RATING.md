# O.W.L. current reassessment — 2026-12-24

**Provisional A / 73** for the completed independent asymptotic proof, under [policy v1.3](../../RATING_POLICY.md). Historical Pending and O/90 assessments follow unchanged for provenance.

| Dimension | Points | Evidence |
| --- | ---: | --- |
| Difficulty | 19 | Corrected all offsets using median geometry, complex Gaussian estimates, polynomial nonvanishing and a loss-sensitive singular argument. |
| Originality | 15 | The independent repaired route and centered product estimate are substantive; first-proof priority cannot be established because the initial draft had gaps and Zhang's later all-degree claim preceded this completed revision. |
| Importance | 15 | The strongest p=1 endpoint of the longstanding asymptotic variance problem; no credit for the already-known p=2 or p=∞ results or the finite-degree problem. |
| Reach | 12 | Uniform explicit threshold for every polynomial and all p≥1 by power-mean monotonicity; reusable median-tail and centered-product techniques. |
| History and attention | 8 | Published problem (Khavinson et al. 2011), sustained Sendov/variance research, recent independent structural and full-degree claims. |
| Method innovation | 4 | Degree-sensitive loss comparison, no fixed error assumption at the singular boundary, combined exact analytic/certificate methods. |
| **Total** | **73** | A gates pass; E originality/score and O gate do not. |

[Consolidated proof](paper.pdf) and [final medium proof](medium-offset.pdf); all five exact arithmetic replays passed, as did the two PDF builds. Scope: n≥10^3500, mathematics complete through all offsets in the revised route, external refereeing and first-proof priority not claimed. New proof not fully Lean formalized. Historical O/90 is not restored merely because the original threshold theorem is now proved. Reassess if independent literature/priority evidence changes.

---

# O.W.L. reassessment — 2026-12-24

**🥚 Pending (historical O/90 provisional).** The proof audit identified concrete gaps in the outer-root reduction, product-suppression argument, projection convention, scalar maximum, endpoint-uniform kernel, and Case 2 estimate. [Analytic repairs](analytic-repair.pdf) establish rigorous replacements for these steps. The full contour, local-stability and interval-certificate closure and priority are still under audit. A later all-degree claim was posted December 18 (see [PRIORITY](PRIORITY.md)). This does not erase the original December 8 evidence but excludes a defensible current O assessment until the remaining proof is independently established. Preserve the full research route and historical assessment below.

---

# O.W.L. independent reassessment (v1.3)

**🐦‍🔥 **O** / 90 — provisional · 2026-12-12**

Previous: O / 95. [Previous assessment and files](https://github.com/vexpaer/justsomepaper/tree/1d6c9c4e4d1b2d66fe50677e298eb3b0e14058ea/papers/borcea-p1-asymptotic-mean-deviation).

| Dimension | Score | Reference anchor |
| --- | ---: | ---: |
| difficulty | 23 | 25 |
| originality | 23 | 25 |
| importance | 18 | 20 |
| reach | 13 | 15 |
| history attention | 8 | 10 |
| method innovation | 5 | 5 |
| **Total** | **90** | 100 (reference only) |

## Independent judgment

A claimed unconditional sufficiently-large-degree proof at the strongest p=1 endpoint resolves the asymptotic form of the published Borcea hierarchy, analogous in scope to a major asymptotic polynomial-geometry theorem. Finite degrees below the explicit threshold remain open; no credit for previously established Sendov or quadratic results. Retain as borderline O subject to specialist audit.

- **Problem significance:** 18 (importance reference 20); only the stated contribution is scored.
- **Breakthrough significance:** Credit the exact new scope and exclude the parent problem's unresolved parts and prior results.
- **Independent theoretical impact:** 13 (reach reference 15); O gate provisionally supported.
- **A gate:** pass; **E gate:** pass; **O gate:** provisional pass.

## Evidence and limits

- https://arxiv.org/abs/1010.5167
- https://arxiv.org/abs/2610.02035
- https://arxiv.org/abs/2610.12499
- https://arxiv.org/html/2609.19126v1
- https://mathworld.wolfram.com/BorceaVarianceConjecture.html
- https://github.com/vexpaer/justsomepaper/blob/main/papers/borcea-p1-asymptotic-mean-deviation/paper.tex
- https://github.com/vexpaer/justsomepaper/blob/main/papers/borcea-p1-asymptotic-mean-deviation/RATING.md
- https://github.com/vexpaer/justsomepaper/blob/main/papers/borcea-p1-asymptotic-mean-deviation/PRIORITY.md
- https://github.com/vexpaer/justsomepaper/blob/main/papers/borcea-p1-asymptotic-mean-deviation/verify/verify_all.sh
- https://aixiv.online/abs/2612.03938
- https://github.com/vexpaer/justsomepaper/tree/1d6c9c4e4d1b2d66fe50677e298eb3b0e14058ea/papers/borcea-p1-asymptotic-mean-deviation

Independent conservative scope-and-evidence reassessment of repository claims; not a line-by-line mathematical proof audit, fresh Lean replay, exhaustive priority search, or external validation. For projects other than the two specifically identified priority corrections, existing priority evidence is retained and not independently certified.

The original assessment and proof materials remain accessible in Git history. The grade evaluates the mathematical contribution described above and does not certify its correctness or priority.

**Second audit update (December 24):** The complete small-offset regime is now established for n ≥ 10^3500 and 0 < r ≤ 1/2000. [Proof](small-offset.pdf), [734-center exact rational certificate](verify/gaussian_grid.py). This is a substantive replacement of Theorem 54, not just diagnostics. Intermediate and large-offset regimes are still under audit. Keep Pending (historical O/90) without deriving a new grade from this partial closure; no full proof priority or Lean claim.

**Third audit update (December 24):** [Uniform large-offset theorem](large-offset.pdf) now proves 40 ≤ r ≤ (n−1)/10^8, using [exact scalar bounds](verify/check_large.py) and the previous Gaussian certificate. Intermediate and remaining macroscopic cases still unproved. Pending (historical O/90) remains; no partial theorem is mislabeled an unconditional resolution.

**Fourth audit update:** [Macroscopic proof](macroscopic-offset.pdf) establishes all remaining large offsets up to n/2, so combined with previous repairs all r ≥ 40 and all 0 ≤ r ≤ 1/2000 are covered. Intermediate range remains unresolved, and the full result and priority remain Pending (historical O/90). [Exact replay](verify/check_macro.py).
