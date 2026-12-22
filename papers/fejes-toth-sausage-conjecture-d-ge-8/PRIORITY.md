# Priority and Prior Work Assessment

> **Priority correction (2026-12-12):** An earlier, broader public proof claim has been identified: https://arxiv.org/abs/2612.12173. The first-resolution claim below is historical and superseded; independent analytic-method novelty is unresolved. The original assessment is preserved for traceability. See [independent reassessment](RATING.md). No independent validity determination is made here.


## December 22 follow-up

The companion method is extended to dimensions six and seven in [the new supplement](supplement-d6-d7.pdf). Its disjoint transverse-cap argument and finite rational Taylor certificate are distinct from the original pointwise angular bound. Stolzenberg (arXiv:2612.12173v1, December 7) already claims the theorem for all dimensions $d\ge5$ with Lean verification; therefore no first-resolution claim is made. Both approaches share the Voronoi-cell/solid-angle framework. Novelty of the particular cap estimate is provisional and the new supplement is not Lean-verified.

## Historical Status Summary

- **Mathematical priority**: 🟡 **Provisional first** purely analytic proof and exact equality characterization of L. Fejes Tóth's Sausage Conjecture (1975) for **all dimensions $d \ge 8$**.
- **Lean formalization priority**: None (**未形式化** / not formalized in Lean 4).

*Note on cautious language*: "Provisional first" means that no earlier proof covering all $d \ge 8$ (or any all-$d \ge d_0$ bound below $d = 40$) was found in targeted multi-channel searches conducted on 2026-12-08; it does not certify exhaustive worldwide search or peer review.

## Documented Prior Art

1. **L. Fejes Tóth (1975)**, *Research Problem 13*, Period. Math. Hungar. 6, 197–199 (also Croft–Falconer–Guy 1991, *Unsolved Problems in Geometry*, Problem D9): Formulated the Sausage Conjecture for all $d \ge 5$.
2. **U. Betke, M. Henk, and J. M. Wills (1994)**, *Finite and infinite packings*, J. Reine Angew. Math. 453, 165–191: Established the local Voronoi-cell / parametric-density framework and proved the conjecture for all $d \ge 13{,}387$.
3. **U. Betke and M. Henk (1998)**, *Finite packings of spheres*, Discrete Comput. Geom. 19, 197–227: Improved the general threshold to all $d \ge 42$ (inequality form) using Rogers's simplex bounds.
4. **M. Henk and J. M. Wills (2020/2025)**, surveys (arXiv:2005.04267, arXiv:2407.20169): Confirm $d \ge 42$ as the published general benchmark and $5 \le d \le 41$ as open.
5. **J. Chun and M. Henk (2026)**, *Fejes Tóth's sausage conjecture for $d \ge 40$* (cited in Palomar entry `PALOMAR-2026-12-03-000076`): Improved the general threshold to $d \ge 40$ including the equality case.
6. **R. Stolzenberg (Dec. 2, 2026)**, Palomar Registry `PALOMAR-2026-12-03-000076` v1 (`https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000076&version=1`): Computer-assisted, Lean 4-verified proof strictly for the single isolated dimension **$d = 24$** ("Other dimensions are not part of this entry").

## Multi-Channel Novelty Check (2026-12-08)

Targeted web and repository searches across arXiv, Zenodo, viXra, Palomar Registry, ProofAtlas (`proofatlas.ai/collaboration/sausage-conjecture/`), Wolfram MathWorld (`mathworld.wolfram.com/SausageConjecture.html`, updated Dec. 1, 2026), Wikipedia, MathOverflow, and GitHub found no public proof of L. Fejes Tóth's Sausage Conjecture for all $d \ge 8$ (nor any general all-$d \ge d_0$ bound with $d_0 < 40$). Dimensions $d \in \{5, 6, 7\}$ remain open.
