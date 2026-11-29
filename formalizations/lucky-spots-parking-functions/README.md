# Lucky Spots in Parking Functions

**Author:** Ximing Wang (Vexpaer), with substantial generative-AI assistance.

## Scope and attribution

This project formalizes results on lucky spots in parking functions, targeting Conjecture 13 and Question 15 of Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens and Marshall Moats, *Lucky Cars and Lucky Spots in Parking Functions*, JIS 29 (2026), Article 26.1.1 ([original article](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.pdf), [arXiv:2412.07873](https://arxiv.org/abs/2412.07873)).

The archived priority review dated 28 November 2026 identified a prior mathematical solution by Shivam Patel (MathDB problem #366204, August 2026), covering Conjecture 13 and a general enumeration formula that also covers Question 15. Accordingly, no first mathematical proof of either target is claimed. The simplified binomial formulas, OEIS A374533 penultimate-spot formula, and fixed-distance asymptotics may represent additional contributions; their mathematical novelty is not established. No equivalent prior complete Lean formalization was identified in that review; Lean priority is provisional.

## Files

- [Original manuscript PDF](paper/lucky_spots_parking_functions.pdf) and [TeX](paper/lucky_spots_parking_functions.tex)
- [Lean source](LuckySpotsParkingFunctions.lean) (original, unmodified)
- [Original README](original/README.md) and [original ZIP](original/lucky-spots-parking-functions-lean.zip)

The original archive and all four extracted files have been checked against their original Git blob hashes. The original manuscript and README are preserved as historical research artifacts; their priority statements are superseded by the assessment above. The original README reports a successful Lean build; independent replay in this collection is tracked by [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/lucky-spots-parking-functions-lean.yml).

## Reproduce

The added Lake configuration pins Lean and Mathlib to v4.33.1, matching the original README's Lean version.

```sh
cd formalizations/lucky-spots-parking-functions
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit checks these main declarations in namespace `LuckySpotsParkingFunctions`:

- `luckySpotCount_master_formula`
- `conjecture_13_polynomial_form`
- `conjecture_13_asymptotics`
- `question_15_dual_formula`
- `question_15_penultimate_closed_form`
- `question_15_asymptotics`

A successful CI run must compile the project and check that the named declarations depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Verification and mathematical novelty are tracked separately.
