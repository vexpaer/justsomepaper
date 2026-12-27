# Scope and priority audit (2026-12-25)

- Original source: Isaksen–Ismail–Brams–Nealen, *Catch-Up: A Game in Which the Lead Alternates*, G&PD 1(2), 38–49 (2015), [PDF](https://www.nealen.net/papers/catch-up-a-game-in-which-the-lead-alternates-2015.pdf). The original source presents the game and initial-interval draw conjecture, finite minimax results through N=20, and asks about other counter sets and initial unequal scores. Search of the actual PDF for “offset” or “shift” yielded no match.
- [Google DeepMind Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/CatchUpConjecture.lean) models each pick and lists the original conjecture as open, plus two Cowgill nonloss theorems for particular opening responses, [Palomar 000083](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000083&version=1). Those two results do not address translation of all counters.
- [Open Proof Network Catch-Up analytical theory](https://mathematics.distributed.systems/problems/open-erdos-combinatorics.html) has prior Lean results under Arthur Collé's initiated project. The site's “shift invariance” is adding the same constant to both players' scores, not adding a constant to every remaining counter. It also gives complete 3 and 4 counter classifications and arbitrary-size geometrically well-separated pair sets. In particular all four-term arithmetic progressions drawing is known, and is not claimed here. The general translated-counter game-tree reduction and contiguous intervals do not follow from the stated geometric separation theorem.
- Public targeted searches on Catch-Up game translation, shifted counters, integer intervals, and the directly linked source, FC and Open Proof Network references found no matching general translated-counter theorem; there is no claim of exhaustive global priority. The complete justsomepaper Git tree at 490ec228ecee1199c1684a0eccaa8244eb73c9f4 contained no prior Catch-Up project.
- Private Gemini2 Round v20 supplied the initial sum-of-offsets threshold; the corrected count-balanced proof removes its odd-case slope issue and improves the threshold to H(T)+d0. Verified all lengths 4..16 symbolically with exact recurrence, extends the draw case to length 16. This is a scoped original contribution, not the unshifted all-n conjecture and no exclusive claim of first proof of individual finite shifted cases.
- Independent proof and exact verifier reviewed. No Lean, no external acceptance, no release claim.
- Suggested internal rating P/48: difficulty 11, originality 13, importance 8, theoretical reach 9, history/attention 4, innovation 3. The result is a substantive reusable family of game-tree reductions, but its proof is an elementary counting and minimax argument, not an important conjecture resolution.

Independent replay using direct scores for each player, fixed-player min/max, and explicit forced sweep also passed all 26 checks for lengths 4 through 16 at the exact threshold and threshold+1 (7,051,470 states), independently of the symbolic deficit computation.


December 25–26: [Exact physical odd-interval margins](odd-interval-exact-margins/PRIORITY.md). v23 repaired and strengthened: exact low-deficit odd margin m−1−r at a≥max(2m,3m−4−r); parity-compatible middle margin zero; first mismatched r=m margin one. Earlier even strategies and C154 credited; finite-shift duality fails at 21 examples, while the high-shift identity follows on the proved branches. Over ten million states and 70.5 million transitions independently replayed, five status controls pass. Incremental corollaries retain P/54, general middle signs and original a=1 conjecture open; no Lean.


## December 26 — Three adjacent-pair residual boundaries

Independent Gemini2 v24/v25 reconstruction: symbolic infinite-translation Catch-Up value for arbitrary nonoverlapping adjacent unit pairs is bounded above by −1, 0, −1 at deficits r=m−1,m−2,m−3 with m≥2,2,4; m=3,r=0 at most 1. Exact boundary strategies and canonical gap correction, 150 boundary and 102 auxiliary exact minimax checks. Not equality at all spacings, finite physical a=1, or general middle sign; C-154 credited, no Lean. Provisional P/56 (difficulty and originality each +1).

[PDF](adjacent-pair-residual-boundaries/paper.pdf) · [TeX](adjacent-pair-residual-boundaries/paper.tex) · [Scope and priority](adjacent-pair-residual-boundaries/PRIORITY.md) · [Verification](adjacent-pair-residual-boundaries/)

## Four unit pairs with separated gaps (v35) — December 27, 2026

See [scope and references](four-unit-pair-separated-gap/PRIORITY.md) and [manuscript](four-unit-pair-separated-gap/paper.pdf). Repaired exact draw proof for u1≥3,u2≥u1+2,u3≥2u2+1,u4≥u3+2, arbitrary unbounded gaps; opening u1+1 nonloss. 560 games plus 560 openings. A/71 retained. Priority remains provisional, scoped to the explicitly proved results.
