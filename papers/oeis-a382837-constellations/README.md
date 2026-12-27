# OEIS A382837 — Finite constellations and odd terms

**Author:** Ximing Wang.

Imported 2026-11-30. The original even-gap conjecture has an earlier proof and Lean formalization in [open-math-agents PR 20036](https://github.com/lefttosolve2/open-math-agents/pull/20036), merged 2026-11-28. Credit is due to Jaiswal for the conjecture and KoaOkano/Codex for the earlier formal solution. The finite-constellation, odd-gap and positive-density strengthenings are the focus of this import; their priority is not established.

- [TeX manuscript](Jaiswal_OEIS_A382837_Manuscript.tex) (reviewed version)
- [Original prose manuscript](Jaiswal_OEIS_A382837_Manuscript.md) (retained for provenance; earlier review identified inconsistencies, so prefer the TeX)
- [Lean source](A382837Constellations.lean) · [Python script](verify_a382837.py) · [Submission documentation](SUBMISSION_README.md)

The Lean source was imported from a native Google Doc and its proof scripts subsequently repaired without weakening the audited main theorem statements.

Independent GitHub Actions replay on 2026-11-30 at commit [`849ff0aaac`](https://github.com/vexpaer/justsomepaper/commit/849ff0aaacd7e6743a8c4c52bb9b5942add11b32) **passed**: Lean 4.24.0, successful `lake build`, no `sorry` warnings, and [selected-declaration axiom audit](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550648) passed. Audited declarations: `OEISA382837.exists_constellation_arithmetic_progression`, `OEISA382837.jaiswal_conjecture_strong`. Their dependencies are limited to the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (or a subset). Mathematical priority of the strengthenings remains unconfirmed.

```sh
lake update
lake exe cache get
lake build
```

## December 23 independent audit and density improvement

[Exact lower-density certificate](DENSITY_CERTIFICATE.md) proves an exact rational lower-density bound of approximately 0.060554889614, strictly above 6%, versus the lower bound 1/210 currently recorded in the OEIS entry. Two independent integer enumerations agree, and all 10,000 published terms were replayed. The density bound is not Lean-formalized and does not establish existence of a natural density. Original even-gap priority is credited above; the original prose archive is not the current attribution statement.

## December 24: improved certificate and partial Lean verification

Extending the cofactor prefix to B=58 with the unchanged modulus verifies the strictly stronger lower-density bound 30053165375655708163/488837377157850670950 > 6.1% (0.061478861437). Both exact independent Python enumerations pass. New standalone [Lean core](A382837DensityCore.lean), [kernel arithmetic](A382837DensityArithmetic.lean) and [bridge](A382837DensityBridge.lean) compile under Lean 4.24.0; they prove the scaled alternating cofactor bound and periodic count implication, the B=15 and B=23 numerical class sums, and the B=58 cofactor-bound specialization. The full B=58 class-weight sum and integration of the totient and divisor-list bridges remain unformalized. See [updated density certificate](DENSITY_CERTIFICATE.md) for exact scope and reproduction. No new release or OEIS submission.

## December 24 sharper density bound

[Forced-cofactor dynamic program](FORCED_COFACTOR_DENSITY.md) proves lower asymptotic density ≥6598006717913813791/103692776972877415050 >6.36% (0.0636303406132). The same 884736 gcd classes give 689018 certified classes; new cofactor correlation and integer dynamic programming independently verified. Run [certificate](density_forced_cofactor.py) with `--cutoff 1000` and optionally `--independent` for reverse DP. Earlier Lean core remains partial; the new certificate does not prove natural density existence or full formalization. No OEIS submission or new release.

## December 24: quantitative rarity of odd members

[Odd-part density and exclusion bound](ODD_DENSITY.md) proves that no odd term lies below 5.9962×10^40, gives a rigorous odd-part upper asymptotic density <8.2×10^-21, and a positive explicit lower density >8.45×10^-62. All 147456 odd gcd classes, Bell moment arithmetic, and the periodic lower family are checked by [odd_density.py](odd_density.py). This quantifies the earlier odd-family theorem rather than re-claiming it; the bounds are not Lean-formalized and do not establish natural density or the exact first odd member.


## December 24: independent natural-density proof and refined bounds


[Independent density proof and new quantitative bounds](natural-density/paper.pdf): tharunekam publicly proved the qualitative positive natural-density theorem on December 4, 2026 ([PR 93](https://github.com/tharunekam/math-work/pull/93)), with a separately verified [standalone Lean proof](https://github.com/tharunekam/math-work/pull/103). The distinct Ford-based isolated-prime coupling, joint shifted-pattern formulation, certified rational enclosures, and improved quantitative bounds are retained with corrected attribution ([priority](natural-density/PRIORITY.md)). The lower bound exceeds 0.06363; conditioning on medium primes and a parity dynamic program gives a new exact upper bound below 0.273818. Existing audited constellation/gap declarations are unchanged; no new Lean or external submission.
