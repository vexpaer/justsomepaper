# OEIS A380179

**Author:** Ximing Wang.

An Exact r-Stirling Decomposition of OEIS A380179: Proof and Lean 4 Formalization of Kurkov's Conjecture.

- [Original problem](https://oeis.org/A380179)
- [PDF](paper/oeis_a380179_paper.pdf)
- [TeX](paper/oeis_a380179_paper.tex)
- [Original archive](original/oeis-a380179-lean.zip)
- Lean source: `380179.lean` (extracted byte-for-byte from the original archive by the publication workflow).

The manuscript gives a diagonal reindexing into classical r-Stirling numbers and derives Kurkov's row-sum conjecture. Broder's alternating formula and the r-Bell identities are prior work. Priority is provisional; the supplied build claims have not yet been independently reproduced. This is AI-assisted research.

## Independent verification, 2026-12-24 (Beijing)

Independent exact tests compare the 55 published [A380179](https://oeis.org/A380179) entries, 496 rational double sums, 3,403 [A108087](https://oeis.org/A108087) r-Bell entries, and 82 [A347420](https://oeis.org/A347420) terms. The script verifies 82 row-sum identities, 3,321 positive/boundary triangle entries and independently enumerates 142,418 restricted-growth strings through n=10 to check the marked-prefix combinatorial interpretation of A347420. Run `python verify_a380179_data.py A380179.html b347420.txt b108087.txt` with the public entry HTML and the two corresponding b-files. The finite check is not a proof of the all-n bridge. The audited Lean declarations `T_eq_rStirling_sum`, `T_ge_stirling2_nat`, `conjecture_A380179`, `conjecture_A380179_nat`, and `rBell_succ` use the manuscript's r-Bell definition.

[Recorded CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46121221973/job/140905952544) completed the actual build and axiom audit at Formal Conjectures commit `f606af160664c5a10952e9a957b100a1cd45bbeb` (Lean 4.33.1): all 5 named declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The Lean file blob `ac2b1acc3270b9538a5036ab2965254e30bd45d5` is byte-identical on release tag `oeis-a380179-v1.0.0`, the CI commit and the checked main revision. This is verification of an existing successful CI log plus a fresh independent data replay, not a newly executed local Lean build. Historical author-supplied status above is superseded for these named declarations.

The corresponding Left to Solve statement already has [merged proof PR #56709](https://github.com/lefttosolve2/open-math-agents/pull/56709); no duplicate proof is proposed. This audit is supporting evidence for the existing OEIS entry and source attribution, not a new sequence submission or claim of global priority. The OEIS public entry and editorial review status are separate from mathematical validation.


## Exact extension of the existing triangle (December 25, 2026)

[Row-major values for rows 0–44, indices 0–1034](a380179_data.txt) and [independent exact verifier](verify_a380179_extension.py). The official A380179 entry currently supplies 55 terms (rows 0–9). The literal double sum evaluated with an exact integer common denominator and the separate r-Stirling decomposition agree at all 1,035 positions. All 55 published entries and 46 available A347420 row-sum identities (n=0..45) match. All boundary and positivity checks pass. Run `python verify_a380179_extension.py b380179.txt b347420.txt` with the two official b-files to reproduce and check the extension. The data are for the existing OEIS entry, not a new sequence, actual OEIS submission, or a claim of authorship of the original sequence.

## Corrected A380971 cross-sequence identity (December 25, 2026)

[All-index proof](A380971-CORRECTION.md) · [independent exact verifier](VERIFY-A380971-CORRECTION.py) · [audit](A380971-CORRECTION-AUDIT.txt). For the second conjecture in A380971, the printed binary-weight inequality ≤ must be reversed to ≥. The literal formula fails at n=2,k=0 (1 versus 3), while the corrected formula holds for every 0≤k<n via an exact signed binary-row polynomial identity. Existing Robert Joseph Left to Solve refutation of the **first** conjecture is credited; we do not claim first refutation of the conjunction. Exact replay checks 666 rational entries, 3,321 r-Stirling entries, 16,384 binary polynomials, 3,240 grouped coefficients, and 1,035 fixed data terms. No new Lean or OEIS submission, no global priority claim.

## Corrected first A380971 identity and full-row conjugation (December 25, 2026)

[All-index proof](A380971-FIRST-IDENTITY.md) · [exact verifier](VERIFY-A380971-FIRST-IDENTITY.py) · [audit](A380971-FIRST-IDENTITY-AUDIT.txt). The first printed identity requires the all-ones baseline of length wt(k)+1, not wt(k). Binary-row polynomial conjugation gives the corrected identity and all row coefficients. The all-ones auxiliary identity has a prior Lean proof by @marcusbuffett (credited); the prior LTS refutation of the printed first formula by Robert Joseph is also credited. Together with the second corrected weight inequality above this gives proved corrections of both false formulas. Exact checks: 24,576 conjugation coefficients, 8,704 corrected top entries, 56,576 complete row entries, 403 baseline cases, and all 160 currently published A380944/A380971 data values. New corrections not Lean-formalized; no exclusive priority, external submission or rating inflation.

## Exact binary reconstruction of A380971 rows (December 27, 2026)

[Zero-run formula and both inverse constructions](A380971-ROW-RECOVERY.md) · [exact verifier](VERIFY-A380971-ROW-RECOVERY.py) · [audit](A380971-ROW-RECOVERY-AUDIT.txt). Every nonzero row determines its original positive integer, with a triangular geometric-sum formula and an independent last-digit decoder. A row is zero exactly at all-ones indices (and zero); its nonzero support and first nonzero coefficient are determined by the last nonempty zero run. Checked 200,000 consecutive rows and 1,000 random binary words. This new mathematical supplement is not separately Lean-formalized or externally submitted.

## Fixed-weight aggregate recurrence and extremal rows (December 27, 2026)

[Exact rational generating function, minimal recurrence and extremal rows](A380971-WEIGHT-AGGREGATES.md) · [verifier](VERIFY-A380971-WEIGHT-AGGREGATES.py) · [audit](A380971-WEIGHT-AGGREGATES-AUDIT.txt). All fixed binary weights and zero counts: sharp minimal recurrence order, leading asymptotic and componentwise extrema with unique extremizing binary words. Exact checks: 17,010 aggregate coefficients, 1,540 poles, 32,767 words and 1,982 adjacent swaps. Mathematical supplement only; no separate Lean or OEIS submission.

## Mixed moments and limiting logarithmic row simplex (December 27, 2026)

[All mixed-moment rational generating functions, exact dominant asymptotics and limiting uniform simplex](A380971-MIXED-MOMENTS.md) · [verifier](VERIFY-A380971-MIXED-MOMENTS.py) · [audit](A380971-MIXED-MOMENTS-AUDIT.txt). For fixed weight, every nonnegative mixed moment has rational generating function and an explicit dominant positive rational constant; the normalized logarithmic row converges to a uniform simplex with determinant-one coordinate transform. Exact checks of 6,275 coefficients, 32,767 complete words, 245,760 inequalities, 1,496 aggregate moments and six limiting coefficient comparisons. Not separately Lean-formalized or submitted to OEIS.

## Independent data extension for A380944 and A380971 (December 27, 2026)

[Existing A380944](https://oeis.org/A380944) [0–9999](A380944-DATA.txt) and [existing A380971](https://oeis.org/A380971) [0–11197](A380971-DATA.txt), with [independent exact verifier](VERIFY-A380971-A380944-DATA.py) and [replay log](A380971-A380944-DATA-AUDIT.txt). Both original sequences are by Mikhail Kurkov (2025); the new files are computed extensions of existing entries, not new sequence claims. The public b-files supplied 78 and 82 terms respectively at verification time. A380971 includes complete integer rows 0–2047, omitting exactly the 12 empty rows and retaining leading zero coefficients within nonempty rows. The digit-recursive row generator and an independent sum over individual zero-digit contributions agree at 64,608 coefficients; the independent A380944 recurrence and the polynomial conjugation agree at 74,608 coefficients. All 160 official prefix entries matched. Run `python VERIFY-A380971-A380944-DATA.py b380944.txt b380971.txt` with the official b-files to verify the saved tables. No new Lean proof, editorial draft, OEIS submission or exclusive priority claim.
