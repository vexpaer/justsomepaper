# Priority review — Aliabadi vertical cancellable fractions

**Review date:** 2026-12-04  
**Mathematical proof:** 🟡 provisional first public global disproof.  
**Lean formalization:** 🟡 provisional first public formalization of the global disproof.

## Result under review

The manuscript proves, for every base \(q\ge2\) and digit \(1\le h<q\),
\[
\limsup_{n\to\infty}\frac{R_{q,h}(n)}{C_{q,h}(n)}
\ge\frac{2}{q+1},
\]
and therefore refutes Aliabadi's decimal Conjecture 5.1 / Problem 5.4, \(R_h(n)=o(C_h(n))\).

The proof's new global step is the digit-duplication injection on **every** marked cancellation. The two images are separately injective and disjoint, yielding
\[
R_{q,h}(n+1)+R_{q,h}(n)\ge2C_{q,h}(n).
\]
Together with eventual non-emptiness and the exponential upper bound for \(C_{q,h}(n)\), this forces the positive limsup.

## Prior work credited

1. **Aliabadi, Manheim, Nategh, Shahmohamad (2017), “Cancellable numbers,” JCMCC 102, 45–54.** Theorem 11 constructs \(p_H\)-CN representations with \(p\) consecutive cancellations of digit \(H\), subject to a congruence condition. Thus the existence and general idea of adjacent multi-cancellations are not claimed as new. [Full-text copy](https://www.researchgate.net/publication/286931855_Cancellable_numbers).
2. **Manheim and Shahmohamad (2019), “On Slopes of Cancellable Numbers,” JCMCC 110, 3–7.** Studies the geometry/slope of cancellation lines. [Article](https://combinatorialpress.com/jcmcc-articles/volume-110/on-slopes-of-cancellable-numbers/).
3. **Manheim and Shahmohamad (2020), “Some generalizations and limit theorems on cancellable numbers,” JCMCC 114, 361–371.** Its limit theorems count representatives of a fixed rational \(L/M\) with fixed cancellation data. [Article](https://combinatorialpress.com/jcmcc-articles/volume-114/some-generalizations-and-limit-theorems-on-cancellable-numbers/).
4. **Aliabadi (2026), “The exponential rarity of vertical cancellable fractions,” JCMCC 131, 495–514.** Published online 2026-08-12; states Conjecture 5.1 / Problem 5.4 and leaves the global multiplicity question open. Its introduction explains why the fixed-rational limit results from 2020 do not supply the uniform majorant needed for the global \(n\)-dependent family. [Article and DOI](https://combinatorialpress.com/jcmcc-articles/volume-131/the-exponential-rarity-of-vertical-cancellable-fractions/).

## Priority searches

- Exact-title, conjecture-number, and theorem-expression searches returned the original Aliabadi article and the related prior cancellable-number literature, but no earlier public proof of the global limsup bound or recurrence.
- arXiv-indexed searches for “vertical cancellable fractions,” “Aliabadi's Conjecture,” and the \(2/(q+1)\) bound found no matching preprint.
- Public GitHub code searches for AliabadiCancellations, vertical cancellable fractions, and limsup_ratio_ge returned no matching implementation.
- The target repository had no existing Aliabadi/cancellable-fractions project path before this commit.

## Novelty assessment

The following distinction is essential:

- **Prior:** adjacent \(p_H\)-cancellable families and existence of multiple adjacent cancellations (2017).
- **Provisional first:** a uniform, injective, disjoint digit-duplication construction applied to every marked cancellation, the recurrence \(R(n+1)+R(n)\ge2C(n)\), and the global positive limsup lower bound refuting Conjecture 5.1 / Problem 5.4.
- The explicit length-five witness is a convenient universal non-emptiness certificate; the priority claim does not rest on adjacent cancellation existence alone.

The search supports a provisional first-publication assessment, not an absolute guarantee of worldwide priority. The same applies separately to the Lean priority assessment.

## Lean audit

- Lean 4.36.0; zero Mathlib; 2,474 lines; 73 theorem/lemma declarations across five modules.
- Main declarations include two_C_le_R_succ_add_R, C_pos_ge_five, C_upper_bound, limsup_ratio_ge, and disproof_aliabadi_conjecture_5_1.
- Source inspection found no sorry, admit, custom axiom, native_decide, or unsafe; no Mathlib imports.
- The supplied Gemini report says the build passed. Per the project intake rule, that result is accepted without a second local Lean compilation. The supplied Python verifier was independently executed and all assertions passed.
- No equivalent public Lean formalization was found in the code searches above.

## Repository status

The paper and Lean project are stored together under papers/aliabadi-vertical-cancellations/ because the mathematical proof is the primary contribution. The workflow rebuilds Lean, audits the main declarations, runs Python verification, compiles the manuscript, and publishes a release only after CI succeeds.
