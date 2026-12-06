# A Quantitative Disproof of Aliabadi's Conjecture on Vertical Cancellable Fractions

**Author:** Ximing Wang.

**Priority review (2026-12-04):** mathematical proof 🟡 provisional first; Lean formalization 🟡 provisional first. See [PRIORITY.md](PRIORITY.md). Earlier work on adjacent multi-cancellations is explicitly credited.

This package contains the English manuscript, exact-arithmetic Python verifier, and pure Lean 4.36.0 formalization of a global disproof of Mohsen Aliabadi's Conjecture 5.1 / Problem 5.4 in *The exponential rarity of vertical cancellable fractions*, JCMCC 131 (2026), 495–514, [DOI 10.61091/jcmcc131-24](https://doi.org/10.61091/jcmcc131-24).

## Main theorem

For every integer base \(q\ge 2\) and every nonzero digit \(1\le h<q\),
\[
\limsup_{n\to\infty}\frac{R_{q,h}(n)}{C_{q,h}(n)}
\ge \frac{2}{q+1}.
\]

In base ten this gives a lower bound \(2/11\) for every digit \(h=1,\ldots,9\), so \(R_h(n)=o(C_h(n))\) is false. The result is a limsup statement: it guarantees infinitely many lengths with a fixed positive proportion of marked cancellations belonging to multiply-cancellable pairs.

The proof has three components:

1. A digit-duplication map sends each marked cancellation of length \(n\) to two distinct marked cancellations of length \(n+1\), both belonging to a multiply-cancellable pair. Injectivity and disjointness give
   \[
   R_{q,h}(n+1)+R_{q,h}(n)\ge 2C_{q,h}(n).
   \]
2. The universal length-five witness \([h,h,h,0,0]_q/[h,0,h,0,h]_q\) gives \(C_{q,h}(n)\ge1\) for every \(n\ge5\).
3. A self-contained upper bound gives \(C_{q,h}(n)\le17q^2n^2q^{n-1}\). The recurrence would force growth faster than this bound if \(R/C\) tended to zero.

## Prior work and novelty boundary

The existence of adjacent multiple cancellations is prior work. Aliabadi, Manheim, Nategh, and Shahmohamad (2017), Theorem 11, construct \(p_H\)-cancellable representations with \(p\) consecutive occurrences of a digit \(H\), under a congruence condition. Manheim and Shahmohamad (2019) study cancellation slopes. Manheim and Shahmohamad (2020) prove limit results for a fixed reduced rational number and fixed cancellation data.

Aliabadi's 2026 paper explicitly distinguishes those fixed-rational results from the present global enumeration: its rational number varies with the displayed pair and the family being summed over grows with \(n\). The priority claim here is therefore limited to the uniform injection/recurrence over **all** marked cancellations and the resulting global limsup lower bound. No earlier public proof of that global statement or equivalent Lean formalization was found in the searches recorded in [PRIORITY.md](PRIORITY.md).

## Contents

- [paper.pdf](paper.pdf): supplied seven-page manuscript.
- [paper.tex](paper.tex): LaTeX source exported from the manuscript document.
- [verify_aliabadi.py](verify_aliabadi.py): standalone, zero-dependency exact-arithmetic verifier.
- [AliabadiCancellations_lean4.zip](AliabadiCancellations_lean4.zip): complete Lean project (Lean 4.36.0, zero Mathlib).

## Verification

Run the Python verifier:

~~~bash
python3 verify_aliabadi.py
~~~

Build the Lean project:

~~~bash
unzip AliabadiCancellations_lean4.zip
cd r46_aliabadi_cancellations
lake build
~~~

The Lean archive contains 2,474 lines and 73 theorem/lemma declarations across five modules. The supplied report records a successful Lean build, zero errors/warnings, no sorry, admit, custom axioms, native_decide, or unsafe, and only the standard axioms propext, Classical.choice, and Quot.sound. The Python verifier was independently run during this review and all assertions passed. The manuscript source also compiled to seven pages with pdfLaTeX.

The repository CI rebuilds the Lean archive, audits the principal declarations with #print axioms, runs the Python verifier, and checks that the LaTeX source compiles. A release is published only after those checks pass.

## References

- [Aliabadi (2026), The exponential rarity of vertical cancellable fractions](https://combinatorialpress.com/jcmcc-articles/volume-131/the-exponential-rarity-of-vertical-cancellable-fractions/).
- [Aliabadi, Manheim, Nategh, and Shahmohamad (2017), Cancellable numbers](https://www.researchgate.net/publication/286931855_Cancellable_numbers).
- [Manheim and Shahmohamad (2019), On Slopes of Cancellable Numbers](https://combinatorialpress.com/jcmcc-articles/volume-110/on-slopes-of-cancellable-numbers/).
- [Manheim and Shahmohamad (2020), Some generalizations and limit theorems on cancellable numbers](https://combinatorialpress.com/jcmcc-articles/volume-114/some-generalizations-and-limit-theorems-on-cancellable-numbers/).
