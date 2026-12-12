# MO 133736 — Arithmetic patterns in François Brunault's matrix

**Mathematics:** 🟡 Provisional first structural arithmetic explanation of the principal patterns in MathOverflow 133736.  
**Lean:** 🟡 First public formalization found for the central arithmetic core; the submitted package is partial relative to the manuscript.

## Result

The paper studies the symmetric-CRT matrix arising from François Brunault's construction of generalized polynomials. Its central theorem proves that every column satisfies the generalized-polynomial divisibility property and consequently that
\[
L(n,m)=\operatorname{lcm}\{|z_n-z|:z\in I_m\}\mid B_{n,m}.
\]
This yields p-adic stabilization, periodic divisibility bands, an exact zero criterion, prime-power subdiagonal results, modular restrictions, and factorization constraints.

The manuscript gives a structural explanation of the principal arithmetic patterns. It does not claim a complete classification of the sign-color plot.

## Prior-art and first-publication audit

- [MathOverflow 133736](https://mathoverflow.net/questions/133736/how-to-explain-the-picturesque-patterns-in-fran%C3%A7ois-brunaults-matrix), asked by Stefan Kohl on 14 June 2013, still has no posted answer in the checked page snapshot. François Brunault's 15 June 2013 comment observes that generalized polynomials extend to continuous, 1-Lipschitz maps on \(\mathbb Z_p\); it does not give the explicit matrix-pattern classification proved here.
- [MathOverflow 133315](https://mathoverflow.net/questions/133315/freeness-of-a-zx-module) already contains the generalized-polynomial definition and Brunault's CRT construction. Those are prior results. The present argument extracts systematic distance/LCM divisibility and its matrix-pattern consequences.
- Targeted public GitHub searches for `MO133736`, `brunaultMatrix`, and `brunault_gen_poly`, plus a search of this repository, found no matching earlier project or Lean development.

The priority judgement is **provisional**: the original question has no posted answer and the explicit pattern theorems were not located in the checked literature/code search, but a negative search cannot establish absolute priority.

## Lean formalization scope

The submitted Lean 4.36.0 / `Init`-only package contains six modules and reports `lake build` success (16/16 jobs), zero `sorry`, zero warnings, zero `native_decide`, and only standard core axioms. Repository CI replays the build.

Formalized core:
- alternating enumeration and inverse;
- prime-power jump congruence;
- generalized-polynomial column property and distance divisibility;
- exact zero criterion;
- universal right-side divisibility;
- non-squarefreeness and selected composite-factorization results;
- first-subdiagonal prime-power iff.

Not yet separately formalized:
- second-subdiagonal iff theorem;
- Mersenne-prime formula;
- explicit valuation/periodic-stripe statements and left-side modular-stripe theorem.

Accordingly, Lean status is **partial**, not full-paper Lean verification.

## Independent finite checks

`verification/verify_mo133736.py` passes all five suites:
- generalized-polynomial divisibility for \(m<n<96\);
- jump congruence and p-adic stabilization up to \(N=128\);
- zero criterion and subdiagonal checks up to \(N=256\);
- moduli \(q\in\{47,12,30,45\}\) up to \(N=128\);
- non-primality and non-squarefreeness checks up to \(N=96\).

These are finite consistency checks, not proofs of the infinite theorems. The supplied verifier does not compare all 512×512 source-plot pixels.

## Files

- `paper_mo133736.tex` — corrected manuscript source; Lean scope and finite-check claims are stated accurately.
- `source/paper_mo133736_submitted.tex` — original TeX as received.
- `source/paper_mo133736_original.pdf` — original PDF as received.
- `source/MO133736Lean.zip` — original Lean package.
- `verification/verify_mo133736.py` — independent Python verifier.
- `.github/workflows/mo133736-brunault-matrix.yml` — Lean/Python CI and CI-gated v1.0.0 release.

## References

- F. Brunault, answer to [MathOverflow 133315](https://mathoverflow.net/questions/133315/freeness-of-a-zx-module), 2013.
- S. Kohl, [How to explain the picturesque patterns in François Brunault's matrix?](https://mathoverflow.net/questions/133736/how-to-explain-the-picturesque-patterns-in-fran%C3%A7ois-brunaults-matrix), 2013.

**Author:** Ximing Wang.
