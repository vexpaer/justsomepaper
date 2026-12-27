# Bača–Lin–Miller conjecture on 5-antimagic planar grids

**Ximing Wang, with AI assistance.** December 2026. Priority: provisional first complete proof and provisional first complete Lean formalization.

The original conjecture (Utilitas Mathematica 72 (2007), 65–75) is resolved for all m,n ≥ 2 with (m,n) ≠ (2,2). The construction gives a bijection on all vertices, edges and faces, with interior face weights W(i,j) = W(0,0) + 5(i(n−1)+j). The exterior face is the only face of its size. The excluded 2×2 case is handled by an elementary witness in the manuscript, outside the original conjecture and the Lean theorem.

## Priority
- [Original 2007 paper](https://www.researchgate.net/publication/262722982_Antimagic_labelings_of_grids), concluding conjecture.
- [2011 Hamilton-path paper](https://doi.org/10.1007/s10114-011-9451-x) already handles P_n × P_2.
- [2017 face-antimagic survey](https://ajc.maths.uq.edu.au/pdf/69/ajc_v69_p382.pdf), Conjecture 2 and Theorem 2.15.
- [Gallian, 29th edition, November 6, 2026](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf#page=276), §6.4, ref. [390], still states the general conjecture. Search on December 10, 2026 found no earlier general proof or matching Lean package. Priority remains provisional.

## Artifacts
- [Supplied PDF](paper.pdf) and [TeX](paper.tex).
- [Lean source ZIP](BacaLinMillerGrid_Lean4360.zip): extract and run `lake build` in lean_project. Main theorem: `BacaLinMillerGrid.baca_lin_miller_5_antimagic`. Gemini reports Lean 4.36.0, 14/14 jobs, zero sorry/native_decide, standard core axioms only. Repository CI independently replays the build and gates the release.
- [Python verification](verify_baca_lin_miller_5_antimagic.py) and [certificate](baca_lin_miller_5_antimagic_cert.json).

**Erratum:** the original PDF and TeX Remark 5 print weights 35 and 40 for the 2×2 witness. The correct values are 45 and 50 (sum of vertex and edge labels = 40), as recorded in the JSON. Main theorem unaffected. Original supplied manuscript is preserved.
