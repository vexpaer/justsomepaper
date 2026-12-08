# Upper irredundance in products of complete multipartite graphs

**Ximing Wang**, with AI assistance · 2026-12-08

For every finite direct product of complete multipartite graphs, including arbitrary unequal part sizes, the upper irredundance number, upper domination number and independence number agree. This resolves Alon–Defant Conjecture 1.2 and the 37 residual cases of Burcroff’s balanced conjecture. The proof also gives strict replacement of nonindependent irredundant sets when there are at least three factors with at least three parts each, an exact value formula, and an exact open-neighborhood profile for arbitrary part sizes. Version 1.1.0 resolves the mixed-size computation asked for in Alon–Defant §6 and adds robustness under vertex deletions.

- [Manuscript source](paper.tex), [expanded irredundance proof](proof.md), and [mixed-profile notes](mixed-profile.md)
- [Priority and subsequent scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)
- Replay: run `python3 verify.py` and `python3 verify_mixed.py` from this directory. The tests corroborate small cases and support calculations; they do not substitute for the general proof.
- **Lean 4 formalization**: [lean/](lean/README.md) (pure Lean `v4.33.1`, zero Mathlib, 206 theorems, 0 errors, 0 warnings, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`; build & axiom audit log in [lean/lake_build.log](lean/lake_build.log)). Formally verifies Theorem 1 (Alon–Defant Conjecture 1.2 for arbitrary unequal positive part sizes and strict replacement for $d \ge 3$, $t_i \ge 3$) and §7 vertex-deletion robustness. Sections 5–6 and `stability.tex` remain in the mathematical manuscripts and Python replay scripts.
- Build the PDF with `pdflatex paper.tex` twice, or `tectonic paper.tex`.

The first-public-proof assessment is provisional, not a claim of peer review or exhaustive priority. The proof credits Alon–Defant's previous rank bound and Boolean reduction explicitly.

## v1.2.0: sharp stability without balanced part sizes

The [companion manuscript](stability.tex) proves a dimension-free analogue of Alon–Defant's Theorem 1.7 for arbitrary part sizes in the light regime (every largest part is below half), with the sharp exterior exponent and leading constant. The same sharp exterior estimate holds for near-maximum irredundant sets. When dominant parts are present, including balanced bipartite factors, it classifies maximum independent sets, proves quantitative stability, and exhibits a near-tie obstruction to a gap-independent exact-maximizer estimate. [Stability replay](verify_stability.py) corroborates the finite checks.
