# Upper irredundance in products of complete multipartite graphs

**Ximing Wang**, with AI assistance · 2026-12-08

For every finite direct product of complete multipartite graphs, including arbitrary unequal part sizes, the upper irredundance number, upper domination number and independence number agree. This resolves Alon–Defant Conjecture 1.2 and the 37 residual cases of Burcroff’s balanced conjecture. The proof also gives strict replacement of nonindependent irredundant sets when there are at least three factors with at least three parts each, an exact value formula, and an exact open-neighborhood profile for arbitrary part sizes. Version 1.1.0 resolves the mixed-size computation asked for in Alon–Defant §6 and adds robustness under vertex deletions.

- [Manuscript source](paper.tex), [expanded irredundance proof](proof.md), and [mixed-profile notes](mixed-profile.md)
- [Priority and subsequent scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)
- Replay: run `python3 verify.py` and `python3 verify_mixed.py` from this directory. The tests corroborate small cases and support calculations; they do not substitute for the general proof. There is no Lean formalization.
- Build the PDF with `pdflatex paper.tex` twice, or `tectonic paper.tex`.

The first-public-proof assessment is provisional, not a claim of peer review or exhaustive priority. The proof credits Alon–Defant's previous rank bound and Boolean reduction explicitly.
