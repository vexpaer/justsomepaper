# Celano–Sieger–Spiro Conjecture 6.4 — Lean formalization

**Mathematical priority: not first. Lean priority: provisional.**

The conjecture is from [Celano, Sieger and Spiro, Eulerian polynomials for digraphs (2023/2025)](https://doi.org/10.5070/C65165026). [Shivam Patel's prior MathDB proof](https://mathdb.com/p/359927/the-multipartite-orientation-conjecture-for-the-multiplicity) predates this December 2026 artifact and also gives the exact 2-adic valuation of the first nonzero coefficient. This entry claims only candidate novel Lean formalization; the original manuscript in the archive retains its historical, superseded novelty statement.

For every complete multipartite orientation D with r odd-sized parts, the multiplicity of -1 in A_D(t) is floor(r/2). The main theorem is `Conjecture64.conjecture_6_4`, with explicit orientation hypothesis and integer-polynomial factorization and nonvanishing conclusion. Gemini reports Lean 4.36.0, no Mathlib, no sorry, standard axioms; collection CI replay is pending.

## Reproduction

The [original byte-preserved ZIP](Round14_Conjecture64_Complete_Multipartite_Eulerian_Multiplicity.zip) contains the complete Lean source project, PDF, TeX, Python verifier and historical README. Extract before building:

```sh
unzip Round14_Conjecture64_Complete_Multipartite_Eulerian_Multiplicity.zip -d artifact
cd artifact/lean_project
lake build
lake env lean Conjecture64/MainTheorem.lean
cd ..
python3 verify.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/celano-sieger-spiro-conjecture-6-4-lean.yml) · [Release after successful CI](https://github.com/vexpaer/justsomepaper/releases/tag/celano-sieger-spiro-conjecture-6-4-v1.0.0).

Priority review: GitHub searches for Celano/Sieger/Spiro, Eulerian/multipartite and conjecture_6_4 found no matching prior Lean theorem; [trureturing IntegerRoots](https://github.com/the-omega-institute/trureturing/blob/f6cebdecb696c8d98e5d01e73a64e32205756987/D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots.lean) addresses Question 6.5. AI assistance: Gemini.
