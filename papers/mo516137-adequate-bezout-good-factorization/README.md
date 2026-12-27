# MO 516137 — Adequate Bézout domains and good factorization

Provisional first mathematical resolution; first matching Lean formalization found in the searches conducted 2026-12-07. The classical valuation-domain construction itself is not claimed new. The main theorem characterizes ideal-radical good factorization as adequacy plus Krull dimension at most one, with explicit rank-two counterexample. The Jacobson-radical variant is equivalent to adequacy.

## Priority
- [Original question](https://mathoverflow.net/questions/516137/): no answer found at review.
- [Preu, LCM splittings in GCD domains, Remark 2.3](https://arxiv.org/html/2610.23799v1): explicitly records lack of an adequate non-GF example.
- [L’Innocente and Point, section 5.2](https://arxiv.org/html/1604.05922): Jacobson-radical good factorization and prior implication to adequacy. The ideal radical used in MO 516137 is distinct.
- GitHub keyword searches MO516137 and HasGoodFactorization found no matching prior formalization; web searches of Mathlib and relevant Lean code also found no exact result. Priority provisional, not exhaustive.

## Artifacts and verification
- paper.pdf and paper.tex: supplied manuscript.
- MO516137_Lean_Source.zip: original pure Lean project (no Mathlib); Gemini reports Lean 4.36.0, 18/18 build jobs, 0 sorry, 0 warnings, standard core axioms only. Build accepted as reported, not independently executed during review.
- verify_mo516137.py: supplied Python script.
- Main declaration: MO516137.MO516137_complete_resolution. CI builds and audits this declaration; release gated on success.

Run: unzip MO516137_Lean_Source.zip -d lean-build; cd lean-build; lake build.
