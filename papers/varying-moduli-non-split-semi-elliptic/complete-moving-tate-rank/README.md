# Complete moving Tate-grid rank and relations

Ximing Wang, South China University of Technology (Dec 24, 2026).

[PDF](paper.pdf) · [TeX](paper.tex) · [Exact replay](verify.js).

New exact rank formula for arbitrary finite complete positive moving slopes, gcd/lcm inclusion–exclusion, product exponent-grid alternative, pairwise distribution generators for the entire rational kernel, rank of any arbitrary omitted subset via a projected relation matrix, and laminar support rank for incomplete divisibility chains. The forbidden coincident label is handled exactly. For n=6, slopes {1,2,3,6}, rank=119 with 143 actual columns; {2,3}, rank=71 with one relation. The theorem evaluates the existing Tate-grid functional rank under its previous analytic hypotheses; the original Schanuel bound remains false as printed. No numerical specialization, Lean or external review.

Run `node verify.js`: independent BigInt Gram ranks and formula checks 84, forbidden labels 17, incomplete laminar 120, telescopes 9, relation span 36, arbitrary mixed-grid deletions 36, and explicit Cartesian fixture. Prior classical two-flag, laminar and distribution methods are credited. No absolute priority claim.
