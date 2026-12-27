# MO 518349 — Bipartiteness of loopless polynomial-power graphs

Formalization by Ximing Wang, with AI assistance. Priority audit: 2026-12-08.

- Mathematics: NOT first. [siddsg7, December 2, 2026](https://gist.github.com/siddsg7/a71920d7ae9b024edef0acd4f9273635) proves both squarefree and arbitrary moduli, also giving the exact local loop criterion. [Original MathOverflow question](https://mathoverflow.net/questions/518349/non-bipartite-graphs-with-edges-u-v-such-that-uvd-w-0-and-wd-2a-0).
- Lean: provisional first full formalization of MO 518349, based on targeted public web and GitHub code searches (MO number, product-power graph, mo_518349_general). The December 2 proof gist contains Markdown only. No earlier equivalent Lean proof for arbitrary composite moduli was located.
- The bonus theorem binom_sys_odd_walk_unit is a scoped single-equation unit lemma, not a complete formalization of MO 518368 Part 1. [Earlier broader mathematical proof and Lean source, December 2](https://gist.github.com/siddsg7/5326ad229bf0998fd53022db99105dbc); no novelty claim for this bonus.

## Formal statement and replay

The main Lean theorems MO518349.mo_518349_general and MO518349.mo_518349_squarefree quantify over natural-number representatives for A (all residue classes), positive N, D, D2, and a looplessness assumption, and conclude Bipartite N (Edge N D D2 A). The source uses valuations, modular cancellation, CRT, and odd-walk bipartition. Gemini reports Lean 4.36.0, 14/14 jobs passed, zero sorry/warnings, standard core axioms only; independent repository CI replay pending.

```sh
unzip MO_518349_Lean_Source.zip
cd mo_518349_lean
lake build
lake env lean MO518349/Main.lean
```

The original manuscript is preserved as a historical artifact; its novelty and bonus-scope claims are superseded by this priority audit. The PDF, Google Docs-derived TeX and Python verification script are included.

[CI and automatic release](../../.github/workflows/mo518349-binomial-bipartite-lean.yml).
