# Two disjoint stars — super edge-magic characterization

**Repository class:** Lean-only formalization of previously established graph-labeling results.  
**Formal target:** Gallian's 2026 Dynamic Survey, 29th edition, §5.2, Conjectures [1091] and [1092].

## Mathematical priority

- **The super edge-magic characterization is not new.** J. Ivančo and I. Lučaničová, [*On edge-magic disconnected graphs*](https://doi.org/10.55937/sut/1057898710), *SUT Journal of Mathematics* **38**(2) (2002), 175–184, Theorem 3, prove that for all positive m,n, K_{1,m} ∪ K_{1,n} is super edge-magic if and only if (n+1) divides m or (m+1) divides n. This is the complete statement of Conjecture [1091].
- **The deficiency statement is also known.** R. M. Figueroa-Centeno, R. Ichishima and F. A. Muntaner-Batle, [*Some new results on the super edge-magic deficiency of graphs*](https://combinatorialpress.com/article/jcmcc/Volume%20055/vol-055-paper%202.pdf), *Journal of Combinatorial Mathematics and Combinatorial Computing* **55** (2005), 17–31, Theorem 5, prove the exact deficiency formula for K_{1,m} ∪ K_{1,n}. Setting m=n gives μ_s(2K_{1,n})=1, which is Conjecture [1092].
- Accordingly, **no new mathematical proof is claimed** in this repository entry.

## Lean priority

**🟡 Provisional first equivalent complete Lean formalization.** Targeted public GitHub code searches for `IsSuperEdgeMagicTwoStars`, `conjecture_1091_iff`, `twoStarsEdges` and `two_stars_sem` found no equivalent implementation. Google DeepMind's [StarsSuper.lean](https://github.com/google-deepmind/formal-papers-2023/blob/main/arxiv/2306.15986/Papers/arxiv_2306_15986/StarsSuper.lean) formalizes related super-edge-magic infrastructure and a star-plus-isolated-vertices family, not the two-nontrivial-stars iff classification. This is a provisional priority assessment, not a certification of global absence.

## Formalized scope

The master theorem `R116.conjectures_1091_1092_resolution` proves:

1. For every m,n ≥ 1, K_{1,m} ∪ K_{1,n} is super edge-magic iff (n+1) divides m or (m+1) divides n.
2. For every n ≥ 1, 2K_{1,n} is not super edge-magic, while 2K_{1,n} ∪ K₁ is super edge-magic. By the definition of super edge-magic deficiency, μ_s(2K_{1,n})=1.

The graph and labeling model is defined explicitly in the Init-only Lean project. The formalization contains the necessary and sufficient directions, the equal-star obstruction, the one-isolated-vertex construction, and the bundled master theorem.

## Verification

- Lean 4.36.0; no Mathlib dependency (Init-only).
- The supplied source report states `lake build` passed 12/12 jobs with zero warnings, zero `sorry`, zero `native_decide`, and no custom axioms.
- The supplied axiom report for the master theorem lists only `propext`, `Classical.choice` and `Quot.sound`.
- `verify_sem_two_stars.py` was run during this audit and passed.
- The repository workflow replays `lake build`, the Python verifier and the main theorem axiom audit. It publishes v1.0.0 only after CI succeeds.

## Files

- `source/116_FigueroaCenteno_2002_2006_TwoStars_SuperEdgeMagic.zip` — immutable original submitted bundle.
- `paper/two_stars_super_edge_magic.pdf` and `paper/two_stars_super_edge_magic.tex` — original manuscript, retained verbatim.
- `verify_sem_two_stars.py` — standalone zero-dependency Python verifier.
- `Audit.lean` — collection axiom-audit driver.

**Historical manuscript note:** the original PDF/TeX describes [1091] and [1092] as newly resolved open conjectures. The statements and proofs are preserved unchanged as submitted source, but the novelty claim is superseded by the 2002 and 2005 publications cited above.

## Reproduce locally

Unpack the source ZIP, then run: `cd lean && lake clean && lake build` followed by `lake env lean Audit.lean` and `python3 verify_sem_two_stars.py`.

Original Drive folder: [Round 116 source folder](https://drive.google.com/drive/folders/1bEoMbbZItDqrvpoCmrjAhIB2-icAi9PK). Original Google Docs TeX source: [two_stars_super_edge_magic.tex](https://docs.google.com/document/d/1EP-V8wRtnvcF36FTdrG5KAjQrbdy0_KQVP4f4JhgeGw/edit).
