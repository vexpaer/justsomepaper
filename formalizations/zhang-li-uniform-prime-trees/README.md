# Zhang–Li uniform prime trees — Question 2 (Lean-only)

**Mathematical priority: no. Lean priority: provisional first equivalent formalization (2026-12-06).** This entry is a formalization of previously established mathematics, not a claim to solve a previously open question.

## Prior work

- Jing Zhang and Yuan Li, [Uniform prime labeling trees](https://doi.org/10.61091/cn238-04), Congressus Numerantium 238 (2026), 93–112, Section 4, Question 2.
- Zhang and Li, [Uniformly Prime Graphs: A Comprehensive Study](https://arxiv.org/abs/2612.00979), submitted 1 December 2026, Theorem 8.89 (p. 120): non-uniform-prime one-subdivided stars of orders 48 and 49; Theorem 8.88 gives a related degree obstruction.
- Jyhmin Kuo and Hung-Lin Fu, [On Near Relative Prime Number in a Sequence of Positive Integers](https://doi.org/10.11650/twjm/1500405731), Taiwanese J. Math. 14 (2010), 123–129, pp. 124–125: a 41-term interval starting at 249606071931 with at least two noncoprime neighbors per term, a 115-term interval with at least three, and Theorem 1.2 on eventual two-neighbor obstruction. These arithmetic results already imply the corresponding high-degree graph obstructions. The 41-term witness in this package is an alternative, not a new minimal-order breakthrough.

## Formalization scope

The original ZIP contains eight Lean files (Lean 4.36.0, no Mathlib). The top-level theorem `UniformPrime.zhang_li_question2_affirmative` constructs a 41-vertex tree certificate, proves non-isomorphism to a star, and proves failure of uniform primality. Additional checked statements include the exact one-subdivided-star equivalence, witnesses at 41 and 47, three order-153 examples, a prime-count-conditional powers-of-two family, and its unconditional instance at 768. The exhaustive minimum-order claim and unconditional prime-count condition for all s >= 8 are **not** certified by these Lean statements; no claim of first mathematical proof is made for them. The source report's existence statement has a wording typo; the actual theorem states a nonstar tree that is not uniformly prime.

Targeted literature, public GitHub keyword searches and collection search found no earlier equivalent Lean implementation. Priority is provisional, not a global proof of absence. Source README reports 18/18 build jobs, no sorry/native_decide and standard axiom footprint. Collection CI performs a clean replay and named theorem audit; actual collection status is separate.

```sh
unzip zhang_li_uniform_prime_trees_lean4.zip -d lean
cd lean
lake clean && lake build
lake env lean ../Audit.lean
```

[Original package](https://drive.google.com/drive/folders/1lpHtcerTHaRW11rzUZu3FD5ZLU3AGFph) · [Source manuscript report](https://docs.google.com/document/d/10giHpNmNAgxskRomlazwi3mzjz1BtVgbUOdjrshQnRc/edit). The original manuscript is not republished here as a first-solution paper.
