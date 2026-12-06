# Priority assessment — Ferrari Lucas discriminator

2026-12-06. Mathematical priority: 🟡 provisional first complete proof of the converse to Ferrari's Lemma 3, including exact level-1 classification and two-level rigidity. Lean priority: 🟡 provisional first end-to-end formalization. No equivalent prior result found in targeted literature and GitHub searches. Prior sufficiency credited to Matteo Ferrari, INTEGERS 21 (2021), A116, Lemma 3; conjecture p. 3 (published December 3, 2021).

- Original: https://math.colgate.edu/~integers/v116/v116.pdf
- Related: https://doi.org/10.1007/s40316-017-0097-7
- Related: https://arxiv.org/abs/2309.12843 (Shallit sequences)
- Related: https://doi.org/10.1007/s12188-025-00293-9
- Code search: https://github.com/search?q=ferrari_conjecture&type=code ; https://github.com/search?q=Lucas+discriminator+Lean&type=code

The manuscript's converse uses prime-index evaluations, sums of the first and second powers over a complete residue system and a second-level surjectivity argument. The supplied source declares the actual universal theorems. Gemini reports clean Lean 4.36.0 build, 10/10 jobs, no Mathlib, zero sorry, core axioms only; accepted as supplied, independent repository CI pending. The residue-pair count in the manuscript is not separately claimed as a checked Lean theorem unless established by CI/source audit. Priority is provisional, not a certification of worldwide priority.
