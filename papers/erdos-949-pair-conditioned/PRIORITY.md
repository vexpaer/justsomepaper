# Priority and prior work — Erdős Problem 949

**Assessment date:** 2026-12-12.

- Mathematics: provisional original *conditional criterion* (Theorem 1 and its pair-coloring corollary). No earlier equivalent pair-difference criterion was identified in the searched sources. This is a bounded negative finding, subject to independent review and additional literature search.
- Lean: not formalized. No Lean priority claim.
- Original problem: open. This entry makes no claim of an unrestricted ZFC resolution or an independence result.

## Relevant prior work and comparison

1. [Erdős Problem 949](https://www.erdosproblems.com/949) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean). The [collaborative database](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) still records the unrestricted problem as open when queried on 2026-12-12.
2. [Dominik-O22, Erdős 949: regular continuum, and some singular ones](https://github.com/Dominik-O22/erdos949-regular), especially [the singular-case notes](https://github.com/Dominik-O22/erdos949-regular/blob/main/docs/singular.md) and [the written ZFC arguments](https://github.com/Dominik-O22/erdos949-regular/blob/main/docs/zfc.md), Sections 2–7, dated 2 December 2026. Their regular-cardinal result, midpoint defect method, uniform bound, and singular-cardinal criterion are prior and credited in the manuscript. The earlier partition property BP(κ) bounds a cardinal-valued map on subsets of size at most 2^27 and the corollary uses cf(κ)>ω. The present pair criterion instead bounds the defect sizes in finitely many rational multiples of original pair differences, using a single-center averaging operation and a finite dilation obstruction. No strict logical separation of the partition principles is demonstrated.
3. [Erdős Problem a Day, review dated 2 December 2026](https://erdosproblemaday.com/day/949-sum-free-reals-yes-under-ch-lean-proof-checked). The review confirms the prior regular-cardinal Lean result and notes that the unrestricted singular case remains open.
4. [Earlier Formal Conjectures work on the Sidon variant](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean) and [Hindman, Leader and Strauss on pairwise sums](https://arxiv.org/abs/1505.02500) provide background on related partition questions.

## Search scope

On 2026-12-12, checked the collaborative database, the known formalization and singular-case manuscript, the earlier review, and web-indexed results for Erdős 949, sum-free complements, singular continuum, midpoint defects, pair differences, dyadic interpolation and bounded partition criteria, including targeted GitHub and arXiv/Hexagon/aiXiv queries. No matching published complete solution or matching pair criterion was found in the returned results. Search engines may omit recent or unpublished work. The official forum could not be directly retrieved through web search, and MathSciNet/ZbMATH were not searched comprehensively. No worldwide priority guarantee is asserted.

The mathematical proof was checked by the authoring assistant, the PDF compiled successfully, and the 512 finite choices were replayed using exact fractions. There has been no independent expert review or kernel verification of the cardinal-theoretic proof.
