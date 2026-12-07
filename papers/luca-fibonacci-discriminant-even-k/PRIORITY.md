# Priority assessment — even-k Fibonacci pair-product discriminant

**2026-12-07**

- **Mathematical priority:** 🟡 Provisional first general proof of the corrected even-order formula for ν₂(Disc(h_k)), for every even k ≥ 4. This is a partial result on Luca's Conjecture 1.2, not a complete resolution: the odd-order branch is not established here.
- **Lean priority:** ❌ No equivalent formalization of the discriminant theorem is supplied. The Lean package builds but does not encode the polynomial, its pair-product roots, its discriminant, or the valuation theorem.

## Prior art and evidence

1. Florian Luca, *The Fibonacci Quarterly* 59 (2021), no. 4, 298–307, [original PDF](https://www.fq.math.ca/Papers/59-4/luca10142020.pdf), [DOI](https://doi.org/10.1080/00150517.2021.12427503). The paper defines h_k, prints Conjecture 1.2, and gives Table 1 values for k=4,6,8,10. Those table exponents are 2,18,60,140, while the literal even branch gives 4,36,120,280. On p. 303 Luca notes that the disjoint-pair product is a power of 2 and leaves its computation to the reader.
2. Paul Thomas Young, *Integers* 18 (2018), A1, [paper](https://math.colgate.edu/~integers/s1/s1.pdf), [DOI](https://doi.org/10.5281/zenodo.10675486), proves prior 2-adic root clustering for odd-order generalized Fibonacci polynomials. This is relevant background for the omitted odd branch, not a proof of the present even-k discriminant formula.
3. Luca's 2024 follow-up, *The Fibonacci Quarterly* 62 (2024), 193–200, [paper](https://www.fq.math.ca/Papers/62-3/luca02082024.pdf), studies the discriminant of f_k and its membership in the generalized Fibonacci sequence; it does not resolve Disc(h_k).

Targeted literature searches for Disc(h_k), a_h_k, pairwise products of roots, and the exact even formula found no prior general proof beyond Luca's 2021 conjecture and finite table. Targeted GitHub code search for LucaFibDisc found no result, and the current vexpaer/justsomepaper tree had no prior Luca/Fibonacci pair-product entry. This priority assessment is provisional, not a certification of worldwide priority.

## Verification scope

The even-k argument is proved in the manuscript: the intersecting-pair contribution has 2-adic valuation zero, and the disjoint-pair contribution is counted exactly by the involution i ↦ c−i modulo k+1. The Python script checks the finite combinatorial count for even k=4,…,200; it does not replace the proof. The Lean source builds according to Gemini's reported Lean 4.36.0 result, but it formalizes arithmetic identities only. The semantic coverage boundary is recorded in LEAN_SCOPE.md.


## Revision 2026-12-07

Odd branch: 🟡 provisional first proof in revised submission, with valuation precision corrections in [review](revision-v1.1.0/README.md). Lean priority remains ❌ for actual discriminant theorem. Earlier v1.0.0 claim preserved.
