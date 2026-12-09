# Priority review — 2026-12-09

## Mathematical priority: 🟡 provisional first scoped result

The public source is Wai Chee Shiu and Gee-Choon Lau, “Edge k-product cordial labeling of complete bipartite graph K_{2,2n},” *Utilitas Mathematica* 128 (2026), 427–439, DOI [10.61091/um128-20](https://doi.org/10.61091/um128-20). Its Section 5 explicitly proposes Conjecture 5.1 for n ≥ 4. The article's completed existence classifications concern K_{2,4} and K_{2,6}; its general discussion does not prove the v2 families for n ≥ 4.

Targeted public searches for the exact conjecture, “edge k-product cordial” with K_{2,2n}, and the v2 case names found no later public proof of these general families. The original article also records the remaining existence question as a conjecture. Accordingly, the v2 results receive **🟡 provisional first-proof status only for the scoped sufficient families**:
- every prime power k = p^j ≥ 4n+1;
- every k = 2p^j ≥ 4n+1 with p odd prime;
- the stated large-order-unit and coprime CRT composite families;
- 16 explicit composite witnesses.

This is not a proof of all k ≥ 4n+1. For each fixed n, the manuscript leaves a finite exceptional composite set, characterized by the small Carmichael exponent and small prime-power Euler-phi factors.

The previous v1 Drive package already contained the large-order-unit and unitary-factor constructions, partial 2-adic lemmas, and the 16 witnesses. Those earlier components and examples are not claimed as new here. The v2 mathematical increment is the completed general prime-power, twice-odd-prime-power, and composite-factor coverage.

## Lean priority: 🟡 provisional first formalization

The ZIP contains a pure Lean 4.36.0 Init-only project with 12 modules and 9,327 Lean source lines. The supplied report states 24/24 lake build jobs, zero errors/warnings, zero sorry, and zero native_decide; the top-level audit lists the core axioms propext, Classical.choice, and Quot.sound. The Python verifier was run during this review and passed all 1,829 checks.

A global GitHub search for case5_two_odd_prime_pow_cordial returned no results; broader GitHub searches found the separate Shiu–Lau Problem 5.2 project in this repository, not an equivalent Conjecture 5.1 formalization. The Lean first claim is provisional and limited to the theorem family listed above.

## Prior literature

1. W. C. Shiu and G.-C. Lau, *Edge k-product cordial labeling of complete bipartite graph K_{2,2n}*, Utilitas Mathematica 128 (2026), 427–439, [DOI 10.61091/um128-20](https://doi.org/10.61091/um128-20). Conjecture 5.1 appears in Section 5; the article proves the n=2 and n=3 cases but leaves n ≥ 4 as a conjecture.
2. W. C. Shiu and G.-C. Lau, *Invalid proofs in “edge k-product cordial labeling of graphs” and their revision*, Journal of Combinatorial Mathematics and Combinatorial Computing 131 (2026), 237–251, [DOI 10.61091/jcmcc131-12](https://doi.org/10.61091/jcmcc131-12). This corrects related earlier arguments and contains a different Problem 5.2.
3. The existing repository project papers/shiu-lau-problem-5-2 concerns that distinct Problem 5.2. It is related background, not a prior proof of Conjecture 5.1.

## Search record

- Original journal page and full PDF, including Section 5 / Conjecture 5.1.
- Exact web searches for “Shiu-Lau Conjecture 5.1”, “edge k-product cordial” with K_{2,2n}, and the DOI.
- GitHub code search for case5_two_odd_prime_pow_cordial and broader Shiu–Lau / edge k-product cordial terms.
- The previously reviewed v1 Drive package, compared against the v2 module inventory.

Priority is provisional rather than a guarantee of exhaustive worldwide priority.
