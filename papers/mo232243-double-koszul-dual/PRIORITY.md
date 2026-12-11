# Priority and prior-work assessment — MO 232243

Assessment date: 2026-12-11.

## Mathematical priority

**Verdict: 🟡 provisional first explicit answer.**

The source question is [MathOverflow 232243](https://mathoverflow.net/questions/232243/associated-graded-of-double-koszul-dual), asked on 2016-02-27. The page was checked on 2026-12-11 and displayed no answer. The question asks precisely whether the filtration induced by the double-Koszul-dual spectral sequence is the filtration by powers of the augmentation ideal.

### Prior work credited

1. D.-M. Lu, J. H. Palmieri, Q.-S. Wu and J. J. Zhang, [*Koszul equivalences in A-infinity algebras*](https://arxiv.org/abs/0710.5492), New York J. Math. 14 (2008), 325–378. Theorem 2.4 establishes the double-Koszul-dual reconstruction \(E(E(A))\simeq A\) under local-finiteness hypotheses. This reconstruction is prior and is not claimed as new here.
2. H. J. Baues, [*The double bar and cobar constructions*](https://numdam.org/item/CM_1981__43_3_331_0/), Compositio Math. 43 (1981), 331–341. This is classical background for iterated bar/cobar constructions.
3. Leonid Positselski, [*Differential graded Koszul duality: An introductory survey*](https://doi.org/10.1112/blms.12797), Bull. London Math. Soc. (2023). General derived Koszul-duality background.

### Searches performed

- Exact title and exact MathOverflow question number.
- “outer cobar filtration”, “double cobar augmentation ideal filtration”, “\(F^pA=\mathfrak m^p\)”, “\(\operatorname{Ext}_E(k,k)\)” with “augmentation ideal”.
- Literature searches covering bar–cobar, double Koszul duality, Adams-connected \(A_\infty\)-algebras, and m-adic filtrations.
- GitHub code searches for the exact title, double-cobar filtration, and Lean/Koszul-dual formalizations; the target repository was also searched for MO 232243 and matching terms.

These searches found the general double-dual reconstruction but no earlier explicit identification of this spectral-sequence filtration with \(\mathfrak m^p\). The manuscript supplies the direct filtered calculation \(K^{s,s}\cong A_+^{\otimes s}\), together with the two inclusions proving \(F^pA=\mathfrak m^p\). The priority claim is provisional because an exhaustive search of all unpublished notes and non-indexed sources is impossible.

## Lean priority

**Verdict: 🟡 provisional first partial formalization.**

No earlier Lean implementation of the MO 232243 filtration identity was found in the repository or targeted GitHub searches. The submitted Init-only Lean archive formalizes the \(H^0\) quotient model and the core filtration-equality theorem. It does not formalize the full graded double-cobar construction, the spectral-sequence pages or strong convergence. A helper theorem for the degree-1-generation corollary is vacuous and is not credited; see [SCOPE_AUDIT.md](SCOPE_AUDIT.md).

The supplied archive README reports a successful Lean 4.36.0 build (12/12 targets, zero occurrences of sorry, zero warnings). This reported build status is recorded separately from the formalization's semantic coverage.
