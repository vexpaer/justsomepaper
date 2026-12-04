# Priority review — Chau–Gosselin Conjecture 4.1.3

Review date: 2026-12-04.

## Mathematical proof priority

<badge>🟡 Provisional first proof</badge>

The claimed new scope is the full open range of Chau–Gosselin (2017), Conjecture 4.1.3:
\[
t\geq4\text{ even},\qquad k\geq2,\qquad n=2tk+t+3.
\]
The submitted theorem proves the stronger parameter statement for all even $t\geq2$ and $k\geq1$.

Evidence and attribution:

1. **Original problem:** K. Chau and S. Gosselin, *The metric dimension of circulant graphs and their Cartesian products*, Opuscula Mathematica 37(4) (2017), 509–534, [DOI 10.7494/OpMath.2017.37.4.509](https://doi.org/10.7494/OpMath.2017.37.4.509), Conjecture 4.1.3.
2. **Still stated as open:** T. BC and S. Dueck, *The metric dimension of circulant graphs*, Opuscula Mathematica 45(1) (2025), 39–51, [DOI 10.7494/OpMath.2025.45.1.39](https://doi.org/10.7494/OpMath.2025.45.1.39), Conjecture 1.6(3), p. 43.
3. **Prior upper bound credited:** T. Vetrík, *On the metric dimension of directed and undirected circulant graphs*, Discussiones Mathematicae Graph Theory 40 (2020), 67–76, [DOI 10.7151/dmgt.2110](https://doi.org/10.7151/dmgt.2110). The $p=3$ specialization supplies the $t+2$ upper bound; it does not prove the matching lower bound.
4. **Prior special case credited:** Borchert–Gosselin determined the exact metric dimension of $C_n(1,2)$; the 2017 Chau–Gosselin paper records $\dim C_n(1,2)=4$ for $n\equiv1\pmod4$. This is the $t=2$ specialization.
5. **Related 2026 paper excluded:** Lu–Xiong, [DOI 10.3934/math.20261441](https://doi.org/10.3934/math.20261441), treats $n\equiv0,1\pmod{2t}$, not the target residue $t+3$. The journal page marks the article retracted, so it is not treated as a valid prior proof.

Targeted searches of the cited literature, current public web-indexed papers, and public code repositories did not locate an equivalent proof for the open range $t\geq4$ even, $k\geq2$ as of the review date. The mathematical-priority claim is therefore **provisional**, not a certification of worldwide priority.

## Lean formalization priority

<badge>🟡 Provisional first public formalization</badge>

The supplied Lean 4.36.0 project formalizes the graph distance model, the upper bound, the Way-B single-cut lemma, the perfect-matching parity obstruction, and the exact metric-dimension theorem. The package contains no `sorry`, `admit`, `axiom`, or `native_decide` token in its Lean source files. Its verification module audits the eight principal declarations with `#print axioms`; the reported dependencies are standard Lean axioms only.

Targeted public GitHub searches for the theorem identifiers `exact_metric_dim_even_t_plus_3`, `chau_gosselin_conjecture_4_1_3_proved`, and the distinctive Way-B construction found no equivalent earlier formalization. The repository's existing [Vetrík circulant metric-dimension formalization](../../formalizations/vetrik-circulant-metric-dimension/) proves a different known lower-bound result and is credited as related prior work.

The Lean-priority claim is **provisional** because public code searches cannot rule out unpublished or unindexed work.
