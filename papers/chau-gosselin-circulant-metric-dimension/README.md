# Exact metric dimension of circulant graphs: Chau–Gosselin Conjecture 4.1.3

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

This package contains a proof of the open even-parameter case of Chau–Gosselin's metric-dimension conjecture, a pure Lean 4.36.0 formalization, and an independent Python verifier.

## Main theorem

For every even integer $t\geq2$ and integer $k\geq1$, put $n=2tk+t+3$. Then

\[
\dim C_n(1,2,\ldots,t)=t+2.
\]

In particular, this proves Chau–Gosselin (2017), Conjecture 4.1.3, for every even $t\geq4$ and $k\geq2$. The $t=2$ specialization is an established Borchert–Gosselin result and is credited as prior work.

## Proof structure

1. The consecutive vertices $\{0,1,\ldots,t+1\}$ give the upper bound $\dim C_n(1,\ldots,t)\leq t+2$.
2. Assuming a resolving set of size at most $t+1$, an antipodal block and its interior force a tight count of consecutive gaps.
3. The single-cut lemma shows that every resolving-set vertex outside a specified Way-B neighborhood can distinguish at most one gap.
4. The count forces every resolving-set vertex to have exactly one Way-B partner. The symmetric, irreflexive Way-B relation therefore induces a perfect matching on a set of size $t+1$, which is odd because $t$ is even. This contradiction proves the lower bound.

## Source bundle and reproduction

The original source bundle contains the manuscript PDF/TeX, the complete Lean project, and `verify.py`.

- [Lean 4.36.0 source ZIP](CirculantMetricDim_Lean4_v4.36.0.zip)
- [Original manuscript PDF in Drive](https://drive.google.com/file/d/1oQLh6UbuaTM1wikmf3i6xFp1uloKt3eV/view)
- [Original manuscript TeX in Drive](https://drive.google.com/file/d/1DC_aqgspEwfG1YatWdlaYGVeX_XT-7dq/view)
- [English paper Google Doc](https://docs.google.com/document/d/16jNu-iIGlB8iC0ehclT6WuKNPUrtxCEB59MnkUV2bpo/edit)

Reproduce locally:

```bash
unzip CirculantMetricDim_Lean4_v4.36.0.zip
cd CirculantMetricDim_Lean4_v4.36.0
lake build
python3 verify.py
```

The supplied Lean package reports 16/16 Lake jobs, zero warnings, zero `sorry`, and zero custom axioms. The eight audited theorem declarations use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The repository CI independently rebuilds the project, runs the axiom audit, and executes the Python verifier. A GitHub release is published only after those checks pass.

## Priority

- **Mathematical proof:** 🟡 provisional first proof of the open Conjecture 4.1.3 scope ($t\geq4$ even, $k\geq2$). The $t=2$ special case is prior.
- **Lean formalization:** 🟡 provisional first public formalization located. The repository's earlier Vetrík formalization concerns a different lower-bound result.

See [PRIORITY.md](PRIORITY.md) for the literature and code-search record.
