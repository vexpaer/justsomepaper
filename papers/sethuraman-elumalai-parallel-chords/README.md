# Sethuraman–Elumalai conjecture on cycles with parallel $P_k$-chords

**Author:** Ximing Wang  
**Mathematical priority:** 🟡 provisional first complete proof  
**Lean priority:** 🟡 provisional first public end-to-end formalization  
**O.W.L.:** 🐈 **P** — 60 points (provisional internal assessment)

## Main theorem

For every integer $n \ge 6$ and every even integer $k \ge 4$, the cycle $C_n$ with parallel, pairwise vertex-disjoint $P_k$-chords is graceful.

In the original definition, $\alpha=\lfloor n/2\rfloor-1$ disjoint paths $P_k$ are added between the symmetric vertex pairs specified by Sethuraman and Elumalai. Here $P_k$ has $k$ vertices, so the graph has
\[
N=n+\alpha(k-2),\qquad M=n+\alpha(k-1).
\]
A graceful labeling is an injection from the vertices into $\{0,\ldots,M\}$ whose edge differences are exactly $\{1,\ldots,M\}$.

The Lean development reindexes this graph in Hamiltonian-path coordinates. Its edge list contains the spine path and the remaining cycle-closing edges; this is a coordinate representation of the original cycle-with-parallel-chords graph.

## Proof architecture

The construction has four parity cases in $(n,r)$, where $k=2r$:

1. Odd $n$, even $r$: a universal zigzag prefix and a one-chord terminal gadget.
2. Even $n$, odd $r$: the corresponding parity-matched one-chord gadget.
3. Odd $n$, odd $r$: a second one-chord gadget family.
4. Even $n$, even $r$: a tail-coupled `se_tail` construction, with a universal mod-$6$ arithmetic bijection for even $r\ge16$ and explicit finite witnesses for $r\in\{2,4,6,8,10,12,14\}$.

The principal formal theorem is `ParallelChordsGraceful.sethuraman_elumalai_conjecture`. The predicate `IsGraceful` records vertex-label bounds, injectivity, and realization of every edge difference from $1$ through $M$.

## Verification

- **Lean:** Lean 4.36.0, `Init` only, zero Mathlib dependencies; 9 Lean source files and 3,130 lines.
- **Supplied Lean report:** `lake build` 20/20, 121 theorem/lemma declarations, 0 `sorry`, 0 `native_decide`; the main theorem's reported axiom set is `[propext, Classical.choice, Quot.sound]`.
- **CI:** [Lean build, axiom audit, Python checks, manuscript compilation, and release workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/sethuraman-elumalai-parallel-chords-lean.yml).
- **Python:** the verifier was rerun locally: 1,305/1,305 cases for $6\le n\le50$ and even $4\le k\le60$; 6/6 large-parameter instances; and 243/243 `se_tail` arithmetic bijections for even $16\le r\le500$. These finite checks are supporting checks; the universal theorem is proved by the Lean development.

## First-publication review

The 2005 paper proves the result for $k=3$ and for $k=2r$ with $2\le r\le5$ (that is, $k=4,6,8,10$), and conjectures all even $k$. Gallian's *Dynamic Survey of Graph Labeling*, 29th edition (2026-11-06), §2.2, still records exactly those known cases and lists the all-even-$k$ statement as open. Targeted literature and public GitHub searches through 2026-12-10 found no intervening complete proof or earlier Lean implementation. Both priority claims are therefore marked provisional.

- [Sethuraman & Elumalai (2005), original paper](https://ajc.maths.uq.edu.au/pdf/32/ajc_v32_p205.pdf)
- [Gallian, *A Dynamic Survey of Graph Labeling*, 29th ed. (2026-11-06)](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf)

## Reproduce

The original submitted bundle is preserved as [`source-bundle.zip`](source-bundle.zip). It contains the manuscript, Lean project, Python verifier, and verification certificate.

```sh
unzip source-bundle.zip -d source
cd source/lean_project
lake build
cd ..
python3 verify_parallel_chords_graceful.py
```

The release pipeline normalizes the manuscript author to **Ximing Wang**, recompiles the PDF, and publishes both the PDF and a refreshed source bundle:

- [GitHub release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/sethuraman-elumalai-parallel-chords-v1.0.0)
- [CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/sethuraman-elumalai-parallel-chords-lean.yml)
