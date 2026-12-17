# TxGraffiti Conjecture 1 — a Lean 4 proof

**Author:** Ximing Wang (`vexpaer@gmail.com`)

A complete, `sorry`-free Lean 4 proof of the statement
[`Arxiv.«2507.17780».tx_graffiti_conjecture_1`](https://github.com/google-deepmind/formal-conjectures/blob/8cabe3a7dd21e0bbe41cf19121fb55b36541e15c/FormalConjectures/Arxiv/2507.17780/1.lean)
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures),
packaged as a reproducible Lake project.

## Theorem

For every nontrivial connected finite simple graph $G$ with maximum degree $\Delta(G) \ge 2$:
$$\alpha(G) \ge \frac{a(G) + R(G)}{\Delta(G)},$$
where $\alpha(G)$ is the independence number, $a(G)$ the annihilation number and
$R(G)$ the Havel–Hakimi residue.

**Credit.** The conjecture is TxGraffiti Conjecture 1 from Davila–Brimkov–Pepper,
[arXiv:2507.17780](https://arxiv.org/abs/2507.17780). It was proved by C. Gupta,
[arXiv:2606.29553](https://arxiv.org/abs/2606.29553), Theorem 3.1; an independent proof
is due to O. Kadrawi and V. E. Levit, [arXiv:2607.01438](https://arxiv.org/abs/2607.01438).
This repository formalizes Gupta's argument; the contribution here is the formalization,
not a new mathematical result.

**Proof outline** (see the docstring of `tx_graffiti_conjecture_1`): it suffices to show
$R \le \alpha$ and $a \le (\Delta - 1)\alpha$.

- $\Delta \ge 3$: Gupta's annihilation-number Caro–Wei bound
  $a \le \frac{\Delta+1}{2}\sum_v \frac{1}{d(v)+1}$ plus the Caro–Wei bound
  $\sum_v \frac{1}{d(v)+1} \le \alpha$.
- $\Delta = 2$: $G$ is a path or a cycle and $a \le \alpha$ directly.
- $R \le \alpha$ (Favaron–Mahéo–Saclé): proved from scratch via Triesch's theorem that the
  residue is monotone under the dominance order on elimination sequences.

## Attribution and verification status

The formalization was developed with substantial generative-AI assistance; see [Palomar provenance](palomar/formalization.yaml). No claim of priority or independent review is made. **Palomar registration:** [`PALOMAR-2026-12-05-000073`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000073) (registered 2026-12-05; snapshot commit `8d76f567867f291afbb3db85f8fecc5cabf675a0`). Verification status: mechanically verified by Palomar (Comparator, Lean kernel and the independent con-ron checker); the automated editorial review recorded outcome `neutral` (no blocking problem). Registration records machine-checked verification, not endorsement or novelty. The original build reports are retained; a new build is separate from migration. The accompanying paper is revised to match this scope.

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml)

The collection CI builds both pinned projects and audits the actual solution declarations. The upstream type check is included in the main project; the Palomar challenge placeholder is not the submitted proof.

## Reproducing the build

| | |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.33.1` (`lean-toolchain`) |
| formal-conjectures | [`8cabe3a7dd21e0bbe41cf19121fb55b36541e15c`](https://github.com/google-deepmind/formal-conjectures/tree/8cabe3a7dd21e0bbe41cf19121fb55b36541e15c) (pinned in `lakefile.toml` and `lake-manifest.json`) |
| Mathlib | `0df444a360…`, as pinned by formal-conjectures at that commit |

With [elan](https://github.com/leanprover/elan) installed:

```bash
git clone https://github.com/vexpaer/justsomepaper
cd justsomepaper/formalizations/txgraffiti-conjecture-1
lake exe cache get   # download prebuilt Mathlib oleans
lake build
```

`lake build` compiles the proof and `TxGraffitiConjecture1/Upstream.lean`, which imports the
**unmodified** upstream problem file and checks

```lean
theorem upstream_tx_graffiti_conjecture_1 :
    type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_1 :=
  @tx_graffiti_conjecture_1
```

so the proved statement is the upstream one by construction. The same file pins the axiom
report with `#guard_msgs`; the build fails if it changes:

```
'TxGraffitiConjecture1.upstream_tx_graffiti_conjecture_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `native_decide` or custom axioms are used.

## Contents

- `TxGraffitiConjecture1/Proof.lean` — the proof (about 3,800 lines): Caro–Wei, Gupta's
  annihilation-number Caro–Wei bound, the connected $\Delta = 2$ case, and $R(G) \le \alpha(G)$
  via Triesch's dominance theorem (the `GoodPlusTwo` invariant). It uses the upstream
  definitions `SimpleGraph.annihilationNumber` and `residue` from formal-conjectures.
- `TxGraffitiConjecture1/Upstream.lean` — statement and axiom check against upstream.
- `TxGraffitiConjecture1.lean` — library root.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — pinned build configuration.
- `palomar/` — the same proof packaged for the [Palomar registry](https://palomar-registry.org/)
  (Lean v4.35.0, Mathlib only, `Challenge.lean` / `Solution.lean` / `comparator.json`); see
  [`palomar/README.md`](palomar/README.md).
- `paper/txgraffiti_conjecture_1_paper.tex`, `paper/txgraffiti_conjecture_1_paper.pdf` — the
  accompanying paper.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). The Lean sources build on
formal-conjectures (Copyright The Formal Conjectures Authors, Apache-2.0).

## References

- R. Davila, B. Brimkov, R. Pepper, *In Reverie Together: Ten Years of Mathematical Discovery with a Machine Collaborator*, [arXiv:2507.17780](https://arxiv.org/abs/2507.17780)
- C. Gupta, *An annihilation-number Caro-Wei bound: a TxGraffiti conjecture and an independence-number bracket*, [arXiv:2606.29553](https://arxiv.org/abs/2606.29553)
- O. Kadrawi, V. E. Levit, *Annihilation, independence, and residue: Sharp matching bounds for the annihilation gap and a TxGraffiti application*, [arXiv:2607.01438](https://arxiv.org/abs/2607.01438)
- O. Favaron, M. Mahéo, J.-F. Saclé, *On the residue of a graph*, J. Graph Theory 15(1) (1991), 39–64, [doi:10.1002/jgt.3190150107](https://doi.org/10.1002/jgt.3190150107)
- E. Triesch, *Degree sequences of graphs and dominance order*, J. Graph Theory 22(1) (1996), 89–93
- M. Hiller, *On the Domination Order among Elimination Sequences*, [arXiv:2206.05820](https://arxiv.org/abs/2206.05820)
