# justsomepaper

Research manuscripts and reproducible proof artifacts by Ximing Wang.

Each paper has its own directory, citation metadata, license, verification instructions and release series.

## Papers

| Paper | Scope | Release series | Verification |
| --- | --- | --- | --- |
| [OEIS A326602](papers/oeis-a326602/) | Hanna's square-index parity conjecture and evenness of its generating series | `oeis-a326602-v1.x.x` | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a326602-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a326602-lean.yml) |
| [F19 — Phase-invariant Wigner–Husimi inequality](papers/f19/) | Sharp bound for arbitrary countable phase-invariant single-mode mixtures | `f19-v1.x.x` | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml) | 
| [TxGraffiti Conjecture 1](papers/txgraffiti-conjecture-1/) | Lean formalization of Gupta's graph inequality; no mathematical or formalization priority claimed | `txgraffiti-conjecture-1-v1.x.x` | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-1-lean.yml) |
| [OEIS A375948](papers/oeis-a375948/) | Kurkov's coupled recurrence, general parameter family and algebraic EGFs | `oeis-a375948-v1.x.x` | [![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/oeis-a375948-lean.yml) |

| [OEIS A369425](papers/oeis-a369425/) | Kurkov's convolution identity and general threshold theorem | `oeis-a369425-v1.x.x` | Supplied build report; independent replay pending |

## Ongoing research

- [F19 general pure-state research and historical snapshots](research/f19/): unfinished, excluded from the paper-specific archive.

## Organization

```
papers/
  <paper-id>/
    README.md
    CITATION.cff
    .zenodo.json
    LICENSE
    paper/
    proof or FormalConjectures/
    scripts/
    RELEASE_NOTES.md
research/
  <paper-id>/
.github/workflows/
  <paper-id>-lean.yml
```

Use descriptive paper IDs and paper-specific tags such as `oeis-a326602-v1.0.0`. Each GitHub release should include a ZIP containing only the corresponding paper directory and its PDF. The GitHub-generated source archives still contain the entire tagged repository.

## Publication

See [PUBLICATION.md](PUBLICATION.md) for the separate DOI workflow. Paper-specific metadata belongs inside each paper directory, rather than a single root `.zenodo.json`. Existing published DOI records should be updated through their own Zenodo version history, not replaced by a repository-wide record.

Licenses are specified per paper and per artifact. AI-assisted contributions, verification scope and review status are recorded in each paper's README.
