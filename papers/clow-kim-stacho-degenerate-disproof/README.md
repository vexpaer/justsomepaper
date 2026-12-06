# Clow–Kim–Stacho degenerate induced subgraphs

**Author:** Ximing Wang.

**Vexpaer & many AI**

## Scope and status

Provisional first complete disproof of Conjecture 6 via a universal connected graph family; exact induced d-degenerate order 2d+1. The threshold at 2d+1 is a consequence of prior work.

## Priority and prior work

Original conjecture: [E-JC 33(2), #P2.41](https://doi.org/10.37236/14959), [arXiv:2511.13693v2](https://arxiv.org/abs/2511.13693). Prior review independently checked the construction and strict inequality and found no equivalent proof or formalization. The threshold at 2d+1 follows from the original Theorem 1. Global priority is provisional.

## Lean verification

Gemini reported 12/12 and 0 sorry; universal disproof and direct negation formalized. Minimality witness is formalized, but the full minimality assertion is not established by that witness alone. Independent CI replay and scoped axiom audit passed: [run 47039042317](https://github.com/vexpaer/justsomepaper/actions/runs/47039042317).

[CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/clow-kim-stacho-degenerate-disproof-lean.yml). [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/clow-kim-stacho-degenerate-disproof-v1.0.0) is published; a successful build verifies only the statements actually formalized.

## Artifacts

- [Original source ZIP](original.zip), containing the complete supplied Lean project.
- [Manuscript PDF](paper.pdf) and [TeX source](paper.tex), unmodified from the archived delivery. Scope qualifications above supersede any broader claims in the supplied manuscript.
- [Python reproduction script](verify.py).

To replay the supplied Lean project:

```sh
unzip -q original.zip -d extracted
cd extracted/lean_project
lake build
```

The pinned toolchain is Lean 4.36.0. AI-assisted research, manuscript and formalization; priority claims are not external peer review.
