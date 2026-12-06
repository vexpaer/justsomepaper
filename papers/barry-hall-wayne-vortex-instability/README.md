# Barry–Hall–Wayne weighted vortex instability (2012)

**Author:** Ximing Wang.

**Vexpaer & many AI**

## Scope and status

Scoped provisional original weighted trace-bound result; equal-weight sharp trace bound and no-local-maximum consequence have classical precedents. No claim of complete resolution of the original dynamics question.

## Priority and prior work

Original problem [arXiv:1012.1002](https://arxiv.org/abs/1012.1002); weighted extension [arXiv:1508.07520](https://arxiv.org/abs/1508.07520). Classical circle Riesz-energy minimization [DOI](https://doi.org/10.1016/S0021-9045(03)00031-5), [arXiv:0808.1291](https://arxiv.org/abs/0808.1291) yields the equal-weight conclusion. Prior review found no identical explicit weighted trace bound; scoped priority remains provisional.

## Lean verification

Partial: Gemini reported 14/14 and 0 sorry. Abstract algebraic/trace inequalities only; sharp geometric chord-sum bound, actual potential differentiation and dynamical stability bridge remain outside the formalization. [CI replay and scoped axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/47039042334) for the stated algebraic core only.

[CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/barry-hall-wayne-vortex-instability-lean.yml). [Release v0.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/barry-hall-wayne-vortex-instability-v0.1.0) is published; a successful build verifies only the statements actually formalized.

## Artifacts

- [Original source ZIP](original.zip), containing the complete supplied Lean project.
- [Manuscript PDF](paper.pdf) and [TeX source](paper.tex), unmodified from the archived delivery. Scope qualifications above supersede any broader claims in the supplied manuscript.
- [Python reproduction script](verify.py).

To replay the supplied Lean project:

```sh
unzip -q original.zip -d extracted
cd extracted/lean_bhw
lake build
```

The pinned toolchain is Lean 4.36.0. AI-assisted research, manuscript and formalization; priority claims are not external peer review.
