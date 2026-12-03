# Roberts four-vortex symmetric kite stability (2018)

**Vexpaer & many AI**

## Scope and status

Partial research candidate: six-branch spectral classification and Hopf threshold for symmetric kites with three equal circulations. Nonlinear stability in the C1 spectrally stable region remains open; no complete classification claim.

## Priority and prior work

Original problem [Roberts, arXiv:1709.01242, §5](https://arxiv.org/abs/1709.01242); existence/counting [arXiv:1407.7151](https://arxiv.org/abs/1407.7151), collinear stability [arXiv:1704.08647](https://arxiv.org/abs/1704.08647), and related framework [arXiv:2406.12144](https://arxiv.org/abs/2406.12144). The six-branch classification and Hopf threshold are provisional novelty candidates; full theorem and full Lean priority are not established.

## Lean verification

Partial: Gemini reported 20/20. Lean contains algebraic sign certificates, quadratic forms and conditional spectral criteria; actual Hamiltonian dynamics and nonlinear stability are not formalized end to end. Original manuscript title overstates coverage; the repository scope statement governs.

[CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/roberts-kite-four-vortex-stability-lean.yml). [Release v0.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/roberts-kite-four-vortex-stability-v0.1.0) is published; a successful build verifies only the statements actually formalized.

## Artifacts

- [Original source ZIP](original.zip), containing the complete supplied Lean project.
- [Manuscript PDF](paper.pdf) and [TeX source](paper.tex), unmodified from the archived delivery. Scope qualifications above supersede any broader claims in the supplied manuscript.
- [Python reproduction script](verify.py).

To replay the supplied Lean project:

```sh
unzip -q original.zip -d extracted
cd extracted/lean_kite
lake build
```

The pinned toolchain is Lean 4.36.0. AI-assisted research, manuscript and formalization; priority claims are not external peer review.

[CI replay and scoped axiom audit passed](https://github.com/vexpaer/justsomepaper/actions/runs/47039042345); the stated mathematical and formalization limitations remain.
