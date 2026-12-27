# A Sharp Wigner–Husimi Inequality for Phase-Invariant Bosonic States

**Author:** Ximing Wang · Open Quantum Problem F19

[![Lean verification](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/f19-lean.yml)

[Manuscript source](paper/manuscript.tex) · [Manuscript PDF](paper/manuscript.pdf) · [Paper releases](https://github.com/vexpaer/justsomepaper/releases) · [Citation metadata](CITATION.cff)

Research candidate for the phase-invariant sector of C. N. Gagatsos, *Wigner negativity costs phase-space area: A conjectured refinement of the Lieb–Solovej inequality at Rényi order one half*, [arXiv:2611.30969](https://arxiv.org/abs/2611.30969), Conjecture 1.

**Status:** sharp inequality for all phase-invariant single-mode states, including arbitrary countable Fock mixtures, proved in the manuscript; the explicit planar series inequality is verified in Lean. The current manuscript also proves the strict inequality for all squeezings of one-, two-, and three-photon states, and for all photon numbers at sufficiently strong squeezing. The squeezing result is not Lean-formalized. The general F19 conjecture remains open.

## Verified release baseline

- [Tagged manuscript (LaTeX)](https://github.com/vexpaer/justsomepaper/blob/f19-v1.0.0/papers/f19/paper/manuscript.tex) and [tagged PDF](https://github.com/vexpaer/justsomepaper/blob/f19-v1.0.0/papers/f19/paper/manuscript.pdf), Ximing Wang. The original v0.1.0 release is superseded for this collection by the paper-specific tag `f19-v1.0.0`.
- Original CI run 82 (`45998583445`), verified commit `ddeab5edf826752e1588932ac238f204d472ae57`, Lean 4.19.0 / Mathlib v4.19.0. The original stable CI passed again at `f125496e5c3a01b48881e0a8270b0e8009a55295`; the migrated source has identical mathematical file hashes. See [migration provenance](MIGRATION.md) and the new CI.
- Main theorems: `F19.planar_diagonal_inequality`, `F19.planar_diagonal_strict`, `F19.diagonal_series_abs_summable_ae`, and `F19.planarDiagonalHusimiRoot_sq`.
- The audited theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The quantum operator identification and displacement covariance are mathematical arguments in the paper, not formalized here.
- This is a restricted-sector result, not a claim of a solution to all of F19. Independent mathematical and novelty review remains appropriate.

## Squeezed number states (main only)

Squeezing preserves the Wigner L¹ norm but alters the Husimi integral. The highest angular Fourier mode of the squeezed Bargmann polynomial gives a lower bound; an exact cubic Laguerre certificate closes the three-photon case uniformly in the squeeze. Run `python verify_squeezed_n3.py` for the rational check. The new all-squeezings cases are two and three photons; the separate [v4.1 operator-bridge manuscript](../../research/f19/non-diagonal-operator-bridge/) already covered one photon. The new cases are not part of the tagged release or its Lean verification.

## Reproduce
From this paper directory, run `lake update`, `lake exe cache get`, `lake build`, and `lake env lean F19/Algebra.lean`. Run `python -m pip install -r requirements.txt && python verify.py` for independent symbolic/numerical diagnostics.

## Mathematical route
With the phase-space conventions of the cited preprint, let t=x²+p², f_n(t)=exp(-t)L_n(2t), A_n=∫₀∞|f_n|, B_n=2^n Γ(n/2+1)^2/n!. Let P(n)=70n⁴+140n³+170n²+100n+24.

The Fock-state inequality reduces to A_n≤B_n. Laguerre orthogonality gives ∫f_n²=1/2 and the fourth moment ∫t⁴f_n²=P(n)/32. With the weight 1+(t/a)^4 and a⁴=6P(n)/32, Cauchy–Schwarz and the reciprocal quartic integral yield A_n⁸≤π⁴P(n)/1728.

Write R(n)=Γ((n+2)/2)/Γ((n+1)/2). Gamma log-convexity and recurrence give R(n)²≥(n+1)²/[2(n+2)] and R(n+2)=(n+2)R(n)/(n+1). Applying the lower bound at n+6 and substituting the recurrence gives 2R(n)²≥U(n)/V(n), where U=((n+1)(n+3)(n+5)(n+7))² and V=(n+8)((n+2)(n+4)(n+6))². For n≥1 the polynomial 108U⁴-PV⁴ has strictly positive coefficients when expanded in n-1. Thus P(n)<1728R(n)⁸. Gamma duplication gives B_n=√π R(n). The vacuum is the equality case.

For the physical extension to number-diagonal mixtures, Proposition 1 of Gagatsos establishes convexity/concavity reduction from componentwise pure-state inequalities. The countable mixture extension, including the planar integral and finite-RHS convergence, is now formalized in Lean; the identification of the radial formulas with quantum operators is supplied separately in the manuscript.

The manuscript is a preprint draft; no journal acceptance or independent verification is claimed. The work was developed with AI assistance. The general F19 conjecture, including general coherent superpositions, remains open in this project.


## Citation and archival releases

For attribution, see [CITATION.cff](CITATION.cff). The Zenodo metadata in [.zenodo.json](.zenodo.json) describes a preprint and its accompanying formal proof artifacts. Once a DOI is assigned, cite the DOI for the precise release used. Deposit the paper-only ZIP and PDF as a separate Zenodo record; automatic repository-wide archiving is not used. The paper-specific release tag supplies the version; update metadata and the manuscript when the scope changes. See [RELEASING.md](RELEASING.md) for the release checklist.

## License

Original repository materials are available under [CC BY 4.0](LICENSE). Original software source files are also available under the [MIT License](LICENSE-MIT). Third-party dependencies retain their respective licenses.

## Ongoing research

[General pure-state research snapshot](../../research/f19/README.md) is separate from this paper and is excluded from its release bundle. Its prior CI failed; it does not establish the general conjecture.

## December 24 all-mode extension

[Complete supplement](all-mode-squeezing/paper.pdf): for arbitrary displacement and squeezing of all number states n=0–40 and countable mixtures, the sharp F19 bound holds, with equality exactly at coherent projectors. n=0–7 is the earlier accepted PC-90038 result; new n=8–40 are established by exact all-angular-mode Fourier/Laguerre bounds with 33 interval comparisons and five alternate grid checks. n=40: 5.840 < 6.622. No general F19/Lean claim or new release. [Proof and scripts](all-mode-squeezing/).


## December 24 quantitative mixing

[Sharp mixture remainder](quantitative-mixing/paper.pdf): explicit pairwise squared L1 stability of the normalized Husimi square-root density, sharp abstract coefficient 1/2. Incoherent coherent-projector mixtures have gap ≥2 E erf(|u−v|/4)^2≥(1−Trρ²)/π. For general ensembles, transfers component deficits plus this nonnegative mixing remainder, without proving F19 for arbitrary pure components. Prior qualitative concavity/Wigner-positive bound credited. 2,000 exact discrete checks, 101 equality checks, 28 separate numerical sanity cases; not new Lean or an unrestricted F19 proof.
