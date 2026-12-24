# E27 — Strict Reduction of the Universal Constant in Nonlocal Stabilizer Rényi Entropy

**Author:** Ximing Wang.

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)  
**Date:** 29 November 2026 (manuscript v2.1)  
**AI-assisted research:** the manuscript, proofs, Lean formalization, and verification script were produced in an AI-assisted research workflow and reviewed before publication.

This package contains a mathematical manuscript, a Lean 4 formalization, a build/axiom-audit log, and a reproducible verification script for an intermediate-target advance on [Open Quantum Problem E27](https://openquantumproblems.com/p/E27) (*Computational-basis optimality of nonlocal stabilizer entropy*).

**This is not a solution of E27.** The full conjecture (Conjecture 1 of Sierant, equivalently \(c_1(\Psi)=0\) for every Schmidt spectrum and bipartition) remains open. As of 29 November 2026 the official catalogue lists E27 as *Improved* with horizon *Sharp*. The result here addresses one of the intermediate goals listed on the official page: strictly reducing the universal constant \(4\) in Sierant's bound \(0\le c_1\le 4\) ([arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106), Theorem 3).

Manuscript title: *Eighth-Root Subadditivity and Strict Reduction of the Universal Constant in Nonlocal Stabilizer Rényi Entropy*.

## Main results

1. **Theorem 1 (eighth-root subadditivity).** For all \(n\ge 1\) and all Hermitian \(A,B\in\mathbb C^{2^n\times 2^n}\),
   \(G(A+B)^{1/8}\le G(A)^{1/8}+G(B)^{1/8}\); consequently \(F_*\) and \(F_{\mathrm{CB}}\) are eighth-root subadditive on Schmidt vectors.
2. **Theorem 2 (flat Schmidt spectra).** For every \(n\ge1\) and every rank \(1\le r\le 2^n\),
   \(F_*(\mathrm{flat}_r)\le \tfrac{65536}{4209}\,F_{\mathrm{CB}}(\mathrm{flat}_r)\), so \(c_1(\mathrm{flat}_r)\le\log_2(65536/4209)\approx 3.960738<4\).
3. **Theorem 3 (universal constant).** For every bipartite pure state on every qubit system and bipartition,
   \(F_*(\mu)\le(16-2^{-48})\,F_{\mathrm{CB}}(\mu)\), so \(c_1(\Psi)\le\log_2(16-2^{-48})<4\).

The improvement in Theorem 3 is \(4-\log_2(16-2^{-48})\approx 3.2\times10^{-16}\). It is numerically tiny but strictly positive and dimension-independent, i.e. \(c_1(\Psi)\le 4-\varepsilon\) with an explicit \(\varepsilon>0\).

Theorems 2 and 3 use three prior results of Sierant (arXiv:2609.13106v2) as inputs: dyadic-staircase optimality (Theorem 1), entrywise monotonicity (Lemma 1), and the shell-channel identity (Prop. 12 / Eqs. (E1)–(E3)). Those inputs are credited to Sierant and are not claimed here.

## Priority and prior work

A first-publication review by ChatGPT ([v2.1 review](https://chatgpt.com/c/6b0ca0ba-b1cc-83e9-aedf-b7d8ab6dc543), 30 November 2026 Asia/Shanghai; earlier reviews of [v1](https://chatgpt.com/c/6b0c2f4c-73dc-83e9-a821-1a8369b40676) and [v2.0](https://chatgpt.com/c/6b0c69cf-d1e8-83ea-9dea-264bb85db0ac)) rated the main result a **Provisional first-publication candidate**. No earlier public strict improvement of Sierant's constant \(4\) was found on the official E27 page, in GitHub issues and pull requests of [jpbruneton/open_quantum_problems](https://github.com/jpbruneton/open_quantum_problems) (issues #33–#39 concern M18, O13, A37, A42, F12, G6 and E29, not E27), or on arXiv. The search was not exhaustive (full historical comments, `docs/reviews`, Zenodo and Formal Conjectures were not fully checked), so the priority remains provisional. This is **not** a confirmed first publication and **not** a solution of E27.

The following are prior work and are credited, not claimed:

- P. Sierant, *Spectral geometry of nonlocal stabilizer entropy*, [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106) — Conjecture 1, dyadic-staircase optimality, rank \(\le 6\), monotonicity, shell-channel identity, and the universal constant \(0\le c_1\le 4\) that this work improves.
- X. Qian and J. Wang, *Nonlocal nonstabilizerness*, Phys. Rev. A **111**, 052443 (2025), [arXiv:2502.06393](https://arxiv.org/abs/2502.06393) — introduces nonlocal nonstabilizerness; two-qubit case.
- G. Torre, F. Franchini, and S. M. Giampaolo, *Non-Local Magic from the Entanglement Spectrum*, [arXiv:2607.07808](https://arxiv.org/abs/2607.07808) (2026) — entanglement-spectrum formulation and origin of the conjecture.
- L.-Y.-N. Liu and J. Cui, [arXiv:2609.01993](https://arxiv.org/abs/2609.01993) (2026) — entropy/anti-flatness bounds and local optimality of the ordered Schmidt reference state.
- F. Franchini and S. M. Giampaolo, *Schmidt-Gauge Non-Local Magic: Representation, Optimality, and Mathematical Properties*, [arXiv:2608.02745](https://arxiv.org/abs/2608.02745) (2026) — optimality when one side is a single qubit.

## Lean verification scope

**Lean status: unconditional formalization of Theorem 1; conditional formalization of Theorems 2–3.** This must not be advertised as "Solved E27", "Full Lean Verification of E27", or a confirmed world first.

- Theorem 1 (`F_CB_eighth_root_subadd`, `G_mat_eighth_root_subadd`, `F_star_eighth_root_subadd`) is proved without any Sierant hypothesis.
- Theorems 2–3 take Sierant's prior results as **explicit hypotheses** (theorem parameters, not Lean axioms), so they are formalized as \(H_1\wedge H_2\wedge H_3\Rightarrow T\):
  - `SierantStaircaseOptimality` — Sierant Theorem 1: \(F_*=F_{\mathrm{CB}}\) on nonnegative dyadic staircases.
  - `SierantMonotonicity` — Sierant Lemma 1: entrywise monotonicity of \(F_*\) on nonnegative spectra.
  - `SierantShellChannelIdentity` — Sierant Prop. 12 / Eqs. (E1)–(E3): three-channel identity for nonnegative shell-constant vectors.
- v2.1 fixes a v2.0 flaw: `SierantShellChannelIdentity` now includes the nonnegativity precondition `(∀ x, 0 ≤ ν x)`. Without it the hypothesis was false (at \(n=3\) with shell masses \(w=(1,1,2,4)\), \(F_{\mathrm{CB}}(\nu_+)=4096\ne1408=F_{\mathrm{CB}}(\nu_-)\)). The review judged the fix correct for that counterexample, but a full line-by-line semantic comparison of the three hypotheses against Sierant's normalizations, shell indexing, and `F_CB_channel_sum` was not completed.
- The submitter's log (`build_and_audit_v2_1.log`, Lean 4.33.1) reports a successful `lake build` of 3089 jobs, zero `sorry` in six modules, and 23 exported theorems depending only on `propext`, `Classical.choice`, and `Quot.sound`. That build was not independently rerun before publication; the repository CI below reruns it. No `sorry`, `admit`, or custom `axiom`/`opaque` was found in the sources.

Main declarations (all audited by CI, 23 in total; see the workflow for the full list):

| Lean name | Scope |
| --- | --- |
| `E27NonlocalMagic.G_mat_eighth_root_subadd` | Theorem 1 on Hermitian matrices — unconditional |
| `E27NonlocalMagic.F_star_eighth_root_subadd` | Theorem 1 for \(F_*\) — unconditional |
| `E27NonlocalMagic.F_CB_eighth_root_subadd` | Theorem 1 for \(F_{\mathrm{CB}}\) — unconditional |
| `E27NonlocalMagic.flat_spectrum_universal_bound` | Theorem 2 — conditional on `SierantStaircaseOptimality`, `SierantMonotonicity` |
| `E27NonlocalMagic.flat_c1_strictly_lt_four` | Theorem 2, logarithmic form — same hypotheses |
| `E27NonlocalMagic.universal_constant_strict_reduction` | Theorem 3 — conditional on all three Sierant hypotheses |
| `E27NonlocalMagic.universal_c1_strictly_lt_four` | Theorem 3, logarithmic form — same hypotheses |
| `E27NonlocalMagic.flat_rational_cert`, `universal_rational_cert` | Exact rational certificates |

## Contents

- `e27_universal_constant_v2_1.pdf` / `.tex` — original manuscript, v2.1 (PDF 386067 bytes).
- `E27NonlocalMagic.lean` and `E27NonlocalMagic/*.lean` — Lean 4 project (`Subadditivity`, `ComputationalBasis`, `ShellChannelBound`, `PauliFunctional`, `FlatSpectrum`, `MainTheorems`).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Lean 4.33.1 / Mathlib configuration. The tarball's `lake-manifest.json` pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; `rev = "0df444a360ea"` was added to `lakefile.toml` at publication so that `lake update` in CI stays on that commit. All other files are byte-identical to the source package.
- `build_and_audit_v2_1.log` — submitter's build, `sorry` check, and `#print axioms` log.
- `verify_e27.py` — independent Python checks (exact integer/rational arithmetic plus floating-point spot checks on small matrices). Rerun at publication: **ALL 7/7 checks passed**, including the v2.1 sign-flip regression test.

Source Drive folder (archived after publication): [E27_Nonlocal_Magic_Constant_v2_1](https://drive.google.com/drive/folders/1Hs1oxxSYD1hVrKjZKf30PM6NvT0ntDBX).

## Reproduction

### Lean 4

```bash
lake update
lake exe cache get
lake build E27NonlocalMagic
```

The GitHub Actions workflow [e27-nonlocal-magic-constant-lean.yml](../../.github/workflows/e27-nonlocal-magic-constant-lean.yml) reruns the build, rejects `sorry` / `admit` / custom axioms in the sources, and audits `#print axioms` for all 23 exported theorems. Allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`.

### Python

```bash
python3 verify_e27.py
```

## Release

- [v2.1.0](https://github.com/vexpaer/justsomepaper/releases/tag/e27-nonlocal-magic-constant-v2.1.0)

## December 24 new one-sided theorem

[Paper](one-sided-schmidt/paper.pdf): CB exactly maximizes order-two stabilizer purity for any Schmidt spectrum and rank, even with arbitrary unitary on one party, provided the other Schmidt basis is a common Clifford image of the computational basis with arbitrary label assignments/phases. The marginal Gowers bound, sorting and equality necessities are proved separately. [Exact verification](one-sided-schmidt/). This theorem is unconditional as mathematics and is not Lean-formalized; the preceding Lean audit and its conditional theorems are unchanged. General E27 is still open.

## December 24: all integer Rényi orders

[Marginal XOR-convolution domination](integer-renyi-one-sided/paper.pdf) extends the exact one-sided optimum to every integer Rényi order m≥2, not just two. New dimension-free convolution inequality; paired-label sorting is prior. All finite exact controls passed independently, with no general two-sided, noninteger or Lean claim. [Reproduction](integer-renyi-one-sided/).
