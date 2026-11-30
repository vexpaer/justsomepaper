# A41 — Unconditional Quadratic Lower Bound on Permutation-Invariant Qubit Codes

**Author:** Ximing Wang (`vexpaer@gmail.com`)
**Date:** 30 November 2026 (manuscript v1.0)
**AI-assisted research:** the manuscript, proofs, Lean formalization, and verification script were produced in an AI-assisted research workflow and reviewed before publication.

This package contains a mathematical manuscript, a Lean 4 formalization, a build/axiom-audit log, and a reproducible verification script for an official residual sub-goal of [Open Quantum Problem A41](https://openquantumproblems.com/p/A41) (*Minimal length of permutation-invariant qubit codes*).

**This is not a solution of A41.** It is an *Improved* partial advance. The official quadratic growth rate sub-target (sub-goal 2: \(n_{\min}(d)\ge c\cdot d^2\) for an explicit \(c>0\)) is settled. The exact conjectured formula \(n_{\min}(d)=\lceil(3d^2+1)/4\rceil\) and the associated construction family remain open.

Manuscript title: *An Unconditional Quadratic Lower Bound on the Minimal Length of Permutation-Invariant Qubit Codes*.

## Main results

Every permutation-invariant (PI) qubit code (\(K=2\)) of length \(n\) and distance \(d\ge 2\) satisfies:

1. **Global quadratic lower bound.** \(n_{\min}(d)\ge(3/8)d^2\) for every \(d\ge 2\), equivalently \(d\le\sqrt{(8/3)n}\). In particular, every single-logical-qubit PI code satisfies \(d=O(\sqrt{n})\), so no such family can achieve linear distance.
2. **Sharper bound for \(d\ge 5\).** \(n_{\min}(d)\ge\lfloor 1.58(\lfloor(d-1)/2\rfloor+1)^2\rfloor\), which is asymptotically about \(0.395d^2\).

Do not describe this as a “good-qLDPC no-go” in general. The correct statement is the single-logical-qubit bound \(d=O(\sqrt{n})\) above.

## Priority and prior work

A first-publication review by ChatGPT ([review](https://chatgpt.com/c/6b0cd69c-6d74-83ea-813f-0fb9cff71c49), 30 November 2026, Asia/Shanghai) judged the analytic \(\Omega(d^2)\) lower bound a **provisional first-publication candidate** (no earlier such bound was found on the official A41 page, in GitHub issues #33–#39 and 19 closed PRs, `docs/reviews`, Formal Conjectures, or arXiv:2603.10981, 2604.16023, 2610.00561, 2605.15372). The Lean formalization was judged first, but only as a **conditional** formalization. The mathematical review was **Accept with minor corrections**; `verify_a41.py` was reported 6/6. The search was not exhaustive, so priority remains provisional. This is **not** a confirmed first publication and **not** a solution of A41.

The following are prior work and are credited, not claimed:

- L. Bond, J. Minář, M. Ozols, A. Safavi-Naini, and M. Visnevskyi, *Permutation-invariant quantum codes*, [arXiv:2603.10981](https://arxiv.org/abs/2603.10981) (2026) — Conjecture 3.1, the exact-formula target \(n_{\min}(d)=\lceil(3d^2+1)/4\rceil\).
- E. Kubischta and I. Teixeira, *MacWilliams Identities for Intrinsic Quantum Codes*, [arXiv:2604.16023](https://arxiv.org/abs/2604.16023) (2026) — \(\mathrm{SU}(2)\) MacWilliams LP used here (Theorem A1, Corollary A3).
- A. Giannisis Manes, M. Subramanian, and L. Jiang, *Optimal two-mode bosonic loss codes from finite group symmetry*, [arXiv:2610.00561](https://arxiv.org/abs/2610.00561) (2026) — LP formulation and numerical certificates for \(4\le n\le 25\) (Section VIII.1, Lemma 28, Corollary 6).
- I. Teixeira, *Orthogonal Polynomials and the MacWilliams Transform for Permutation-Invariant Qudit Codes*, [arXiv:2605.15372](https://arxiv.org/abs/2605.15372) (2026) — explicit Racah/\({}_4F_3\) form of the intrinsic MacWilliams transform.
- Yuxuan (Vincent) Zhang posted a public research record on 10 November 2026 asserting \(n_{\min}(5)=19\). That record has not, to our knowledge, been externally reviewed and is not accompanied by a Lean formalization; this manuscript does not treat the exact value as settled.

## Lean verification scope

**Lean status: conditional formalization of the main theorems.** This must not be advertised as “A41 solved”, “unconditional Lean verification of A41”, or a confirmed world-first solution.

In `A41PICodes.MainTheorem`, the main theorems are formalized as implications from three explicit hypotheses (theorem parameters, not Lean `axiom`s):

- `SU2MacWilliamsFeasible` — feasibility of the Kubischta–Teixeira / Giannisis Manes–Subramanian–Jiang \(\mathrm{SU}(2)\) MacWilliams linear program.
- the quantum Singleton bound \(2d-1\le n\).
- `CPTwirlingNonneg` — complement nonnegativity of the completely positive \(\mathrm{SU}(2)\)-twirling kernel (proved analytically in the manuscript, Sections 2–3).

The submitter’s log (`a41_lean_build_and_axiom_audit.log`, Lean 4.33.1) reports a successful `lake build` of 1039 jobs, zero `sorry` / `native_decide`, and 25 exported theorems depending only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound` (with `exact4F3Points_valid` and `r3Intervals_valid` depending only on `propext`). That build was not independently rerun before this staging; the repository CI below is meant to rerun it.

Main declarations (all 25 should be audited by CI; see the workflow for the full list):

| Lean name | Scope |
| --- | --- |
| `A41PICodes.a41_quadratic_lower_bound` | \(3d^2\le 8n\) for all \(d\ge 2\) — conditional on the three hypotheses |
| `A41PICodes.a41_sharp_lower_bound_ge5` | sharper bound for \(d\ge 5\) — same hypotheses |
| `A41PICodes.macWilliams_infeasible_of_dual_witness` | dual witness + `CPTwirlingNonneg` implies LP infeasibility |
| `A41PICodes.finite_prefix_certificate` | finite-prefix checker |
| `A41PICodes.exact4F3Points_valid`, `A41PICodes.r3Intervals_valid` | exact \({}_4F_3\) / interval certificates |

## Contents

- `a41_pi_quadratic_lower_bound.pdf` / `.tex` — manuscript v1.0. The staged TeX (and rebuilt PDF, when compilation succeeded) incorporates the minor bibliography and wording corrections listed in the package `CHANGELOG.md`.
- `A41PICodes.lean` and `A41PICodes/*.lean` — Lean 4 project (`Basic`, `WeightsMoments`, `AsymptoticWindow`, `FinitePrefix`, `MainTheorem`).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Lean 4.33.1 / Mathlib `v4.33.1`, with `lake-manifest.json` pinning Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- `a41_lean_build_and_axiom_audit.log` — submitter’s build, token scan, and `#print axioms` log (normalized from the Drive Google Doc export).
- `verify_a41.py` — independent 6-part exact rational Python/SymPy verification script (including checks against `sympy.physics.wigner.wigner_6j`). First-publication review reported 6/6; rerun at staging on 30 November 2026 (Asia/Shanghai): **ALL 6/6 checks passed**.

Source Drive folder (still the working folder; do not archive until the GitHub release exists): [A41 Drive folder](https://drive.google.com/drive/folders/1HwphFXpWfkLLabxKoI7niIkHNW4TzHzA).

## Reproduction

### Lean 4

```bash
lake update
lake exe cache get
lake build A41PICodes
```

The proposed GitHub Actions workflow [a41-pi-quadratic-lower-bound-lean.yml](../../.github/workflows/a41-pi-quadratic-lower-bound-lean.yml) reruns the build, rejects unfinished proofs / custom axioms in the sources (comment-aware, because `A41PICodes/FinitePrefix.lean` mentions `sorry` in a documentation comment), and audits `#print axioms` for all 25 exported theorems. Allowed foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`.

### Python

```bash
python3 verify_a41.py
```

Requires SymPy (including `sympy.physics.wigner`).

## Release

- Proposed tag: [a41-pi-quadratic-lower-bound-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/a41-pi-quadratic-lower-bound-v1.0.0) (to be created by the publishing agent).
