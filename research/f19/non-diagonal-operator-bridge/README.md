# A Sharp Constant-One Advance for Open Quantum Problem F19 on Two Non-Diagonal Infinite Families

This directory archives the v4.1 operator-level local advance (Drive package `F19_OperatorBridge_v4.1_Final_Release_2026-11-29`). It is **not** a solution of general Open Quantum Problem F19, and it does **not** replace the frozen phase-invariant / Fock-diagonal baseline in [`papers/f19`](../../../papers/f19/) or [`vexpaer/f19-wigner-phase-area`](https://github.com/vexpaer/f19-wigner-phase-area).

An independent ChatGPT review (2026-11-30, [chat](https://chatgpt.com/c/6b0c5f93-c6ac-83ea-8cce-8ea9e5c0e69b)) accepted the two operator-layer main theorems and the manuscript-level Proposition 2.1 (Nelson analytic vectors / Stone / evolution uniqueness), and recommended archiving the work here. The same review asked for one remaining reproducibility follow-up: a complete log that also records `lake exe cache get`. The existing `reproducibility/lake_build.log` documents a clean rebuild of all nine local F19 targets (3582 Lake jobs, exit 0). `reproducibility/lake_build_full.log` will be added when that cache-get transcript is supplied. The identification (\psi_{1,r}=S(r)|1\rangle) and the mixed-state corollary remain manuscript-level; they are not Lean-verified.

Layout:

- [`paper/`](paper/): `f19_non_diagonal_sharp_v4.1.pdf` and `.tex`
- [`formalization/`](formalization/): Lean 4 project (toolchain `v4.33.1`)
- [`reproducibility/`](reproducibility/): `lake_build.log`, SHA-256 sums, and the original `f19_advance_lean4_v4.1.tar.gz`

The author README from the Drive package is kept below, with only this collection note added at the top.

---

# Sharp Constant-One Advance for Open Quantum Problem F19 on Two Non-Diagonal Infinite Families (v4.1 — Operator-Level Hilbert-Space Bridge)

This Lean 4 formalization accompanies the paper *A Sharp Constant-One Advance for Open Quantum Problem F19 on Two Non-Diagonal Infinite Families* (`f19_non_diagonal_sharp_v4.1.tex` / `.pdf`). It establishes the sharp constant-1 inequality of C. N. Gagatsos's Open Quantum Problem F19 ([arXiv:2611.30969](https://arxiv.org/abs/2611.30969), Conjecture 1) on two genuinely non-diagonal infinite pure-state families, lifted to an operator-level Hilbert-space bridge on $\mathcal{H} = \ell^2(\mathbb{N}, \mathbb{C})$ for these two stated pure-state families.

> **Honest Scope & Release Lineage:**
> - **General F19 remains open.** This release establishes a sharp constant-1 local advance on two non-diagonal infinite families, **not** a solution to general F19.
> - **Frozen Phase-Invariant Baseline:** The previously verified Fock-diagonal baseline ([`vexpaer/f19-wigner-phase-area`](https://github.com/vexpaer/f19-wigner-phase-area) and [`vexpaer/justsomepaper/papers/f19`](https://github.com/vexpaer/justsomepaper/tree/main/papers/f19)) is untouched and remains separate. This release should be archived at an independent path (e.g., `justsomepaper/research/f19/non-diagonal-operator-bridge/`).
> - **v3.2 → v4 → v4.1 Lineage:** The four planar-integral modules from approved release v3.2 (`SqueezedOnePhoton.lean`, `DiagonalCertificate.lean`, `AngularBounds.lean`, `TwoLevelHighOrder.lean`) are preserved **byte-for-byte unchanged** (see SHA-256 table below). Release v4 added the four Hilbert-space operator-bridge modules (`FockBargmann.lean`, `WeylDisplacement.lean`, `OperatorWigner.lean`, `OperatorTwoLevel.lean`). Release **v4.1** adds the extended-real (`ENNReal`) Wigner $L^1$ norm interface and explicit Wigner integrability theorems for both displaced families, adds the explicit analytic derivation of $S(r)|1\rangle$ under the sign convention $S(r)=\exp(\frac{r}{2}(\hat a^{\dagger 2}-\hat a^2))$ with a clear Lean-vs-manuscript boundary, and archives a true clean-build provenance log (`rm -rf .lake/build && lake build`).

## Main Operator-Level Theorems (Lean 4)

1. **Displaced Squeezed Single-Photon States (`F19.operator_displaced_squeezedOnePhoton_sharp_f19` in `F19/OperatorWigner.lean`)**
   For every $\alpha \in \mathbb{C}$ and $r \in \mathbb{R}$, the Hilbert-space vector $\psi = \hat D(\alpha)\psi_{1,r} \in \ell^2(\mathbb{N}, \mathbb{C})$ satisfies $\|\psi\| = 1$, explicit Wigner integrability `wignerW_displaced_squeezedOnePhoton_integrable`, and
   $$\|W_\psi\|_{L^1(\mathbb{R}^2)} < B(\psi) = \frac{1}{8\pi}\left(\int_{\mathbb{R}^2}\sqrt{Q_\psi(\mathbf{r})}\,\mathrm{d}^2\mathbf{r}\right)^2.$$
   - **Lean 4 vs. Manuscript Boundary:** In Lean 4, $\psi_{1,r} = \texttt{squeezedOnePhoton } r \in \ell^2(\mathbb{N},\mathbb{C})$ is constructed directly from its odd-Fock series $(\cosh r)^{-3/2}\sum_{k=0}^\infty \frac{\sqrt{(2k+1)!}}{2^k k!}(\tanh r)^k |2k+1\rangle$, and Lean 4 proves $\|\psi_{1,r}\|=1$, its Bargmann entire function $F_{1,r}(z)=(\cosh r)^{-3/2}z\exp(\frac{\tanh r}{2}z^2)$, and its exact symplectic Wigner transformation. Identifying $\psi_{1,r}$ with the unbounded-generator unitary evolution $S(r)|1\rangle$ under the sign convention $S(r)=\exp(\frac{r}{2}(\hat a^{\dagger 2}-\hat a^2))$ is a **manuscript-level analytic result** (Proposition 2.1, via Nelson's analytic vector theorem, domain closure, and strong $C^1$ evolution uniqueness) and is **not** formalized in Lean 4.

2. **Displaced High-Order Two-Level Vacuum–Fock Superpositions (`F19.operator_displaced_twoLevel_sharp_f19` in `F19/OperatorTwoLevel.lean`)**
   For every $n \ge 46$, every $c_0, c_n \in \mathbb{C}$ with $c_n \ne 0$ and $|c_0|^2 + |c_n|^2 = 1$, and every $\alpha \in \mathbb{C}$, the Hilbert-space vector $\psi = \hat D(\alpha)(c_0|0\rangle + c_n|n\rangle) \in \ell^2(\mathbb{N}, \mathbb{C})$ satisfies $\|\psi\| = 1$, explicit Wigner integrability `wignerW_displaced_twoLevel_integrable` (proved for all $n \in \mathbb{N}$), and
   $$\|W_\psi\|_{L^1(\mathbb{R}^2)} < B(\psi).$$

3. **Extended-Real (`ENNReal`) Wigner $L^1$ Norm & Integrability Interface (New in v4.1)**
   - `F19.wignerL1NormENNReal` ($\int_{\mathbb{R}^2}^- \|W_\psi(\mathbf{r})\|_e\,\mathrm{d}\mathbf{r} \in [0,\infty]$), with unconditional displacement invariance (`F19.wignerL1NormENNReal_weylDisplacement`) and exact agreement `wignerL1NormENNReal ψ = ENNReal.ofReal (wignerL1Norm ψ)` under `Integrable (wignerW ψ) volume` (`F19.wignerL1NormENNReal_eq_ofReal`), eliminating any Bochner zero-on-nonintegrable convention ambiguity. (For arbitrary $\psi\in\mathcal{H}$ outside these two explicit families, `wignerL1NormENNReal` uses Mathlib's lower Lebesgue integral `lintegral`; general Wigner measurability via Weyl strong continuity is left to future work.)
   - Explicit integrability theorems: `F19.wignerW_weylDisplacement_integrable`, `F19.wignerW_squeezedOnePhoton_integrable`, `F19.wignerW_displaced_squeezedOnePhoton_integrable`, `F19.wignerW_twoLevel_integrable` (all $n\in\mathbb{N}$), and `F19.wignerW_displaced_twoLevel_integrable` (all $n\in\mathbb{N}$).

## Module Structure

| Module | Role | Provenance |
|---|---|---|
| `F19.lean` | Root import file | Updated in v4 (imports all 8 modules) |
| `F19/SqueezedOnePhoton.lean` | Planar-integral sharp F19 for $S(r)\|1\rangle$ ($K(r)\ge 1$, $K(r)>1$ for $r\ne 0$) | **Frozen from v3.2 (byte-for-byte)** |
| `F19/DiagonalCertificate.lean` | Fourth-moment Laguerre bound $A_n^8 \le \pi^4 P(n)/1728$ (ported from diagonal baseline) & $B_n^8 \ge \pi^4(n+\frac{1}{2})^4/16$ | **Frozen from v3.2 (byte-for-byte)** |
| `F19/AngularBounds.lean` | Bessel Husimi lower bound, triangle Wigner upper bound, FTC Gamma tail, 6-term incomplete Gamma, Stirling bounds | **Frozen from v3.2 (byte-for-byte)** |
| `F19/TwoLevelHighOrder.lean` | Planar-integral sharp F19 for $s\|0\rangle + \|n\rangle$ ($n\ge 46$, $s>0$) with concrete Laguerre kernel | **Frozen from v3.2 (byte-for-byte)** |
| `F19/FockBargmann.lean` | $\mathcal{H}=\ell^2(\mathbb{N},\mathbb{C})$, Fock & coherent states, Bargmann transform, $B(\psi)=H(\psi)^2$, unitary parity $\hat\Pi$ | New in v4 |
| `F19/WeylDisplacement.lean` | Bargmann–Fock $L^2$ isometry, coherent-state totality, unitary Weyl displacement $\hat D(\alpha)$, Husimi covariance | New in v4 |
| `F19/OperatorWigner.lean` | Operator Wigner function, `ENNReal` $L^1$ interface, displacement covariance, symplectic Wigner formula, displaced $\psi_{1,r}$ theorem & integrability | New in v4; extended in v4.1 |
| `F19/OperatorTwoLevel.lean` | Operator Fock Laguerre Wigner formula, displaced two-level theorem ($n\ge 46$), explicit two-level Wigner integrability (all $n\in\mathbb{N}$) | New in v4; extended in v4.1 |

## Clean Build Provenance & Reproducibility

- **Host:** `Linux 6.12.105+ x86_64`
- **Lean Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1`
- **Lean Version:** `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- **Mathlib Commit (`lake-manifest.json`):** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Clean Build Command:** `rm -rf .lake/build && lake build`
- **Build Result (archived verbatim in `lake_build.log`):** Exit code `0`, 3,582 jobs, **0 errors**, **0 warnings**, **0 `Try this:` hints**, **0 `sorry` / `admit` / custom `axiom`**, and **100** explicit `#print axioms` declarations all depending strictly on `[propext, Classical.choice, Quot.sound]`.

To reproduce from a fresh checkout:

```bash
tar -xzf f19_advance_lean4_v4.1.tar.gz
cd f19_advance_v4.1
rm -rf .lake/build
lake exe cache get
lake build
grep -rn "sorry\|admit\|^axiom " F19.lean F19/
```

*(Note on `lake_build.log` job numbering: Lake tracks 3,582 total dependency-graph jobs, of which 3,451 are pre-built Mathlib/upstream dependency jobs in `.lake/packages/*/.lake/build` and 9 are the local `F19` targets. Lake prints only executed jobs; after `rm -rf .lake/build`, all 9 local `F19` targets are compiled from scratch (`Built`, 0 `Replayed`).)*

## SHA-256 Checksums & v3.2 Frozen-Module Verification

| File | SHA-256 (v4.1) | Match with v3.2 |
|---|---|---|
| `F19/SqueezedOnePhoton.lean` | `aa5e042a7cdf99fa3d583f32f1e2d8c9f55fa4bc2738973fcf86b9735cebeea8` | **IDENTICAL** |
| `F19/DiagonalCertificate.lean` | `9735607982391ff5271b6cbcf4158bb23aa69ee1739a771a833744cbf92e7655` | **IDENTICAL** |
| `F19/AngularBounds.lean` | `bac36920823b49bec88441624d11aa01df3e4acfedb004eba60d15959cf1ed93` | **IDENTICAL** |
| `F19/TwoLevelHighOrder.lean` | `5d6b9bf4dee2eaad2532dba2f410ade6206ab59f107359d088bdb6fac2dd049b` | **IDENTICAL** |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` | **IDENTICAL** |
| `lakefile.toml` | `24f9030b7a8de8dbd54e3c9370f3e3310f29b6ddbc65e2dd8fc3fc6ad1ddda43` | **IDENTICAL** |
| `lake-manifest.json` | `958b8208ecf666b04e0340cf20cb9bd32d496fd7d0da367efffde2198d2fcf7b` | **IDENTICAL** |
| `F19.lean` | `960c9c3f4997f1aff5aebef0ed4d88455dcad34378ac42172f434159ddc94ada` | Updated in v4 |
| `F19/FockBargmann.lean` | `7d31479179ec37297e58c69f3634a930ff9204db50b7ea6ed1e9767f27902e07` | New in v4 |
| `F19/WeylDisplacement.lean` | `19a46e943c3f97345d2e7998ed17fa6cff0e821a4a606f1e1ff0eed5061590c5` | New in v4 |
| `F19/OperatorWigner.lean` | `935ccdf20dd86b3e07be7d7852d9b7c9b30122d9b3d50538d2f28d7fd0e21137` | Extended in v4.1 |
| `F19/OperatorTwoLevel.lean` | `a9c8c1fd0a718ab4a5dc08026e23228987fd13b41f594fa970e979f9f584c03c` | Extended in v4.1 |

## Manuscript-Level Items & Open Frontier

- **Manuscript-level only:** Rigorous identification $\psi_{1,r} = S(r)|1\rangle$ via analytic vectors, domain closure, and strong $C^1$ evolution uniqueness (Proposition 2.1), convex-mixture extensions with coherent states (Corollary 2.4, including Remark 2.5), and general unbounded-generator squeezing $S(r)$ on arbitrary $\psi \in \ell^2(\mathbb{N},\mathbb{C})$.
- **Open mathematical frontier:** Degree-1 two-level Poisson–Gamma bridge ($n=1$), intermediate two-level window $2 \le n \le 45$, higher squeezed Fock states $S(r)|n\rangle$ ($n \ge 2$), general finite Fock polynomials ($\ge 3$ active levels), general coherent superpositions, and general F19.
