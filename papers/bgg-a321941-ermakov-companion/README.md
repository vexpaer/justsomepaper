# Brent–Glasser–Guttmann A321941 — Casoratian companion integrality

**Author:** Ximing Wang.

This project preserves the Lean 4.36.0 formalization and the accompanying mathematical manuscript for OEIS [A321941](https://oeis.org/A321941), arising from Brent, Glasser and Guttmann's 2019 paper, [*A Conjectured Integer Sequence Arising From the Exponential Integral*](https://arxiv.org/abs/1812.00316).

**Filing scope:** a new companion-series theorem with a provisional first-proof claim, together with a provisional first Lean formalization. The original A321941 integrality conjecture itself is not claimed as a first proof.

## Priority and prior work

The manuscript's claims that `r_k = 64^k d_k` is integral for every `k`, and that `r_k` is even for every `k ≥ 1`, were already proved in the public ProveIt report *A321941 — Arithmetic Conjectures*, Part I, Theorem 1.1. That report is dated 2026-10-01 and was placed in [commit 70d252805bebd07d7cdeac1d8c24737d6b077354](https://github.com/VladimirReshetnikov/ProveIt/commit/70d252805bebd07d7cdeac1d8c24737d6b077354) on 2026-10-02. It also proves a mod-32 congruence for `r_k`. The earlier report is unrefereed, but it is a public prior proof and is credited here.

The new mathematical scope is the unique companion formal power series `S(h) = Σ s_k h^k` satisfying the backward-shift discrete Ermakov–Pinney system together with `D(h)`, and the scaled coefficients `q_k = 64^k s_k`:
- `q_k ∈ Z` for all `k ≥ 0`;
- `q_k ∈ 2Z` for all `k ≥ 1`;
- `q_1 - r_1 = 16`;
- `q_k ≡ r_k (mod 32)` for all `k ≥ 2`.

A targeted search of the literature, OEIS, and public GitHub code did not locate an earlier statement or proof of this exact companion-sequence theorem. Its mathematical priority is therefore **provisional**, not globally certified. The earlier ProveIt report develops a quadratic Wronskian invariant and a polynomial deformation, but does not state or prove the `S(h)`/`q_k` coefficient theorem.

Lean priority is also **provisional**. The ProveIt report explicitly says it contains no Lean/Rocq formalization. The earlier [OMA PR #82930](https://github.com/lefttosolve2/open-math-agents/pull/82930) is not a valid prior formalization: its imported statement is only `∀ n, ∃ d, d = 1`, a tautology unrelated to A321941.

See [PRIORITY.md](PRIORITY.md) for the detailed search record and [CORRECTIONS.md](CORRECTIONS.md) for two index-range corrections to the preserved manuscript.

## Formalized theorem coverage

The source package contains the following main declarations:

| Lean declaration | Statement |
| --- | --- |
| `BGG.bgg_conjecture_10` | The original `r_k ∈ Z` conjecture |
| `BGG.bgg_conjecture_10_even` | `r_k ∈ 2Z` for `k ≥ 1` |
| `BGG.bgg_companion_integrality` | `q_k ∈ Z` |
| `BGG.bgg_companion_congruence` | `q_k - r_k ≡ 0 (mod 32)` for `k ≥ 2` |

The companion parity and the base identity `q_1 - r_1 = 16` are also proved in the package. The archive reports 5,049 lines of Lean 4.36.0, 280 theorems/lemmas, zero `sorry`, zero Mathlib dependencies, and only Lean core axioms `[propext, Classical.choice, Quot.sound]`. The supplied README reports a clean 18/18-job build; this repository's CI independently replays the build, audits the main theorem axioms, and runs the Python verifier.

## Reproduction

The complete original Lean project is preserved byte-for-byte in [`lean/source-package.zip`](lean/source-package.zip). To build it:

```bash
unzip lean/source-package.zip
cd brent_glasser_guttmann_a321941
lake clean && lake build
python3 verify.py
```

The [CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/bgg-a321941-lean.yml) extracts the package into a clean runner, performs the build and axiom audit, and runs the independent Python verifier.

## Preserved source artifacts

- [Original manuscript PDF](paper/manuscript.pdf)
- [Original manuscript TeX](paper/manuscript.tex)
- [Original Lean source ZIP](lean/source-package.zip)
- [Independent Python verifier](verify.py)
- [Original Drive folder](https://drive.google.com/drive/folders/1G2LUvD57wo4hgQRc-da3poQO9SaWDZ_E)
- [Original Drive README Doc](https://docs.google.com/document/d/1ww9At9hkkdomlbYdI3OJLGBRFZTM0s6Abe5A-orYNmE/edit)
- [Original BGG 2019 paper](https://cs.uwaterloo.ca/journals/JIS/VOL22/Brent/brent21.pdf), [arXiv:1812.00316](https://arxiv.org/abs/1812.00316), [OEIS A321941](https://oeis.org/A321941)

The original PDF, TeX, and ZIP are preserved unchanged. This README and the priority note supersede the original manuscript's historical claim that the main A321941 conjecture had not yet been proved.

## Independent companion coefficient data audit (December 25, 2026)

[`companion_q_data.txt`](companion_q_data.txt) lists the exact 81 signed integer coefficients `q_0,...,q_80` (offset 0; one index and value per line). [`verify_companion_data.js`](verify_companion_data.js) computes `r_k` directly from the original Brent–Glasser–Guttmann Corollary 15, independently reconstructs `q_k` from each of the two formal Ermakov–Pinney equations, and checks equality, parity and the mod-32 relation at each index. The first ten pairs agree exactly with the preserved manuscript and A321941 data for `r`. Run `node verify_companion_data.js --data` to regenerate the data. The [existing Lean build and audit](https://github.com/vexpaer/justsomepaper/actions/runs/47403755614) previously passed; this numerical replay is not a new Lean proof. This is a candidate sequence associated with the new companion theorem, not a newly assigned OEIS identifier or a claim to the original A321941 conjecture. Prior five exact OEIS prefix/shift/sign/half searches found no match; fresh public web exact phrase searches also found no results, but live OEIS's direct search and history were unavailable during this audit, so final live deduplication and editor approval remain required before any human-led submission.
