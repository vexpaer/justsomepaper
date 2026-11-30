# Complete Resolution of Conjecture 1 (Problem 5.1) of Li–Li–Luo (arXiv:2610.42006v1)

## Overview
This folder contains the complete mathematical proof, kernel-verified Lean 4 formalization, and independent Python verification for **Conjecture 1 / Problem 5.1** of:
- Shitao Li, Yang Li, and Gaojun Luo, *"Extremal character spectra of finite projective systems"*, [arXiv:2610.42006v1](https://arxiv.org/html/2610.42006v1) (October 30, 2026).

**Main Theorem:** For any field $\mathbb{F}$ and integers $1 \le r \le k \le n$, an $r$-FCS projective $[n, k]$ system over $\mathbb{F}$ exists if and only if
$$n - r + 1 < 2^{k - r + 1}.$$

## Contents
- `Li_Li_Luo_Conjecture1_rFCS_Proof` (Google Doc) & `Li_Li_Luo_Conjecture1_rFCS_Proof.tex`: Synchronized English research manuscript (problem statement, literature & novelty check, proofs of the sharp Boosted Covering Bound and full $r$-FCS characterization, Lean 4 formalization details, computational checks, and AI tool disclosure).
- `RFCSProjectiveSystems.lean`: Self-contained, zero-dependency, zero-`sorry` Lean 4 formalization (2,725 lines).
- `lean-toolchain` & `lakefile.toml`: Lean 4 project configuration (`leanprover/lean4:v4.36.0`, no Mathlib dependency).
- `verify_rfcs_bound.py` & `verification_certificate.txt`: Independent Python 3.11.2 verification script and output certificate.

## Lean 4 Verification Status (Machine-Checked)
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4, zero external dependencies).
- **Build Command:** `lake build`
- **Result:** Succeeded with exit code `0` in `7.1s` (zero errors, zero warnings, zero `sorry`).
- **Axiom Audit (`#print axioms`):** All five main theorems depend strictly on `[propext, Classical.choice, Quot.sound]`:
  1. `RFCS.boosted_covering_bound` — sharp upper bound $N \le (2^d - 1)(a + 2)$ for $(d, a)$-boosted subspace coverings.
  2. `RFCS.boosted_covering_sharp` — exact sharpness of $(2^d - 1)(a + 2)$ for all $d, a \in \mathbb{Z}_{\ge 0}$.
  3. `RFCS.rfcs_necessity` — necessity direction of Conjecture 1 / Problem 5.1.
  4. `RFCS.rfcs_sufficiency` — sufficiency direction over arbitrary fields $\mathbb{F}$.
  5. `RFCS.conjecture1_full_characterization` — full biconditional.

## Reproducing Locally
1. **Lean 4:** Place `RFCSProjectiveSystems.lean`, `lakefile.toml`, and `lean-toolchain` in a directory and run:
   ```bash
   lake build
   ```
2. **Python Verification:** Run:
   ```bash
   python3 verify_rfcs_bound.py
   ```
