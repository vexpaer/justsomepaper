# Exponent-dichotomy refutation of the Liu–Low–Yin maximal stabilizer Rényi entropy formula (Open Quantum Problem E28)

**Author:** Ximing Wang.

This directory contains a manuscript that, via a minimax-exponent dichotomy, disproves the Liu–Low–Yin (2025) conjectured formula

$$
\max_\psi M_\alpha(\psi) = L_{n,\alpha} := \frac{1}{1-\alpha}\log\frac{1+(d-1)d^{1-\alpha}}{d}
$$

as a universal statement for every odd number of qubits $n\ge 5$ and every order $\alpha\ge 2$. Official catalogue problem [E28](https://openquantumproblems.com/p/E28) is **not** claimed solved: the exact value of $\max M_\alpha$ for $n\ge 4$, a sharp $n=4$ bound, and the bipartite prime-qudit variant remain open.

The original conjecture appears in Liu, Low, and Yin, “Maximal Magic for Two-qubit States”, *Quantum Sci. Technol.* 11, 015035 (2026), [arXiv:2502.17550](https://arxiv.org/abs/2502.17550), [DOI 10.1088/2058-9565/ae3028](https://doi.org/10.1088/2058-9565/ae3028).

## Main mathematical results

1. **Theorem 2 (minimax-exponent dichotomy).** Let $x^*(n)=\min_\psi\max_{P\ne I}x_P(\psi)$. If no state has a two-valued Pauli spectrum $x_P\in\{0,1/d\}$ for all $P\ne I$, then either $x^*(n)\le 1/d$ and $\max M_\alpha>L_{n,\alpha}$ for every $\alpha>1$, or $x^*(n)>1/d$ and $\max M_\alpha<L_{n,\alpha}$ for all sufficiently large $\alpha$. In either case the equality $\max M_\alpha=L_{n,\alpha}$ cannot hold for all $\alpha\ge 2$.
2. **Corollary (odd $n\ge 5$).** Combined with the odd-$n$ two-valued-spectrum obstruction, the Liu–Low–Yin formula is false for every odd $n\ge 5$. A single such $n$ already refutes the universal conjecture “for all $n\notin\{1,3\}$ and all $\alpha\ge 2$, $\max M_\alpha=L_{n,\alpha}$”.
3. **Theorem 1 (odd-$n$ obstruction).** The arithmetic core used here — that a two-valued Pauli spectrum cannot exist for odd $n\ge 3$, by idempotence of the density matrix and the irrationality of $\sqrt 2$ — is **not new**. It is due to Zhaoting Ye, 2026-11-26: [GitHub](https://github.com/LingyeNBird/multi-qubit-mub-nonexistence) (commit `737cbc5`), [Zenodo 10.5281/zenodo.24566133](https://doi.org/10.5281/zenodo.24566133), recorded on official E28 and in [open_quantum_problems#26](https://github.com/jpbruneton/open_quantum_problems/issues/26). Ye also proved non-existence of Pauli-covariant MUB fiducials for all $n\ge 3$, and settled the two-qubit case for $\alpha\ge 2$, without determining $\max M_\alpha$ for $n\ge 4$. The even-$n\ge 4$ extension of the formula disproof needs a short bridging lemma between two-valued spectra and MUB fiducials, which is not in this manuscript.

A ChatGPT Plus first-publication review (primary account, High model, 2026-12-01, [conversation](https://chatgpt.com/c/6b0dbb91-fce0-83e9-9844-7950529660d8)) judged Theorem 2 and the odd-$n\ge 5$ formula refutation mathematically correct and provisionally first in a public literature and code search, and confirmed that Theorem 1 and its Lean arithmetic core are not first. Official E28 remains open for the exact maximum.

## Lean 4 verification

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/e28-liu-low-yin-sre-disproof-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/e28-liu-low-yin-sre-disproof-lean.yml) · [successful Lean 4.36.0 build and axiom audit](https://github.com/vexpaer/justsomepaper/actions/runs/46652042247).

The CI checks `odd_pauli_mub_obstruction`, `dichotomy_case1_strict_lt`, `dichotomy_case2_strict_gt`, and `liu_low_yin_refutation`; all four compile and depend only on `propext`, `Classical.choice`, and `Quot.sound`. The source contains no `sorry`, `admit`, or custom axioms. The formalization covers the odd-$n$ arithmetic obstruction and an abstract power-sum/minimax dichotomy. The passage from actual quantum Pauli spectra to the abstract hypotheses, including minimax attainment, remains assumed; this is not a formalization of the full E28 quantum argument. The arithmetic obstruction was previously proved by Ye and is not claimed as new Lean priority.

## Files

- `E28_LiuLowYin_Disproof_Manuscript.md` — English manuscript
- `verify_e28_dichotomy.py` — numerical consistency script (original Drive bytes; not a proof of the global extremum)
- `E28Disproof.lean` — Lean 4 formalization of the arithmetic core and abstract dichotomy; compiled and audited by the pinned CI. It does not formalize the quantum Pauli-spectrum bridge or minimax-attainment hypotheses

Proof, manuscript, Lean draft, and script were produced with Gemini. Because of a sandbox outage, `lake build` and the Python script were not run by the authoring session. The Python script was later executed in the ChatGPT review and passed its local checks; that is not a substitute for a kernel-checked Lean build.

Priority for the *formula disproof / dichotomy* is recorded as provisional. This package is not a complete solution of official E28.
