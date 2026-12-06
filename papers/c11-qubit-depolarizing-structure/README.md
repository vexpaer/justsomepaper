# C11 — Qubit depolarizing-channel algebra and repetition-code parity

**Author:** Ximing Wang.

This directory records a **scoped partial result** for [Open Quantum Problems C11](https://openquantumproblems.com/p/C11). It is not a solution of the quantum-capacity problem.

## Mathematical scope

The supplied manuscript records four groups of statements:

1. Pauli-twirl and Pauli-to-depolarizing identities for a custom \(2\times2\) matrix model over a commutative-ring interface, together with trace scaling and composition identities.
2. Integer scalar identities for the Bloch-shrink parameter and candidate partial-transpose eigenvalue expressions.
3. Exact all-\(n\) recurrence identities for the even/odd phase-parity sums of Pauli strings at fixed bit-flip weight.
4. Finite integer certificates checking the ordering of the cited historical and 2026 threshold values.

The most plausible provisional mathematical contribution is item 3. If \(k\geq1\), choose one of the \(k\) bit-flip positions and pair each string with the string obtained by swapping \(X\leftrightarrow Y\) at that position. This preserves its weight and reverses phase parity. For \(k=0\), the even-minus-odd sum is \((p_0-p)^n\). The total weight at bit-flip weight \(k\) is
\[
\binom nk(p_0+p)^{n-k}(2p)^k.
\]
Targeted literature searches did not find this exact all-\(n\) statement; priority is therefore recorded as provisional.

## Formalization scope

Gemini reports a clean Lean 4.36.0 build, 0 sorry, 0 warnings and no custom axioms. The source is a standalone Init-only development. The repository CI independently builds it, audits the named declarations, and runs the Python verifier.

**The scalar scope of Theorem 2 is narrower than the manuscript's prose.** The Lean file defines depolLam, ptSymEig and ptAntiEig as integer expressions and proves their arithmetic sign/inequality relations. It does not define the actual Choi matrix or its partial transpose, nor a cloning channel. Thus the Lean file does not by itself prove that the scalar expressions are the Choi/PT eigenvalues or that the channel is antidegradable. See [SCOPE_REVIEW.md](SCOPE_REVIEW.md).

Likewise, the all-n parity theorems prove identities for the recursively defined repEven/repOdd sums. The Python verifier separately enumerates all \(4^n\) Pauli strings for \(1\leq n\leq6\) as a finite cross-check.

## What remains open

The exact unassisted memoryless quantum capacity \(Q(\mathcal D_q)\) and its positivity threshold
\[
q_* = \sup\{q\in[0,3/4]:Q(\mathcal D_q)>0\}
\]
remain open. This project gives no new positive coherent-information certificate, no improved capacity lower bound, and no exact capacity formula. The official C11 entry remains **Sharp · Improved**.

## Files

- Manuscript.md — supplied manuscript, preserved as received.
- C11_Qubit_Depolarizing_Capacity.lean — supplied Lean source.
- verify_C11_depolarizing.py — supplied independent Python checks.
- Audit.lean — named-theorem axiom audit used by CI.
- SCOPE_REVIEW.md — formalization-scope review.
- PRIORITY.md — separate mathematical and Lean priority assessment.

[Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/c11-qubit-depolarizing-structure-lean.yml) · [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/c11-qubit-depolarizing-structure-v1.0.0)
