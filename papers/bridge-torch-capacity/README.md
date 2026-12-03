# Universal Dual Bounds and Exact Closed-Form Formulas for the Capacity-c Bridge and Torch Problem

**Author:** Ximing Wang  
**Date:** November 2026

## Main results

For people with crossing times 1, 2, ..., n and bridge capacity c ≥ 3, the formalization establishes:

1. **Universal dual lower bound.** For every c ≥ 3 and n ≥ 3c − 2:
   T_c(n) ≥ ceil((n² + (c + 9)n − 17c + 18)/(2c)).
2. **Period-2c block reduction.** For every c ≥ 3 and n ≥ 2c + 3:
   T_c(n) ≤ T_c(n − 2c) + 2n + 9 − c.
3. **Exact formulas.** For c in {3, 4, 5, 6, 7, 8}, equality in the lower bound is proved for n ≥ N₀(c), where N₀(3) = 7 and N₀(c) = 5c − 5 for 4 ≤ c ≤ 8.
4. **Recurrences.** In the same capacity range and for n ≥ N₀(c) + 2c:
   T_c(n) = T_c(n − 2c) + 2n + 9 − c.

The capacity-three exact formula and recurrence recover results of Thang Pang Ern and Gerard Sayson (2026); the principal new exact cases are capacities four through eight. The manuscript also discusses the six-segment dual certificate at capacity nine; consult the paper for the precise scope of that discussion.

## Follow-up: capacity nine

[Exact formula for n ≥ 45 with n ≡ 9 (mod 18)](capacity-nine-residue.md), with an explicit 45-person schedule and a matching lower bound. This supplement is a mathematical proof; its new residue argument is not yet formalized in Lean.

## Files

- bridge_torch_capacity.pdf — original 8-page manuscript PDF.
- bridge_torch_capacity.tex — original LaTeX source.
- BridgeTorchCapacity.lean — original Lean 4 formalization.
- source/README.md — README included in the original source archive.
- original/bridge-torch-capacity-lean.zip — byte-for-byte original uploaded ZIP.

## Verification

The Lean CI uses the repository's shared .github/scripts/verify-fc-module.sh script and the pinned Lean 4.33.1 / Mathlib environment from the Formal Conjectures project. It builds the module and audits the named main theorems for unexpected axioms.

The workflow is .github/workflows/bridge-torch-capacity-lean.yml. Its build and axiom-audit artifact is available from the corresponding GitHub Actions run.

## Prior work

- Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6; arXiv:2608.05190.
- Roland Backhouse and Hai Truong, *The Capacity-C Torch Problem* (algorithmic treatment of the general capacity-constrained problem).
- Günter Rote, *Crossing the Bridge at Night* (classical capacity-two problem).

Capacity-two and capacity-three results are credited to the earlier literature. Priority claims for the new higher-capacity theorems remain subject to the scope of the cited literature and subsequent independent verification.
