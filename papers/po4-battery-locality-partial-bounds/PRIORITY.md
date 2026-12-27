# Priority and prior-work audit

**Date:** 2026-12-07  
**Official problem status:** [PO4 remains Open / Proposed](https://openquantumproblems.com/np/PO4).

## Decision

- **Mathematical priority: 🟡 provisional first for restricted classes.** Targeted searches of the PO4 literature, the cited Mathew paper, and public GitHub code found no equivalent proof of the pairwise-anticommuting and intersecting-support O(sqrt(k_B)) upper bounds or the ancilla-free one-site charger ceiling. This is a scoped priority claim, not a claim to have solved PO4.
- **Lean priority: 🟡 provisional first for the supplied auxiliary package.** Public GitHub code searches for PO4BatteryLocality, intersecting_weight_monotone, anticommuting_norm_ceiling, and PO4_Battery_Locality.lean found no equivalent implementation. The claim is restricted to the scalar lemmas and finite K4 support/Pauli-parity certificate in this directory.
- **Repository destination:** papers/po4-battery-locality-partial-bounds/ because the new mathematical results are the priority-bearing contribution. No separate formalizations/ entry is created.

## Prior results credited

1. **Mathew (2026), [arXiv:2609.06104v1](https://arxiv.org/abs/2609.06104v1):** the K_M pairwise-anticommuting star construction gives the sqrt(k_B+1) lower bound. Mathew also already proves the commuting-battery constant-2 bound. Theorem 3's Riesz formula is an alternative derivation; the constant itself is not new.
2. **Nesterov (1998):** the pi/2 PSD quadratic-form inequality is established. The new claim is its application to intersecting battery support hypergraphs.
3. **Füredi–Kahn–Seymour (1993), [Combinatorica 13(2), 167–180](https://doi.org/10.1007/BF01303202):** the weighted fractional-matching polytope theorem for uniform hypergraphs is prior. The manuscript's general rank-at-most-k_B use requires private-vertex padding; that argument is stated explicitly in the corrected manuscript. Füredi (1981) is related background but is not, by itself, the weighted polytope result used.
4. **M. Riesz (1914):** the interpolation formula is classical and is not claimed as new.

## Theorem-by-theorem novelty boundary

| Claim | Priority assessment |
|---|---|
| Pairwise-anticommuting norm ceiling (Theorem 1) | 🟡 Provisional first general ceiling; Mathew's K_M example is the prior lower construction |
| Intersecting-support Nesterov ceiling (Theorem 2) | 🟡 Provisional first application giving matching-order Theta(sqrt(k_B)) bounds on this restricted class |
| Commuting constant 2 (Theorem 3) | ❌ Not first; already in Mathew. Riesz derivation is an alternative proof |
| Block-disjoint-union corollary | 🟡 Provisional first consequence of Theorem 1 and the prior commuting bound |
| FKS-derived general bound (Theorem 4) | 🟡 Provisional first battery-commutator application; the combinatorial input is prior |
| Ancilla-free one-site charger bound (Theorem 5) | 🟡 Provisional first result located in the targeted search |

## Lean scope

The supplied Lean 4.36.0 source has 11 theorem declarations, no sorry, and no custom axioms according to the supplied verification record. Its declarations are scalar integer inequalities and a finite K4 support/Pauli-parity certificate. It does not formalize operator norms, the Nesterov SDP theorem, the Riesz interpolation formula, the FKS matching-polytope theorem, or the bridges to the operator commutator bounds. The Python verifier contains finite/numerical spot checks only.

The unrestricted PO4 exponent for arbitrary non-intersecting, non-block-disjoint support hypergraphs remains open.
