# M16 — Isomerization without dissociation (scoped structural Lean formalization)

**Repository classification:** Lean-only formalization  
**Mathematical priority:** ❌ Not first; no new mathematical proof of M16 is claimed  
**Lean priority:** 🟡 Provisional first public Lean formalization of this exact integrated package  
**Official problem:** [Open Quantum Problems M16](https://openquantumproblems.com/p/M16) — remains Sharp · Open  
**CI:** [Passed — Lean build, 28-theorem axiom audit and Python checks](https://github.com/vexpaer/justsomepaper/actions/runs/47596914717) · [workflow](../../.github/workflows/m16-isomerization-structural-lemmas-lean.yml)  
**Release:** [m16-isomerization-structural-lemmas-v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/m16-isomerization-structural-lemmas-v1.0.0)

## Formalized scope

The intake Lean file contains 28 theorem declarations, including:

1. Integer-vector translation invariance; one-coordinate charge-weighted centering and Lagrange pairwise-distance identity; a one-way diameter-to-centered-inertia bound.
2. The cleared dipole interaction numerator W(r; d1, d2) = |r|²(d1·d2) − 3(d1·r)(d2·r): orthonormal-axis trace-zero sum, impossibility of strict positivity along all three axes, antipodal evenness, quadratic scaling, strict head-to-tail attraction, and perpendicular repulsion with nonzero hypotheses.
3. Discrete list-path peak membership and endpoint bounds, plus a conditional confinement implication assuming an escape-energy lower bound.
4. Three finite exact arithmetic certificates, including the HCN charge-weighted center numerator and a five-vertex sample path.

The active Lean source uses Lean 4.36.0 and no external packages. CI audits all 28 theorem declarations and runs the independent Python verifier.

## What this does not prove

- It does not construct the Born-Oppenheimer electronic Hamiltonian or its ground-state energy surface.
- It does not formalize continuous reaction paths in the full nuclear configuration space.
- It does not prove compactness of min-maxing sequences modulo common translations.
- The path theorem assumes the escape-energy lower bound as a hypothesis; it does not establish that bound for molecules.
- InBall is an arbitrary predicate, not a metric ball defined from molecular geometry.
- The one-coordinate Lagrange identity is Lean-formalized; the supplied Python verifier separately checks its 3D integer-vector analogue.
- The official M16 problem therefore remains open. This package is not a full or partial resolution claim.

## Mathematical and Lean priority

**Mathematical priority: not first.** The weighted Lagrange/variance identity and dipole numerator identities are standard algebraic structures. The conditional list-path implication is an immediate consequence of its escape-energy hypothesis. The general compactness conjecture is stated by Anapolitanos and Lewin (2020), who prove rigid-fragment cases, and remains open for general flexible molecules.

**Lean priority: provisional, restricted to this exact integrated package.** Targeted public GitHub searches for M16_Isomerization_MountainPass, dipole_orthogonal_sum_zero, lagrange_com_1d, and sub_dissociation_stays_in_ball found no equivalent public Lean artifact. Physlib contains related quantum/angular-momentum multipole formalization, but not this molecular interaction and discrete-path package. This is a provisional search result, not certification of global priority.

## Scope corrections

See [paper/SCOPE_AUDIT.md](paper/SCOPE_AUDIT.md). The original manuscript and source exports are preserved under paper/. The intake source corrects misleading labels, adds the strict perpendicular-positivity theorem, and audits every theorem. The unsupported concatenation-peak claim is excluded.

## Sources

- [Official M16 statement and progress review](https://openquantumproblems.com/p/M16)
- Anapolitanos & Lewin, [Compactness of molecular reaction paths in quantum mechanics](https://arxiv.org/abs/1809.06110)
- Anapolitanos, Olivieri & Zalczer, [On boundedness of isomerization paths for non- and semirelativistic molecules](https://arxiv.org/abs/2212.11938)
- [Lewin (2004), A mountain pass for reacting molecules](https://doi.org/10.1007/s00023-004-0176-6)
- [Lewin (2006), Solution of a mountain pass problem for the isomerization of a molecule with one free atom](https://doi.org/10.1007/s00023-005-0252-6)
- Related, non-equivalent Lean physics work: [Physlib multipole transition sum rule](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/QuantumMechanics/AngularMomentum/MultipoleSumRule.lean)
- Original Drive source folder (owner access): https://drive.google.com/drive/folders/1Hr_7ekIcTa4bM-HHve-uOknlrHe-TSSI

## Reproducible verification

Run lake build and lake env lean M16_Isomerization_MountainPass.lean from the lean directory. Run python3 verify_M16_isomerization.py from the project root. The workflow performs both checks, rejects sorry / admit / custom axiom declarations, checks the axioms of every theorem, and publishes the versioned release after a successful push to main.
