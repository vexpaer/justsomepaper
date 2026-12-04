# MO 495803 — irreducible representation with kernel avoiding a cyclic subgroup

**Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first formalization.**

## Original problem and priority

The original question is [MathOverflow 495803](https://mathoverflow.net/questions/495803/irreducible-representation-with-kernel-avoiding-given-cyclic-subgroup), asked by Geoffrey Janssens on 2025-06-06. It asks for a nonlinear irreducible complex representation whose kernel meets a non-normal cyclic subgroup only in the center.

The mathematical result is prior. Caprace, Janssens and Thilmany, [*Center-preserving irreducible representations of finite groups*](https://arxiv.org/abs/2601.15266) (submitted 2026-01-21), prove in Theorem 1.2 and Corollary 1.3 that if H has a faithful irreducible representation over a cross-characteristic field, then every finite overgroup G has an irreducible representation whose restriction to H is faithful and which is center-preserving on H. A cyclic group has a faithful irreducible representation over every cross-characteristic field (their Theorem 2.1).

For noncentral H, a one-dimensional representation cannot be center-preserving on H, so their result already yields degree at least two and trivial kernel intersection. If H is central and the representation supplied is one-dimensional, it gives a faithful linear character λ on H. Twisting any nonlinear irreducible τ by a suitable power λ^k makes its central character faithful: choose k modulo each prime p dividing |H| to preserve a nontrivial p-component of τ, or supply one where it is trivial, then combine the choices by the Chinese remainder theorem. Hence the stronger all-g theorem formalized below is also implied by prior mathematics.

The MathOverflow page had no posted answers in the 2026-12-05 review snapshot. That status does not change the prior-work result.

## Formalized theorem

For every finite non-abelian group G, every g in G, and every field K whose characteristic does not divide |G|, there exists an irreducible K-representation ρ of dimension at least two such that

\[ \ker(\rho) \cap \langle g \rangle = \{1\}. \]

The formalization also derives the original MathOverflow statement and proves two sharpness examples: the cyclicity restriction cannot be dropped for central C₂ × C₂, and the characteristic restriction fails for a specified example in F₂[D₈].

## Lean priority and verification

- **Lean priority: 🟡 provisional first.** Targeted GitHub code searches for MO495803, center-preserving irreducible representations and faithful irreducible finite-group representations, together with a Mathlib search, found no equivalent Lean artifact on 2026-12-05.
- The original ZIP contains six Lean files, about 3,100 lines and 193 theorem declarations. The source scan found no `sorry`, `admit` or custom `axiom` declarations.
- The supplied verification report states that Lean 4.36.0 `lake clean && lake build` passed (14/14 jobs, zero warnings). This repository adds a fresh CI replay and `#print axioms` audit.
- The original Python verifier was executed during review; all independent checks passed for S₃, D₈, Q₈, A₄, S₄, the Frobenius group of order 21, Q₈ × C₆, S₃ × C₃₀, and both sharpness examples.
- The formalization is self-contained and does not depend on Mathlib; it defines its finite-group, field, group-algebra and Maschke interfaces in Lean 4 core.

## Reproduction

The original Lean source archive is preserved byte-for-byte at `source/MO495803_Lean_Source.zip`.

```bash
mkdir -p /tmp/mo495803
unzip source/MO495803_Lean_Source.zip -d /tmp/mo495803
cd /tmp/mo495803/mo495803
lake clean
lake build
lake env lean MO495803.lean
```

The collection workflow additionally runs `AxiomAudit.lean`, checks for placeholders/custom axioms, and runs the independent Python verifier.

## Preserved original artifacts

- [Original Drive folder](https://drive.google.com/drive/folders/1c6cqnUT-QEbJgRXxkLzHsY_aKBpAeTLp)
- [Original PDF](paper/MO495803_Irrep_Kernel_Avoiding_Cyclic_Subgroup.pdf)
- [Original LaTeX source](paper/MO495803_Irrep_Kernel_Avoiding_Cyclic_Subgroup.tex)
- [Original Lean source ZIP](source/MO495803_Lean_Source.zip)
- [Original Python verifier](source/verify_mo495803.py)
- [Original README Google Doc](https://docs.google.com/document/d/1omJAy3w9931LXP5o18lqC2omx6RV4GXdGBXq_QbZShA/edit)

The manuscript is retained as a historical source artifact. Its first-proof claim is superseded by the priority assessment above.
