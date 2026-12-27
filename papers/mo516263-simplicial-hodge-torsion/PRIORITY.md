# Priority review — MathOverflow 516263

## Verdict

- **Mathematical proof:** 🟡 provisional first affirmative construction.
- **Lean:** 🟡 provisional first partial formalization; not an end-to-end formalization of the main theorem.
- **Repository destination:** papers/mo516263-simplicial-hodge-torsion/ because the mathematical manuscript supplies the affirmative result. No separate formalizations/ entry is created.
- **Assessment date:** 2026-12-07.

## Mathematical priority evidence

1. [MathOverflow 516263](https://mathoverflow.net/questions/516263/can-two-simplicial-complexes-have-identical-hodge-spectra-but-different-integral) asks whether finite abstract simplicial complexes can have identical combinatorial Hodge spectra in all degrees but non-isomorphic integral homology torsion. The public page displayed no posted answers at the 2026-12-07 check.
2. The manuscript supplies a general construction from Gassmann triples with non-isomorphic abelianizations, using Sd(G*G*G)/H, plus explicit order-16 and odd-prime families.
3. Targeted searches for the exact title, Gassmann simplicial quotients, and Hodge-isospectral torsion complexes did not identify an earlier matching construction. Searches of vexpaer/justsomepaper for MO516263, Hodge torsion, and Gassmann found no existing entry.

This is a provisional priority assessment, not a claim of certified worldwide first publication.

## Prior work and attribution

- Bartel–Page (2016), [Torsion homology and regulators of isospectral manifolds](https://academic.oup.com/jtopol/article-abstract/9/4/1237/2498801), gives a smooth-manifold analogue using Sunada-type ideas and regulator compensation. It does not provide the finite abstract simplicial-complex construction with unweighted combinatorial Hodge Laplacians.
- Duval–Klivans–Martin (2009), [Simplicial matrix-tree theorems](https://arxiv.org/abs/0802.2576), develops the torsion-weighted simplicial matrix-tree theory. The Q-acyclic rigidity identity in this manuscript is related to that framework and is not treated as the principal novelty.
- Parzanchevski–Rosenthal (2012), [Simplicial complexes: spectrum, homology and random walks](https://arxiv.org/abs/1211.6775), studies related spectral and homological properties but does not give the same Gassmann quotient construction.

## Lean priority and coverage

The submitted archive contains 1,358 lines and 58 declarations in its README snapshot, and reports lake build 14/14 passing. No earlier matching Lean formalization was found in the targeted repository search. However, source inspection shows the formalization is partial: it proves selected finite-group calculations, the join separation lemma, abstract regular-covering pullback identities, one concrete AGL Gassmann triple, cocycle calculations and finite arithmetic identities. It does not formalize the main Gassmann module isomorphism, the concrete quotient covering, H_1(K_H;Z) ≅ H^ab, or the final application to the quotient Hodge Laplacians. See FORMALIZATION_SCOPE.md.

The Lean result is therefore recorded as a partial first formalization, not as a formal proof of the paper's theorem.

## Verification record

- Python verifier executed in this audit: **5/5 suites passed**.
- Lean: submitted report says **14/14 build jobs passed**; no local rebuild was performed. Repository CI is configured to replay lake build.
- The CI result and the mathematical-priority assessment are separate from the semantic coverage assessment.
