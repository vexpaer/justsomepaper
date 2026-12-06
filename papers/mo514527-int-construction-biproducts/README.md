# A no-shift graded-vector-space obstruction to binary products in Int(C)

**2026-12-06: provisional original specific counterexample; not a complete classification or a first proof of general nonpreservation.** The original supplied manuscript and Lean archive are preserved for provenance. This audit supersedes their broader claims.

## Prior work

- [MO 514527](https://mathoverflow.net/questions/514527), Neel Krishnaswami, 2026-08-21, is an open-ended literature question.
- [Houston (2008)](https://arxiv.org/abs/math/0604542): equivalence of finite products, coproducts and biproducts in compact closed categories.
- [Hoshino–Katsumata (2009)](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1676.pdf), §3.2 and Appendix A: semibiproducts, zero-object preservation in the distributive setting and the B(Pfn) counterexample. General nonpreservation is prior; their Lemma 3 also implies the off-diagonal obstruction in the distributive setting.
- [Garner–Schäppi](https://arxiv.org/abs/1505.01669): related biproduct criteria.
- Public literature and GitHub code searches (MO514527, IntNoShiftCat, semibiproduct_not_product, InvertibleDenominatorSystem) found no exact earlier match for the graded counterexample or its matrix model. Priority is provisional, not exhaustive.

## Scoped theorem and proof

Let C be the full subcategory of finitely supported nonnegatively graded finite-dimensional F_2-vector spaces with X=0 or dim X_0>0. It contains zero and the tensor unit and is closed under direct sum and tensor. It inherits the trace from the compact closed category D of finitely supported Z-graded finite-dimensional vector spaces, since C is full and the trace's source and target are objects of C. Thus C is traced distributive with finite biproducts and absorbing zero.

The canonical fully faithful functor Int(C) -> D sends (U,V) to U tensor V*. This follows from the natural compact-closed hom bijection Hom_D(U tensor V*, X tensor Y*) ≅ Hom_D(U tensor Y, X tensor V), with composition corresponding to the inherited trace. The zero object is (0,0).

Take A=(k[0]⊕k[1], k[0]) and B=(k[0], k[0]^2⊕k[1]). For P write p(n)=dim(P^+ tensor (P^-)*)_n. A hypothetical product of A and B gives a hom-set bijection for every probe. The unit probe forces p(0)=3. The probes with dimension polynomials 1+t^n and 1+t^(-n), n≥1, are in Int(C); their hom cardinalities are 2^(p(0)+p(±n)). Hence p(-1)=p(1)=1 and all degrees outside {-1,0,1} vanish. Therefore dim(P^+)dim(P^-)=5. Both factors are positive. A dimension-one factor in C is concentrated at degree zero: if P^+ has dimension one no positive degree is possible, and if P^- has dimension one no negative degree is possible. Both factors must be at least two, contradicting primality of 5. Duality excludes a coproduct of the dual pair. A biproduct would give a product.

This specific counterexample is distinct from the earlier B(Pfn) example. It neither gives an if-and-only-if classification nor establishes necessity of invertible denominators.

## Corrections and verification scope

1. The zero-object descent establishes zero morphisms, not necessarily a zero object in C. Absorbing-zero sufficiency overlaps prior work.
2. FinSet with disjoint union cannot be traced: a map 1+1 -> 0+1 exists, but its putative trace 1 -> 0 does not. Exclude that example from traced-category claims.
3. The original denominator definition and Lean InvertibleDenominatorSystem.cancelRight/cancelLeft quantify over all K, including K=0. In an absorbing-zero category this would identify every object with zero. The claimed nontrivial graded examples do not satisfy this version. A valid sufficient condition restricts cancellation to selected invertible denominators; a separate zero-object hypothesis is needed to infer finite (rather than binary) biproducts. This corrected condition is not formalized in the supplied code.
4. IntCatData assumes associativity as a field; IntNoShiftCat is an explicit degreewise Bool-matrix category without a formal equivalence to Int of the actual graded traced category. The master theorem packages arithmetic and concrete-model statements, not all four abstract claims. No formal instances for the positive examples were found.
5. Gemini reports pure Lean 4.36.0, 16/16 build jobs, 0 sorry. We accept the build report, not the claimed 100% end-to-end scope. The explicit matrix-model proof is provisional first formalization of that model; full categorical Lean verification remains incomplete.

## Reproduction

Unzip source-package.zip and run cd mo514527 && lake build. The Python verifier is supplemental. CI verifies the supplied artifact, not the missing categorical bridges. Original PDF and TeX are retained under original/ and contain the superseded claims.
