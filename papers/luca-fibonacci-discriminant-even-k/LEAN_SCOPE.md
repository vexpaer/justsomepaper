# Lean artifact: exact scope

The supplied Lean 4.36.0 project builds according to Gemini's reported lake build result (10/10 jobs). The source contains no sorry, admit, axiom declaration, or native_decide.

Its theorems prove arithmetic and combinatorial identities, including the even residue-pair count and several algebraic identities for the proposed odd cluster decomposition. The odd-cluster identities are conditional algebra, not proofs that the corresponding cluster valuations hold. The project does not define the polynomial f_k, the pair-product polynomial h_k, polynomial discriminants, or the 2-adic valuation of the actual discriminant. In particular, there is no Lean theorem proving v₂(Disc(h_k)) = k(k−2)(k−3)/4.

The project is retained as partial supporting formal work and is covered by repository CI. No Lean-priority claim is made for Luca's discriminant theorem.


## v1.1.0 revision

The revised package adds `fibPoly`, characteristic-two algebra and further counting identities (Gemini reports 12/12 jobs). It still does not define the actual pair-product polynomial or its discriminant, and the odd total theorem assumes the cluster valuation formulas. No end-to-end Lean claim. See [revision review](revision-v1.1.0/README.md).
