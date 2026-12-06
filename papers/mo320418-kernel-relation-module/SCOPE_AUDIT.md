# Independent scope audit — MO 320418

Audit date: 2026-12-06.

## Sources inspected

- MathOverflow question 320418 and its visible comments.
- Supplied manuscript PDF and TeX source.
- MO320418_Lean_Source.zip, including all Lean files, lakefile.toml, lean-toolchain, and its internal README.
- verify_mo320418.py.

## Mathematical review

The all-groups construction uses the tensor-product free resolution of Q_{k,l}=F(l)^k. For each column subgroup H_j≅Z^k, its induced Koszul resolution is exact in positive degrees because Z[Q_{k,l}] is free over Z[H_j]. Amalgamating the degree-zero terms gives the subcomplex A_•; its homology vanishes in degrees at least two. The Crowell–Lyndon sequence identifies H_1(A_•) with the relation module. The long exact sequence then gives the quotient resolution and rank formula. The basis description gives the stated row/column functoriality.

The class-two coordinate model has one central coordinate for every pair of generators in distinct columns. Projection retains the same-row commutator coordinates, so the kernel is the free abelian group on the off-diagonal row coordinates. The general half-class bound follows from K⊆γ_2(G) and [γ_a(G),γ_b(G)]⊆γ_{a+b}(G).

The original class-four matrix argument used a matrix Lie bracket as though it were already a group commutator. The corrected manuscript now maps generators to I+tA in 1+tM_3(Q[t]/(t^5)), a group of nilpotency class at most four. The first group commutators have leading terms t^2[A,B], and their commutator has leading term t^4[[A_1,B_2],[B_1,A_2]]. The displayed double matrix bracket has nonzero (1,2)-entry -2, yielding a genuine class-four quotient witness.

## Lean coverage findings

| Claim in the original intake README | Actual source coverage | Audit result |
| --- | --- | --- |
| Exact free resolution of the RAAG relation module | Abstract short-exact-complex lemmas, one degree-three Koszul identity, combinatorial ranks | Not end-to-end formalized |
| H_1(A)≅K_{k,l}^{ab} | No concrete Crowell–Lyndon sequence or bridge to the actual group epimorphism | Not formalized |
| Class-two kernel | Coordinate operations, projection, centrality and coordinate kernel description | Partial model; universal-property identifications absent |
| General nilpotence bound | Generic LCSGroup assumptions and a predicate-level SubLCS induction | Conditional abstract lemma; actual kernel hypotheses not instantiated |
| Class-four sharpness | Nonzero matrix Lie-bracket calculation | Not a group-level witness in Lean |
| Python verifier | Finite samples and exact arithmetic | Consistency checks only |

The original bundle is preserved unchanged for provenance. Its internal README overstates the scope; this audit and the revised manuscript supersede those claims. The supplied materials report lake clean && lake build success. This intake did not rerun Lean; repository CI will replay the build.

## Decision

- Mathematics: **🟡 provisional first proof**.
- Lean: **🟡 provisional partial formalization**, not a full formalization of the mathematical result.
- Destination: papers/mo320418-kernel-relation-module/, because the mathematical proof is the priority-bearing contribution.
