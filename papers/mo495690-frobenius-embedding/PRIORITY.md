# Priority assessment — MathOverflow 495690

**Mathematical priority: 🟡 provisional first** for the current edited version of Question 1.

- The [MathOverflow question](https://mathoverflow.net/questions/495690) currently has no answers.
- The comments by Richard Lyons and Derek Holt dated 2025-06-04 give a (7^{1+2}:3) example with a complement of order 6. The question was edited on 2025-06-05 to restrict (C) to the Hall (pi)-subgroup. For (p=3,q=7), the current (C) has order 3, so the old (C_6) example is excluded.
- The new counterexample family applies to (p=3) and every prime (qequiv1pmod3) with ((q-1)_{2'}>3), beginning at (q=19).
- [Left to Solve](https://lefttosolve.com/p/mo-495690) still reports the question open and unformalized. Targeted public searches for the ID, title, construction, and theorem identifiers found no equivalent prior proof.

**Lean priority: 🟡 provisional first for the core automorphism-rigidity obstruction.** No prior Lean statement or public implementation was found. The supplied Lean 4.36.0 source has no sorry/admit or custom axioms, and Gemini reports lake build passed. It formalizes the central algebraic obstruction and concrete (q=19,31) instances. It does not formalize the general lifted-root existence or the final semidirect-product/embedding reduction as standalone theorems.

**Prior background:** Gross, *Some Remarks on Groups Admitting a Fixed-Point-Free Automorphism* (1968), [DOI](https://doi.org/10.4153/CJM-1968-128-5), proves related results for class-2 exponent-(p) groups; it does not give the present exponent-(q^2) order-rigidity theorem.

**Erratum:** corrected the source table's lifts to (787pmod{1369}), (1425pmod{1849}), and (1660pmod{3721}). Question 2 is not addressed.
