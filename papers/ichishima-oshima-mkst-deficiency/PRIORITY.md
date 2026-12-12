# Priority and first-publication audit

**Audit date:** 2026-12-12  
**Mathematics:** 🟡 provisional first public refutation.  
**Lean:** 🟡 provisional first public formalization of the two infinite counterexample families and the mK_{2,2} parity obstruction.

## 1. Mathematical priority

The target is Ichishima–Oshima (2011), On the super edge-magic deficiency and α-valuations of graphs, Conjecture 1:

\[
\mu_s(mK_{s,t})=m(st-s-t)+1,\quad m\geq1,\ s,t\geq2.
\]

The 2011 paper also establishes the exact boundary cases m=1 (Corollary 1.3) and (s,t)=(2,2) (Corollary 3.6). Those results are prior and are not claimed here.

Gallian's 29th-edition Dynamic Survey of Graph Labeling (November 6, 2026, §5.2, p. 182, ref. [1515]) continues to list the Ichishima–Oshima statement as a conjecture. Targeted public-web searches for the exact conjectured expression and the two explicit graph families did not locate an earlier refutation. The 2024 Ichishima–López–Muntaner-Batle–Takahashi article surveys related super edge-magic deficiency results, but its text does not address this mK_{s,t} conjecture.

The two constructions prove:

- 3K_{2,t} ∪ (3t−8)K₁ is super edge-magic for every t ≥ 3, so μ_s(3K_{2,t}) ≤ 3t−8 < 3t−5.
- 2K_{2,2r} ∪ k(r)K₁ is super edge-magic for every r ≥ 2, where k(r)=max(14,8r−3)−4r−4 < 4r−3.

These families disprove the universal conjecture. They do not establish that every triple with m≥2 and max(s,t)≥3 is a counterexample, and they do not determine exact deficiency values for all parameters. The manuscript has been corrected to state only the proved scope.

**Decision:** 🟡 provisional first public refutation. The 2026 survey's open status and the targeted searches support priority, but absence of a prior publication cannot be proved exhaustively.

## 2. Lean priority

The original package contains six Lean modules, 1,023 lines, Lean 4.36.0, and Init only. The submitted report records a successful 14/14-job lake build; the source has no sorry, admit, native_decide, or custom axiom declaration. R118/Main.lean audits six main theorems with #print axioms.

Targeted code searches found:

- google-deepmind/formal-papers: general SimpleGraph edge-magic definitions, deficiency definitions, and a separate even-degree parity obstruction; no mK_{s,t} counterexample family or Ichishima–Oshima conjecture formalization.
- google-deepmind/formal-conjectures: no matches for mK_{s,t}, Ichishima/Oshima, 3K_{2,3}, or super edge magic.
- vexpaer/justsomepaper: related book-graph and two-star formalizations exist, but neither covers this conjecture or these constructions.

The new Lean development uses a self-contained indexed graph model rather than importing the Mathlib SimpleGraph development. It formalizes both infinite counterexample families, the main negation of the conjecture, and the mK_{2,2} lower-bound obstruction. The exact mK_{2,2} value is prior; only its lower-bound obstruction is claimed as newly formalized here.

**Decision:** 🟡 provisional first public Lean formalization of the stated results. The priority claim is limited to these theorems, not to general super edge-magic definitions or deficiency theory.

## 3. Verification scope

- Submitted Lean build report: 14/14 jobs; repository CI is configured to replay the build and the six axiom audits.
- Python: ALL_PASS; family checks cover 3 ≤ t ≤ 100 and 2 ≤ r ≤ 100; parity checks cover 1 ≤ m ≤ 200; finite m=1 exhaustive checks cover only (2,2), (2,3), (2,4), (3,3).
- The paper's former blanket claim that all m≥2, max(s,t)≥3 cases fail has been removed. The former 2≤s,t≤5 finite-check claim has been narrowed to the four cases actually tested.

## 4. Sources

- Ichishima–Oshima (2011), original PDF: https://jims-a.org/index.php/jimsa/article/download/19/pdf_1
- Gallian, Dynamic Survey, 29th edition (2026): https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf
- Ichishima et al. (2024), DOI: https://doi.org/10.20429/tag.2024.110101
- Google DeepMind formal-papers: https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Combinatorics/SimpleGraph/EdgeMagic
- Google DeepMind formal-conjectures: https://github.com/google-deepmind/formal-conjectures
- Related book-graph work: ../figueroa-centeno-book-super-edge-magic/
- Related two-star Lean work: ../../formalizations/two-stars-super-edge-magic/
