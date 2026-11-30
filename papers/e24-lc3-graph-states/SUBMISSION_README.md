Open Quantum Problem E24: A 158-Qubit Graph State Pair Separating LC₃ from LC₂
Author: Ximing Wang (vexpaer@gmail.com)
Problem: Open Quantum Problem E24 — Smallest graph states separating levels of local equivalence (Status: Open, Horizon: Sharp)
Main Result: $c(3) \le 158$, improving the best previously published upper bound $c(3) \le 5020$ (Claudet & Perdrix, STACS 2025 / arXiv:2409.20183v4, Theorem 5.7; Claudet 2026, arXiv:2603.25219v1) by a factor of $31.77\times$ ($96.85%$ qubit reduction).
Scope
This work addresses the explicit $c(3)$ upper-bound target of Open Quantum Problem E24. Determining the exact value of $c(3)$ (now narrowed to $32 \le c(3) \le 158$) and the asymptotic growth rate of $\log_2 c(r)$ (linear vs. quadratic in $r$) remain open.
Package Contents
* e24_lc3_graph_states_158.pdf / e24_lc3_graph_states_158.tex: Complete English manuscript containing full proofs of Theorem 1 (Leaf-Attachment Standard-Form Theorem), Theorem 2 (Weighted-Multiset Parity Obstruction), Theorem 3 (Explicit 158-Qubit $\mathrm{RM}(2,4)$ Witness & $c(3) \le 158$), Proposition 4.2 (Exact Small-$|Z|$ Barrier: $|Z| \le 11$ impossible, $|Z| = 12$ minimum support $|X| = 343$), and the complete 126-element witness table in Appendix A.
* e24_lean_formalization.tar.gz: Self-contained Lean 4.33.1 + Mathlib formalization (E24GraphStates):
   * E24GraphStates/Basic.lean: Exact Claudet–Perdrix definitions (OddNeighbors, LocalSet, IsMinimalLocalSet, IsTypeX, IsTypeY, IsTypeZ, IsBotFree, InStandardForm, IsIndependentMultiset, commonCount, IsRIncident, rLocalComp).
   * E24GraphStates/StandardForm.lean: Unconditional proof of Theorem 1 (E24GraphStates.leafAugmented_botFree_standardForm).
   * E24GraphStates/ParityObstruction.lean: Unconditional proof of Theorem 2 (E24GraphStates.no_prev_level_localComp_of_odd_toggle).
   * E24GraphStates/Witness158Data.lean: Explicit 126-element (mask, mult) witness and pure-kernel by rfl verification (zero native_decide) of degrees, $Z$-coverage, all 120 pairs, 560 triples, 1820 quadruples, and $134 = 2 \times 67$ ordered toggled edges.
   * E24GraphStates/Witness158.lean: Soundness bridges and end-to-end main theorem (E24GraphStates.witness158_main_theorem).
* e24_lean_build_and_axiom_audit.log: Full Lean 4.33.1 lake build log (1009 jobs, 0 errors, 0 warnings, 0 sorry) and #print axioms audit over all 28 exported theorems (exclusively [propext, Classical.choice, Quot.sound], zero Lean.ofReduceBool).
* verify_e24.py: Independent 6-part Python verification script (6/6 passing, including exhaustive 65,536-state phase-polynomial identity verification mod 16 and exact $\mathbb{F}_2$ small-$|Z|$ barrier check).
* rm24_witness.json: Machine-readable JSON encoding of the 126-element $\mathrm{RM}(2,4)$ witness and all 67 toggled edges.
Formalization Boundary
Every combinatorial, graph-theoretic, minimal-local-set, standard-form, $\bot$-freeness, 3-incidence, odd-toggle, and non-2-local-complementation theorem is proved unconditionally inside Lean 4 (E24GraphStates.witness158_main_theorem). The bridge from these Lean-verified graphical properties to quantum $\mathrm{LC}_3$-equivalence and $\mathrm{LC}_2$-non-equivalence invokes Claudet and Perdrix's Corollary 4.24 and Theorem 4.25 (arXiv:2409.20183v4).