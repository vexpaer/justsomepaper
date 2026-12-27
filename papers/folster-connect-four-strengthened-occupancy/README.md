# Folster (2026): strengthened column-occupancy conjecture

**Provisional first proof and Lean formalization of the strengthened conjecture (all fixed m), not of Conjecture 4.6 itself.**

Source: A. H. Folster, [Counting reachable positions in a simplified model of connect four](https://doi.org/10.61091/jcmcc131-04), pp. 63–64, [arXiv:2609.33068](https://arxiv.org/abs/2609.33068).

## Priority and scope

Luke Michael Ayre / LuminaBench [published a proof and Lean formalization on 2026-12-02](https://github.com/LuminaBench/solved-conjectures/tree/aef8a4a7fbb399358cd3453c510f00357a8c17c7/solves/column-splitting) of Conjecture 4.6, including the stronger bound k F(n-1,k) ≤ (n-1) F(n,k). No priority is claimed here for that conjecture or its quantitative bound. Its splitting argument also extends immediately to arbitrary schedules. The independent contribution claimed provisionally is the recurrence for fixed positive column height b, M |E_b| ≤ (n-1)^2 F + M^2 |E_(b-1)|, the resulting all-fixed-m occupancy limit, and its explicit O(k^(-1/2^(m-1))) rate for arbitrary color schedules. The earlier paper and Lean source were examined; neither states or proves this strengthened result. A literature and GitHub search on 2026-12-08 found no earlier explicit proof of the strengthened conjecture.

## Lean scope

Gemini reports Lean 4.36.0, 12/12 jobs, 72 theorems, zero sorry/admit/custom axioms and standard foundational axioms only. The actual source contains ConnectFour.inductive_E_recurrence, ConnectFour.strengthened_conjecture and ConnectFour.folster_strengthened_conjecture; the all-fixed-m limit is stated in integer-multiplier form for arbitrary color schedules with decidable equality. The explicit real-valued big-O exponent is not separately formalized. CI replays the original ZIP and audits the main statements; release is gated on CI. 

The original TeX is retained for provenance. The original PDF remains in [the source archive](https://drive.google.com/drive/folders/1cfUB_Fe1afn4jAwOUBeGH2l5iXvRirwn); the corrected TeX credits earlier work and clarifies Lean coverage. CI builds the corrected PDF.

Reproduce: unzip connect_four_lean.zip; cd lean_project; lake build; cd ..; python3 verify_connect_four.py.
