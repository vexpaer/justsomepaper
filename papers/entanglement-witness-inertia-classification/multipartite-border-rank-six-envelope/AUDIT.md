# Internal proof audit — 2027-01-01

- Rechecked the Borel criterion, rank-42 dominance at level six and level-four r25/q8 upper bound in pinned preceding papers.
- Deletion gain uses distinct monomial evaluations and simultaneous nonempty open rank conditions. It is additive to the base Jacobian rank because chosen-vertex columns vanish on the base.
- For v≥9 entropy eliminates high-incidence cases of cardinality 64–70. At v=8 only 64/65 can require two greedy bases. Their pair graph has no bipartite component; at least one triple, so the second augmented rank is nine. The terminal 46/47 rows have level-four rank ≥26.
- Seven-vertex high-incidence cores enumerated via minimum-incidence link, full S6 orbit and stabilizer, downward-closure and sound upper-incidence pruning. Two exact fields validate all 372 size-64 cores; no eligible core at sizes 65–70. Each tested minor is an exact positive certificate. See verification.log and source; no reliance on repeated rank failure.
- Induction covers all d≥7 by entropy deletion into the previous band's final threshold, then increasing s. If t≤s, use the smaller-s bound; otherwise at least s+1 independent simple evaluations. The separate fewer-active-factor induction preserves the restriction under deletion.
- Exact arithmetic verifies entropy cutoffs and finite inequalities using integer powers, plus 6,000 plateau identities. These finite identities are illustrative checks, not substitutes for induction. Attainment uses analytic parameter counts and downward subideals.
- Four-page PDF with visible Ximing Wang / SCUT byline and correct metadata; no TeX warnings. No Lean, human external peer review, full numerical spectrum, APPT–AS, or exact restricted-mode envelope for fewer than d active factors.
