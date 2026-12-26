# Direct linear obstruction family (R402, corrected theorem scope)

Ximing Wang, South China University of Technology. Gemini1 handoff, independently audited by dot. No Lean artifact or external peer acceptance.

For all d_S,d_T≥7, p=floor((6d_T+6)/5), q=floor((6d_S+6)/5), explicit direct bipartite graph with exactly those deletion maxima and ν=1<τ=2, binary weights for d_S,d_T≥12. Scaling weights by r yields ν=2r for even r, ν=2r−1 for odd r, fractional ν*=2r. Arbitrary SCC substitution preserves the obstruction. The new density-specific construction uses the old Schrijver core, not a first weighted counterexample. Large-minimum-cut weighted counterexamples were already known (Harvey–Király–Lau, 2011). The 12-signature LP barrier is held: its six deletion inequalities need absent signature classes and the excluded-signature argument needs repair. We do not claim that lifting class is optimal.

The source corrects the core: all 15 compatible zero arcs are needed for the stated proof; six alone have τ=1. The independent verifier exhausts all 4094 nontrivial core subsets, finds 127 predecessor-closed, checks all four exact patterns on all actual cuts, and checks 10,000 deletion-degree profiles. Run both scripts, no external dependencies. No new global Woodall resolution.
