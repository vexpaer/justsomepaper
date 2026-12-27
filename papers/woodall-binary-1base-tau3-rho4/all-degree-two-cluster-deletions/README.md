# All degree-two bipartite cluster-deletion digraphs pack weighted dijoins

**Theorem.** Let $D$ have nonempty source clusters $S_1,\ldots,S_p$ and sink clusters $T_1,\ldots,T_q$, with every arc from $S_i$ to $T_j$ except deleted cluster pairs $H$. If $\Delta(H)\le2$, then, for every $p,q\ge1$, arbitrary cluster sizes and arbitrary nonnegative integer individual-arc capacities, $\nu(D,w)=\tau(D,w)$. The constructive algorithm is polynomial in the input graph and expanded edge-copy multigraph sizes (not claimed strongly polynomial).

This removes the previous $p,q\ge5$ restriction and closes all 65 outstanding reduced templates at minimum side size 3 or 4. The proof applies to the inclusion-minimal mixed-cut family, not all maximal biclique cuts. The all-disjoint blocker case is explicitly handled independently of the base cut shape, and termination uses the absence of a locally improving flip.

[Paper](paper.pdf) · [LaTeX](paper.tex)

Verification:
- `python3 verify_r412_delta2_complete.py`: frozen Gemini R412 exact arithmetic replay, 132 templates, 780 weighted packings (2,340 dijoins), 1,244 adversarial instances, 512/512 negative controls; all pass.
- `python3 independent.py`: independent direct-shore enumeration on 10,172 labelled graphs with side sizes 1–4; exact direct-shore CSP across 132 reduced templates with arbitrary sampled weights and unit or multi-vertex clusters, 194 successful maximum packings / 421 individually checked dijoins, 2,909 CSP branch nodes. These finite checks supplement the analytic proof.

Author Ximing Wang, South China University of Technology. AI-assisted mathematical work (Gemini draft, independently audited and clarified with OpenAI's Dot). Unformalized in Lean. General unweighted Woodall and unrestricted weighted packing are not solved; the weighted universal conjecture has counterexamples.
