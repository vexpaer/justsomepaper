# Valencia Porras Conjecture 55: alcoved hypersimplex dual graphs

**Author:** Ximing Wang.

AI-assisted research note, 2026-12-02. **Priority: provisional first publicly checkable mathematical disproof and Lean formalization of its combinatorial counterexample.** Original: Jerónimo Valencia Porras, *A Combinatorial Proof of an Identity Involving Eulerian Numbers*, EJC 33(1) (2026), #P1.52, https://doi.org/10.37236/14377; arXiv: https://arxiv.org/html/2410.01179 (Conjecture 3.38 in v3; Conjecture 55 in the journal).

## Results

- Disproof for (i,d)=(3,5), every r≥2: seven interior hyperplanes form a K7 conflict clique, but there are only six boundary types. A repeated type forces two cross-copy edges incident to an internal degree-five vertex, yielding degree ≥7 rather than the true maximum ≤6.
- Manuscript also proposes universal canonical gluing via vertex color Σ(t+1)x_t mod (d+1), and positive cases i∈{1,2,d−1,d}.
- Lean archive includes a pure Lean 4 v4.36.0 project. Gemini reports lake build passed (12 jobs, zero errors/warnings, zero sorry, no native_decide); not independently recompiled during intake, per intake policy. The core theorem `HypersimplexDualGraph.theorem_3_conjecture_55_false` rules out an injective adjacency-preserving map in the explicit alcove model under the stated boundary-preservation hypothesis. Universal gluing declarations are component adjacency/injectivity lemmas; do not assert that the source contains a standalone end-to-end graph-isomorphism equivalence or formal coverage of geometric triangulation without a separate audit.
- Intake independently executed the original Python script; all checks passed, including all 21 conflict pairs and every boundary type for r=2,3,4.
- Searches of the original paper, arXiv, indexed public literature, and connected GitHub code/issue search found no earlier same-target proof or formalization. This is provisional priority, not a guarantee of global priority; earlier alcoved triangulation and balanced coloring literature is background.

## Artifacts

Original PDF, TeX, Lean ZIP and Python script preserved unchanged. Unzip `HypersimplexDualGraph_Lean4.zip`, enter the extracted directory, and run `lake build`. Run `python3 verify_hypersimplex_dual_graph.py` for finite verification. CI builds the original Lean archive and audits the named declarations before publication.

AI assistance: Gemini developed the submitted proof, Lean source, and Python verification. Intake review and repository packaging assisted by ChatGPT.
