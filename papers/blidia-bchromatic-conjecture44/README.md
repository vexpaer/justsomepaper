# All-vertex equality in the b-chromatic vertex-deletion bound

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

Blidia–Ikhlef Eschouf–Maffray, Conjecture 4.4 (2012), [original paper](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p067.pdf), p. 75.

## Priority and scope

- **Not the first disproof:** [ProbXiv, August 17, 2026](https://probxiv.com/problems/b-coloring-of-some-bipartite-graphs) published the same K₂,₃ counterexample. The manuscript supplied December 2, 2026 is preserved unchanged; any implication of first disproof should be read in light of this prior work.
- **Provisional first complete classification:** equality at every vertex occurs in exactly four order-four and eight order-five isomorphism classes, and never at order at least six. See [2009 related single-vertex extremal work](https://www.academia.edu/128070226/Bounds_for_the_b_chromatic_number_of_vertex_deleted_subgraphs_and_the_extremal_graphs), [2013 bounds](https://doi.org/10.1016/j.dam.2011.08.022), and [2022 lower bounds](https://arxiv.org/abs/1904.01600). No earlier equivalent complete classification was located in the searched sources. Full-text access to the 2013 article was limited.
- **Provisional Lean priority:** no earlier corresponding formalization located. Gemini reports a clean Lean 4.36.0 build (12/12), zero sorry and native_decide. Lean proves the counterexamples, order ≥6 exclusion, and necessary order classification. The full 12-class small-order enumeration is checked by Python, not by Lean. Independent Python verification and ZIP CRC checks passed; CI replay pending.

## Files and reproducibility

- [Original manuscript](manuscript.pdf)
- [Original complete source archive](BlidiaBChromatic_Lean4_v4.36.0.zip): Lean modules, toolchain, Lake configuration, LaTeX source, manuscript, and Python verifier.

Unzip the source archive into a clean directory; run `lake build` and `python3 verify.py`. CI audits the core theorem axioms and publishes the release only after both checks pass.
