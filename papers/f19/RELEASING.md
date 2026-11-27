# F19 release checklist

1. Build the Lean project from this directory: `lake update && lake exe cache get && lake build && lake env lean F19/Algebra.lean`. Check the axiom audit.
2. Build and inspect the manuscript PDF from `paper/manuscript.tex` using two pdflatex passes; commit it before making the tag.
3. Use a paper-specific tag (`f19-v1.0.0`, then `f19-v1.1.0`, etc.). Attach the paper-only ZIP and PDF. The separate pure-state research directory must not be included.
4. Create a separate Zenodo preprint record manually; use `.zenodo.json` for metadata. Future revisions of this paper use New version of that record.
5. Record the DOI in this README and CITATION.cff. Do not describe the phase-invariant result as the full F19 solution.

See [collection publication guidance](../../PUBLICATION.md).
