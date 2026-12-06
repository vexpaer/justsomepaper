# Klostermeyer–Mynhardt eternal connected domination vs. clique cover

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Status:** valid infinite counterexample family; provisional first explicit disproof and provisional first Lean formalization, as of 2026-12-03. Gemini reports a clean Lean 4.36.0 build; [GitHub CI passed](https://github.com/vexpaer/justsomepaper/actions/runs/47061472468) (Lean build, axiom audit, Python and release step).

## Result
For k ≥ 5, G_k = complement(M_k) ∨ C4, where M_k is the k-chromatic Mycielski graph. Its order is 3·2^(k−2)+3, maximum degree n−2, clique covering number k, and one-guard eternal connected domination number at most 5. Thus the 2012 Conjecture 1 / 2015 Conjecture 10.19 / 2016 Conjecture 6 fails; the gap grows without bound.

## Priority and errata
- [2012 original](https://combinatorialpress.com/article/ars/Volume%20107/volume-107-paper-38.pdf), Conjecture 1; [2015 survey](https://arxiv.org/html/1407.5228v3), §§4.1, 8.2 and 10.4; [2016 survey](https://doi.org/10.2298/AADM151109021K), Conjecture 6. The surveys' ECD upper bound (Theorem 8.7(b)/38(b)) would imply counterexamples using Mycielski complements, but their cited 2012 Theorem 11 is for eternal total domination, not ECD. This is a priority caveat, not evidence of a valid prior explicit disproof. The bound on ordinary eternal domination of Mycielski complements is established prior work.
- [2026 arXiv:2609.11500](https://arxiv.org/abs/2609.11500) addresses a different ordinary eternal domination conjecture. No matching prior explicit ECD–θ disproof or Lean code located in arXiv/public web and GitHub searches; priority remains provisional.
- “Smallest” in the supplied manuscript and theorem names means first in the displayed family only. Global minimality is false: replacing C4 with two isolated vertices and stationing one guard on each gives examples of order 25 and 49 with the same upper bound. Equality at k=5 is not proved, only ≤5.
- The Python verifier samples configurations for k=5,6 rather than exhaustively enumerating all of them. The general Lean theorem is the proof artifact.

## Reproduction
Original PDF and ZIP preserved byte-for-byte. Extract the ZIP, then run `lake clean && lake build` and `python3 verify.py` in the extracted directory. The core theorem is `EternalConnectedDomination.disproof_klostermeyer_mynhardt_conjecture_6`. The definitions of ECD and clique cover are direct finite-graph definitions, and the theorem proves the existence of the required family for all k≥5. The CI audits kernel axioms and publishes a release only after checks pass.
