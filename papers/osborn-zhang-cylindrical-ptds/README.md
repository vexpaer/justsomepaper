# Osborn–Zhang 2026 Problem 2.8 — Proper Total Domination in Odd Cylindrical Graphs

**Author:** Ximing Wang.

**Provisional first complete resolution** of Osborn and Zhang's open Problem 2.8, with a broader exact classification and a pure Lean 4 formalization.

## Main theorem

For every odd integer \(n\geq5\) and every integer \(m\geq3\), the cylindrical graph \(C_n\square P_m\) has a proper total dominating set (PTDS) if and only if

\[
m\ne4
\qquad\text{and}\qquad
(n,m)\notin\{(5,6),(5,8)\}.
\]

A set \(S\subseteq V(G)\) is a PTDS when every vertex has at least one neighbour in \(S\), and the number of neighbours in \(S\) differs across every edge.

For odd \(n\geq5\), \(m\geq6\), and \(m\not\equiv3\pmod4\), this resolves Problem 2.8: a PTDS exists exactly when \((n,m)\notin\{(5,6),(5,8)\}\).

## Proof architecture

1. A universal \(P_4\) obstruction uses a column-transition digraph with 972 valid states, 2,156 edges and 378 strongly connected components. Its two nontrivial components have sizes 586 and 10. A rank certificate of maximum 6 and a two-colouring certificate force every closed walk to have even length.
2. A transfer-matrix dynamic program and vertical-reversal meet-in-the-middle argument rule out \(C_5\square P_6\) and \(C_5\square P_8\).
3. Explicit row-mask templates cover base cases. A universal two-row pumping theorem extends them to all larger heights. A universal two-column tail expansion lifts the \(n=9\) constructions to every odd \(n\geq9\).

## Lean and independent verification

The supplied Lean project targets Lean 4.36.0, has no Mathlib dependency, and contains 2,022 lines across the project modules. It formalizes the complete classification, Problem 2.8 specialization, universal \(P_4\) obstruction, finite certificates, and infinite lifting arguments.

The supplied source reports no unfinished proof placeholders, custom axiom declarations or native_decide use. CI runs lake build, prints the axioms of the main theorems, rejects sorryAx, and runs the independent Python verifier.

The zero-dependency Python verifier passed 240 valid \((n,m)\) construction cases for odd \(5\leq n\leq25\), \(3\leq m\leq25\), the 972-state \(P_4\) certificate, and the \(C_5\) transfer-matrix certificates. These finite checks are independent consistency checks; the all-\(n\), all-\(m\) theorem is formalized in Lean.

## Priority

- Mathematical proof: 🟡 provisional first public resolution.
- Lean formalization: 🟡 provisional first public formalization.

The original paper posed Problem 2.8 in January 2026. A later paper by the same authors, published on 27 June 2026, still described a characterization for odd \(n\geq5\) as unknown. Targeted literature and public GitHub searches found no equivalent proof or Lean implementation as of 4 December 2026. Priority remains provisional pending independent external confirmation.

See [PRIORITY.md](PRIORITY.md).

## References

1. S. Osborn and P. Zhang, “From princes on chessboards to proper total domination in graphs,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 129 (2026), 33–48. [DOI: 10.61091/jcmcc129-03](https://doi.org/10.61091/jcmcc129-03). Problem 2.8.
2. S. Osborn and P. Zhang, “Proper Total Domination in Generalized Fans and Wheels,” *Symmetry* 18(7) (2026), 1092, published 27 June 2026. [DOI: 10.3390/sym18071092](https://doi.org/10.3390/sym18071092).

## Files

- [Manuscript PDF](manuscript.pdf)
- [LaTeX source](manuscript.tex)
- [Lean 4.36.0 proof bundle](proof-bundle.zip)
- [Independent Python verifier](verify.py)
- [Lean CI workflow](../../.github/workflows/osborn-zhang-cylindrical-ptds-lean.yml)
