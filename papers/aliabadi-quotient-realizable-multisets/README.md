# Aliabadi Problems 5.5 & 5.6 — quotient-realizable multisets

**Author:** Ximing Wang.

**Priority:** mathematics 🟡 provisional first proof; Lean 🟡 provisional first formalization. See PRIORITY.md.

This package proves the strengthened product-one obstruction left open in Mohsen Aliabadi, *Quotient-realizable multisets in finite groups: Enumeration and product-one obstructions*, *Utilitas Mathematica* **129** (2026), 105–125, [DOI 10.61091/um129-06](https://doi.org/10.61091/um129-06).

## Results and exact scope

### Problem 5.5 — complete affirmative resolution

For every finite nonabelian group \(G\) of order \(n\), there is a multiset
\[
A=\{y^{[n-2]},\,yx,\,yx^{-1}z^{-1}\}
\]
with support size at most three that is product-one orderable but not quotient-realizable. Here \(z=[x,y]\ne1\) and \(xz=zx\). The existence of such \(x,y\) is proved by minimal nonabelian descent and a conjugacy-set counting argument.

The support bound is sharp: the Heisenberg groups \(\mathrm{Heis}_p\), for odd primes \(p\), have no two-valued witness.

### Problem 5.6 — exact classification for nilpotency class at most two

For every finite group \(G\) of class at most two, a two-valued witness exists if and only if
\[
\langle u\rangle\cap\langle[g,u]\rangle\ne\{1\}
\]
for some \(g,u\in G\). Equivalently, there is an \(s\) with \(0<s<\operatorname{ord}(u)\) and \(u^s\in\langle[g,u]\rangle\).

This is a complete answer within the class-2 regime. The classification of Problem 5.6 for arbitrary finite nonabelian groups remains open.

For every odd prime \(p\), \(\mathrm{Heis}_p\) has no two-valued witness. At order 27, \(\mathrm{Heis}_3\) has none, while \(M_{27}=C_9\rtimes C_3\) has one with \(m=3\) and \(\operatorname{ord}(g^{-1}h)=9\).

## Verification

- Lean 4.36.0, no Mathlib dependency; seven original modules, 3,449 lines, 102 theorem/lemma declarations.
- Supplied Gemini report: lake clean/build, 16/16 jobs passed; zero sorry, admit, native_decide, custom axioms, or warnings.
- The four exported master theorems use only propext, Classical.choice, and Quot.sound according to the supplied axiom audit. AxiomAudit.lean is included to reproduce the audit.
- The zero-dependency Python verifier was run during intake and all assertions passed.
- CI rebuilds Lean, audits the four master theorems, runs Python verification, compiles the manuscript, and publishes the versioned release only after all checks pass.

~~~bash
unzip -q source-package.zip -d source
cp AxiomAudit.lean source/lean4/
cp verify_quotient_multisets.py source/
cd source/lean4
lake build
lake env lean AxiomAudit.lean
cd ../..
python3 -Werror::SyntaxWarning verify_quotient_multisets.py
~~~

## Prior work and attribution

Aliabadi's 2026 paper distinguishes the weaker abelianization-only obstruction from the strengthened product-one obstruction: its earlier theorem does not ensure product-one orderability, and Problems 5.5 and 5.6 are posed on p. 123. The earlier *A Nonabelian Twist on Differences of Bijections* ([arXiv:2605.16478](https://arxiv.org/abs/2605.16478)) addresses a weaker problem; it is not an equivalent solution to Problem 5.5. Existing two-valued witnesses for groups containing sufficiently large dihedral subgroups and for dicyclic groups are credited to Aliabadi's source paper.

The repository's other Aliabadi entry, [vertical cancellable fractions](../aliabadi-vertical-cancellations/), concerns a different paper and problem.

## Source-document erratum

The supplied Google Doc proof draft contains an inconsistent fixed-\(m\) formulation of the class-2 criterion. That stronger per-instance statement is false; see ERRATA.md. The TeX manuscript and Lean master theorem use the corrected existential class-2 criterion. The Google Doc should be synchronized before being cited as the canonical proof text.

## Files

- source-package.zip — original package containing Lean sources, TeX, PDF, and Python verifier.
- manuscript.tex — complete mathematical manuscript.
- verify_quotient_multisets.py — exact-arithmetic and finite-group verifier.
- AxiomAudit.lean — exported theorem axiom audit.
- [CI workflow](../../.github/workflows/aliabadi-quotient-realizable-multisets-lean.yml).
- [Versioned release](https://github.com/vexpaer/justsomepaper/releases/tag/aliabadi-quotient-realizable-multisets-v1.0.0).
