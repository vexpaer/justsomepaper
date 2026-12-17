# Round 121 — Super edge-magic deficiency of multiple triangles

**Mathematics:** 🟡 provisional first proof of the remaining \(m\equiv0\pmod4\) branch of Figueroa-Centeno–Ichishima–Muntaner-Batle (2005), Conjecture 3.  
**Lean:** 🟡 provisional first public formalization of the new \(m\equiv0\pmod4\) obstruction. General deficiency definitions already exist in Google DeepMind's formal-papers library.

## Main result

For every \(r\ge1\) and \(k\ge0\), \(4rC_3\cup kK_1\) has no super edge-magic total labeling. Hence
\[
\boxed{\mu_s(4rC_3)=+\infty\ne1,}
\]
refuting Conjecture 3 on an infinite family.

The stronger theorem rules out every even \(m\ge2\) and every finite number \(k\) of isolated vertices. Together with prior results, this gives
\[
\mu_s(mC_3)=
\begin{cases}
0,&m\text{ odd},\\
+\infty,&m\text{ even}.
\end{cases}
\]

## Prior results and novelty boundary

The novelty claim is restricted to \(m\equiv0\pmod4\).

- Figueroa-Centeno et al. (2002), Theorem 7 as reproduced in their 2005 paper, establish that \(mC_n\) is super edge-magic exactly when both \(m,n\) are odd. This settles odd \(m\).
- Their 2005 Lemma 3 proves \(\mu_s(G)=+\infty\) when \(G\) is even and has \(q\) edges with \(q/2\) odd. For \(mC_3\), this settles \(m\equiv2\pmod4\).
- Their Conjecture 3 predicts \(\mu_s(mC_3)=1\) in the remaining \(m\equiv0\pmod4\) branch. The new variance-rigidity argument proves \(+\infty\).
- Gallian's 29th-edition Dynamic Survey (2026, §5.2) still lists the general conjecture.

The full \(mC_3\) classification combines those two prior results with the new branch. The explicit odd-\(m\) labeling is an alternative construction, not a new existence theorem.

## Proof mechanism

For each triangle with vertex labels \(a,b,c\),
\[
(a+b)^2+(b+c)^2+(c+a)^2
=a^2+b^2+c^2+(a+b+c)^2.
\]
Summing this identity and applying Lagrange's variance identity decomposes the edge-sum variance into the vertex-label variance plus a nonnegative triangle-sum variance. Consecutive edge sums force the triangle-vertex labels to be consecutive and all triangle sums equal. The resulting parity equation is impossible for even \(m\).

## Lean formalization

- Lean 4.36.0, pure Init, no Mathlib.
- Five substantive modules plus the root aggregator: six Lean source files, 1,514 total lines, 92 declarations.
- No sorry, admit, native_decide, or custom axiom declarations.
- The supplied Gemini report records a successful lake build; repository CI replays the build and audits theorem axiom dependencies.
- The original ZIP is preserved unchanged at source/round121_original_submission.zip. The corrected manuscript and Python verifier are separate.

## Independent Python verification

The corrected verifier checks:
1. All 3,600 partitions of \(\{0,\ldots,11\}\) into four triangle triples: 1,800 in each parity class.
2. The exact variance identity for \(m=2,\ldots,40\).
3. The explicit odd-\(m\) labeling for \(m=1,3,\ldots,401\).
4. SEMT witnesses for \(4C_4\cup K_1\), \(4C_5\cup K_1\), and \(4C_7\cup K_1\).

It returns ALL_PASS. The finite \(4C_3\) enumeration is supplementary; the universal even-\(m\) result is established by the proof and Lean theorem.

## Prior-art and code search

Targeted GitHub searches for even_mC3_no_SEMT, muSInfinite_even_mC3, and mC3_complete_characterization found no exact public Lean formalization. Google DeepMind's PaperLib/Combinatorics/SimpleGraph/EdgeMagic/Deficiency.lean already contains general deficiency definitions and API; those foundations are not claimed as new. Other cycle-union results, including \(2C_4\cup C_n\), do not establish the \(mC_3\) obstruction.

Both priority assessments are provisional because a negative search cannot establish absolute worldwide priority.

## Files

- paper/mC3_super_edge_magic.tex — revised manuscript and prior-work attribution.
- source/round121_original_submission.zip — unchanged original submission.
- verification/verify_mC3_super_edge_magic.py — corrected exhaustive verifier.
- lean/AxiomAudit.lean — theorem axiom audit.
- .github/workflows/mc3-super-edge-magic-deficiency-lean.yml — Lean build, audit, Python, TeX compilation, and CI-gated release.

## References

- R. M. Figueroa-Centeno, R. Ichishima, and F. A. Muntaner-Batle, “On super edge-magic graphs,” Ars Combinatoria 64 (2002), 81–95.
- R. M. Figueroa-Centeno, R. Ichishima, and F. A. Muntaner-Batle, “Some new results on the super edge-magic deficiency of graphs,” JCMCC 55 (2005), 17–31. [Original PDF](https://combinatorialpress.com/article/jcmcc/Volume%20055/vol-055-paper%202.pdf).
- J. A. Gallian, “A Dynamic Survey of Graph Labeling,” 29th edition, EJC (2026), §5.2. [Survey PDF](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf).
