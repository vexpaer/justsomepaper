# Priority and scope audit — 2026-12-24

- Bilu–Linial (2004/2006) originally proposed the two-sided signing bound. General counterexamples: [Xu](https://arxiv.org/abs/2609.15591), [Beiruty](https://arxiv.org/abs/2611.37383), [Song](https://hexagonmath.org/pdf/2612.01064v1). Song Section 8 Problem 4 specifically leaves Ramanujan base graphs open. This paper settles only the generalized Petersen subfamily.
- The bipartite existence assertion follows from Marcus–Spielman–Srivastava (2015). The unsigned 2-by-2 Fourier reduction is standard (e.g. [generalized group–subgroup pair graphs](https://doi.org/10.1007/978-981-15-5191-8_14), k=2 Ramanujan threshold n≤23). Do not claim these known results as new.
- Targeted searches for generalized Petersen Ramanujan classification and signed spectral norm, including Bilu–Linial and signed circulant work, found no earlier identical construction + full exact census. This is provisional scope-specific novelty, not an exhaustive search or external editorial validation. The original Gemini2 claim of infinitely many Ramanujan generalized Petersen graphs was false and removed; the current analytic bound n<256 and all-parameter certificate close the actual finite Ramanujan family. The exact even-even signing theorem applies to infinitely many GP graphs, not infinitely many Ramanujan ones.
- No Lean, no priority claim on already-known prism/bipartite results or the general problem. Gemini2 G2-05 Round 2 source W. manuscript; new independent Dot derivation via anticommutation, 16,129 parameter pair checks and strict PD certificates covers all 460.

## R3 scope and priority
Targeted searches for signed cubic modular-group Cayley/Schreier norm, √7 signings and Bilu–Linial work found no identical canonical bound plus sharp universal formula. The proof is an elementary operator-norm identity, not a resolution of general signings. Actual R3 manuscript hash and script hash matched the corrected handoff. Independent exact group-action reconstruction verifies nine presentations and polynomial root counts for unsigned A4/S4/A5/PSL7, correcting the original S4 classification (bipartite Ramanujan excludes ±3) and removing any unwarranted all-prime non-Ramanujan claim. No Lean; provisional local originality.


December 25–26: [Irregular ordinary line graphs and Krausz-three maximum degree](irregular-line-graphs-and-krausz-three/PRIORITY.md). R9 independently strengthened: all finite simple ordinary line graphs of maximum degree Δ≥2 admit signing norm≤2√(Δ−1), without root regularity; every finite simple graph of Krausz dimension ≤3 and Δ≥58 also admits this bound without minimum or uniform clique sizes. Exact optimum signed K11 norm √13; local norm-sum method obstruction only. Paley and Cullinan–Hajir explicit interval credited, unrestricted counterexample literature distinguished. Exact 13,949 triples, 33,866 small-clique matrices and 200 irregular root PSD certificates pass; nonuniform and low-degree constructions are new scope (difficulty and originality +1 each, E/79). No unrestricted Bilu–Linial or Lean.


## December 26 — Cyclic Latin-square signing theorem

Independent R11 reconstruction: every cyclic Latin-square graph of order r≥2 admits a signing of norm≤2√(3r−4), with unsigned Ramanujan range r≤16. Eight missing orders filled by exact integer PSD, K4 direct, plus three concrete cyclic Steiner block graphs; twelve exact witness matrices, repaired rational LDL and exact unsigned spectra, 1,458 length-four walk controls. Standard incidence Gram credited, mixed-clique moment corrected to odd incidence rather than all mixed walks. Not all Latin squares or general Bilu–Linial; no Lean. E/79 retained.

[PDF](cyclic-latin-square-all-orders/paper.pdf) · [TeX](cyclic-latin-square-all-orders/paper.tex) · [Scope and priority](cyclic-latin-square-all-orders/PRIORITY.md) · [Verification](cyclic-latin-square-all-orders/)

## Ramanujan Kneser k≥3 (R21) — December 27, 2026

See [scope and references](ramanujan-kneser-k3/PRIORITY.md) and [manuscript](ramanujan-kneser-k3/paper.pdf). K(8,3) explicit norm<5<6, 56 exact positive Bareiss minors, 2352 classification controls. Combined previous families closes ordinary Ramanujan Kneser bases k≥2, not general Bilu–Linial. Local P/46; parent E/88 retained. Prior symplectic construction credited. Priority remains provisional, scoped to the explicitly proved results.

December 30: [Uniform alternating-extension tower](symplectic-polar-power-two-tower/PRIORITY.md) distinguishes the R6 G1-02 base, prior sufficiently-large-field caterpillar theorem, and arXiv:2512.16653 quotient signing. No general novelty claim.

December 31: [All odd-order W(3,q)](symplectic-polar-all-odd-q/PRIORITY.md), remaining q≡3 mod 4 via Hermitian trace masks and Paley blocks. Provisional scope-specific novelty, not general Bilu–Linial.

December 31: [Strict signings of W(5,q) and the 3·2^a polar tower](symplectic-polar-3x2a-tower/PRIORITY.md). The prior W(3,q) and power-of-two towers are credited, as are classical Paley identities, Bilu–Linial and Katz (An Estimate for Character Sums, JAMS 2 (1989), 197–200, Thm. 1 or 2: https://web.math.princeton.edu/~nmk/old/estcharsums.pdf). The claimed extension is the stated W(5,q) and 3·2^a tower only; targeted checks found no identical construction, not an exhaustive priority claim.

December 31: [Polynomial-threshold odd-u symplectic polar towers](symplectic-polar-odd-u-duality/PRIORITY.md). Credits the preceding W(3,q), W(5,q), 2^a and 3·2^a towers, and Katz (JAMS 2 (1989), 197–200, https://web.math.princeton.edu/~nmk/old/estcharsums.pdf). Claimed refinement is the specified polynomial thresholds and interpolation, not general Bilu–Linial. Targeted priority screening is provisional.

December 31: [Orthogonal Q(4,q) Paley–conference signings (Rev4)](orthogonal-polar-q4q-paley-conference/PRIORITY.md). Classical Paley identities, Weil representation pinching, Deligne Weil II, prior R6 derivation, and existing symplectic W(3,q) signings are credited. Orthogonal Q(4,q) is treated on its own specified signing, not conflated with the symplectic dual. Targeted priority screening is provisional.

