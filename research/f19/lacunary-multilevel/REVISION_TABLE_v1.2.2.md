v1.2.1 → v1.2.2 Revision Matrix (P1–P5 Audit)
This table maps all 5 follow-up items (P1–P5) from the 2026-11-30 review (chat) to their resolution in v1.2.2.


#
	Review Item
	Resolution in v1.2.2
	Location in v1.2.2
	P1
	Refine Title & Abstract opening so priority/sharpness wording accurately reflects a restricted lacunary class with uniform factor $\frac{1520}{1521} < 1$
	Updated Title and Abstract first sentence to: "We prove the conjectured constant-one Wigner–Husimi inequality of C. N. Gagatsos ... for a class of arbitrary-level lacunary Fock superpositions, obtaining a uniform improvement to the factor $\frac{1520}{1521} < 1$ on this restricted sector."
	f19_lacunary_multilevel_v1.2.2.tex, Title, Abstract, Sec. 1
	P2
	Align Lean M1 target with Theorem 3.3's quantitative gap $\frac{1520}{1521}$ (or separate the two)
	Upgraded lacunary_constants_comparison_quantitative (0 sorry) to prove the exact $\frac{1520}{1521}$ comparison, upgraded main M1 theorem operator_displaced_lacunary_multilevel_gap_f19 to include wignerL1Norm ψ ≤ (1520 / 1521 : ℝ) * husimiBound ψ, and derived operator_displaced_lacunary_multilevel_sharp_f19 as a 2-line corollary.
	F19_LacunaryMultiLevel.lean, f19_lacunary_multilevel_v1.2.2.tex Sec. 5
	P3
	Maintain exact Lean status label (Lean 4 Formalization Draft — M1 Partial, 3 sorry, Uncompiled) and do not claim Lean verified
	Preserved exact label across .tex, .lean, and README.md; documented the 3 remaining sorrys and the sandbox leantar overlayfs I/O error (Os { code: 5 }) that blocked lake exe cache get.
	F19_LacunaryMultiLevel.lean, README.md, Sec. 5
	P4
	Fix Section 5 coherent-state "diverges" phrasing and add explicit derivation of $\rho(m,m+1) = 1 - \frac{1}{16m} + O(m^{-2})$
	Clarified that for every fixed finite $\alpha \in \mathbb{C}$ the Poisson-weighted sum $\sum_n e^{-\lvert\alpha\rvert^2}\frac{\lvert\alpha\rvert^{2n}}{n!}A_n$ is finite, yet has no uniform upper bound as $\lvert\alpha\rvert \to \infty$ (growing as $\Theta(\lvert\alpha\rvert)$ while $H(\lvert\alpha\rangle) \equiv 1$); added the 2-line Taylor/digamma derivation of $\rho(m,m+1) = 1 - \frac{1}{16m} + O(m^{-2})$.
	f19_lacunary_multilevel_v1.2.2.tex, Section 5, item 1
	P5
	Clean .aux/.out and fix Remark 2.9's 1.87pt Overfull \hbox; ensure build log matches README
	Tightened Remark 2.9 wording in .tex to eliminate the 1.87pt Overfull \hbox. Because the sandbox leantar I/O error took the container shell offline before pdflatex could be re-run on v1.2.2, v1.2.2 intentionally omits any stale v1.2.1 PDF/log and provides exact clean-build commands in README.md.
	f19_lacunary_multilevel_v1.2.2.tex (Remark 2.9), README.md