# Priority audit — Shiu–Lam odd-rim wheels and odd-path fans

**Assessment date:** 2026-12-14  
**Repository disposition:** papers/shiu-lam-odd-fans-wheels/  
**Status:** mathematics 🟡 provisional first proof; Lean 🟡 provisional first public formalization.

## 1. Exact theorem and scope

Use the rim/path-size convention
\[
W_m=K_1\vee C_m,\qquad F_m=K_1\vee P_m.
\]
Thus \(|V(W_m)|=|V(F_m)|=m+1\). The result concerns \(m=2n+1\), so the graphs have even order \(2n+2\). The theorem proved is
\[
\operatorname{SEG}(W_{2n+1})\iff n\ge2,
\qquad
\operatorname{SEG}(F_{2n+1})\iff n\ge2.
\]
The cases \(W_3\) and \(F_3\) are non-SEG exceptions; the new positive result is the uniform classification for all \(n\ge2\).

The source manuscript’s original abstract called these “odd-order” graphs. That phrase was mathematically inaccurate because the definitions have \(2n+2\) vertices. The canonical repository manuscript corrects this to **odd-rim wheels** and **odd-path fans**. The original Drive archive is preserved unchanged.

## 2. Mathematical first-publication review

- Gallian’s *Dynamic Survey of Graph Labeling*, 29th edition (2026), §7.3, ref. [3527], records the odd rim/path families \(W_{2n+1}\) and \(F_{2n+1}\) as open, while recording the corresponding even rim/path families as super-edge-graceful.
- Shiu and Lam (2005), “Super-edge-graceful labelings of multi-level wheel graphs, fan graphs and actinia graphs,” *Congressus Numerantium* 174 (2005), 49–63, is the cited prior work. Their indexing is shifted by one relative to the rim/path-size convention here: they write \(F_{r+1}=K_1\vee P_r\) and \(W_{r+1}=K_1\vee C_r\). Their established even-rim/path cases do not settle the odd parameter \(r=2n+1\).
- Targeted searches for the exact families, theorem phrasing, later graph-labeling literature, and the 2026 Gallian survey found no earlier general proof of the odd rim/path cases. The mathematical priority claim is therefore **provisional first proof**, not a claim that the known \(W_3,F_3\) obstructions are new.

Primary references:
- [Gallian, Dynamic Survey DS6, 29th ed. (2026), §7.3](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf).
- [Shiu–Lam (2005), author-hosted PDF](https://shiu1958.github.io/PDF/P0540pub.pdf).

## 3. Lean first-formalization review

- The supplied archive contains 9 Lean source files (2,549 source lines), Lean 4.36.0, an Init-only package, and the two top-level characterizations ShiuLam.shiu_lam_odd_wheels_resolution and ShiuLam.shiu_lam_odd_fans_resolution.
- A source scan found no sorry, admit, axiom, or native_decide tokens. The source README reports a successful full Lean build; under the project’s intake rule, that report is accepted without a separate local compilation.
- Exact-name searches for IsSuperEdgeGracefulWheel, shiu_lam_odd_wheels_resolution, and the SEG wheel/fan terminology found no equivalent public Lean implementation. This is recorded as **provisional first public formalization**.
- The new GitHub Actions workflow rebuilds the archive, runs the Python verifier, and audits the axioms of both main theorems. The release is created only after that CI job passes.

## 4. Verification scope

The supplied Python verifier reports ALL_PASS for its finite checks through \(1\le n\le500\), including the explicit base witnesses and uniform wheel/fan constructions. The Lean formalization proves the general label-set and vertex-sum claims, the finite base cases, and the two iff characterizations. The corrected TeX compiles with pdfLaTeX.
