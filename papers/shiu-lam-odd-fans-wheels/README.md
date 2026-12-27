# Shiu–Lam super-edge-graceful conjectures: odd-rim wheels and odd-path fans

## Main result

For the graph families
\[
W_m = K_1 \vee C_m, \qquad F_m = K_1 \vee P_m,
\]
the rim/path parameter is \(m\), so each graph has \(m+1\) vertices. This project resolves the odd-parameter cases \(m=2n+1\): for every \(n\ge1\),
\[
W_{2n+1}\text{ is super-edge-graceful}\iff n\ge2,
\qquad
F_{2n+1}\text{ is super-edge-graceful}\iff n\ge2.
\]

**Terminology:** “odd” means that the wheel rim or fan path has \(2n+1\) vertices. The resulting graphs have even order \(2n+2\); they are not odd-order graphs.

The known obstructions \(W_3=K_4\) and \(F_3=K_1\vee P_3\) are rechecked by finite Lean case analysis. Positive cases are covered by explicit witnesses for \(W_5,W_7\) and \(F_5,F_7,F_9,F_{11}\), followed by uniform closed-form constructions for wheels when \(n\ge4\) and fans when \(n\ge6\).

## Priority assessment

- **Mathematics — 🟡 provisional first proof.** Gallian’s *Dynamic Survey of Graph Labeling*, 29th edition (2026), §7.3, ref. [3527], records the odd rim/path families \(W_{2n+1}\) and \(F_{2n+1}\) as open. Shiu and Lam (2005) established the even rim/path families; their original indexing uses \(F_{r+1}=K_1\vee P_r\) and \(W_{r+1}=K_1\vee C_r\). The present constructions cover odd \(r=2n+1\), the residual family identified as open by Gallian. The finite nonexistence cases \(W_3,F_3\) are prior and are credited.
- **Lean — 🟡 provisional first public formalization.** Targeted exact-name and topic searches of public GitHub code and web-indexed sources found no equivalent Lean development. The supplied package reports a successful Lean 4.36.0 build; this repository CI independently rebuilds it and audits the two main theorems.

## Artifacts

- **paper.tex**: canonical manuscript source. Its abstract explicitly clarifies that “odd” refers to rim/path size, while graph order is even.
- **paper.pdf**: corrected PDF attached to the v1.0.0 GitHub release after CI compiles paper.tex.
- **source.zip.b64**: base64-preserved copy of the original supplied source archive, including the Lean project, Python verifier, original TeX and original PDF. The original archive is retained verbatim for provenance.

Reconstruct and verify the supplied source archive:

    base64 --decode source.zip.b64 > source.zip
    unzip -q source.zip -d source
    cd source
    lake build
    python3 verify_odd_fans_wheels.py

Compile the corrected manuscript with:

    pdflatex -interaction=nonstopmode -halt-on-error paper.tex

## Source and prior-work references

1. J. A. Gallian, [*A Dynamic Survey of Graph Labeling*, 29th edition (2026)](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf), §7.3, ref. [3527].
2. W. C. Shiu and P. C. B. Lam, “Super-edge-graceful labelings of multi-level wheel graphs, fan graphs and actinia graphs,” *Congressus Numerantium* **174** (2005), 49–63. [Author-hosted PDF](https://shiu1958.github.io/PDF/P0540pub.pdf).

Original Drive source folder: [122_ShiuLam_2005_OddFans_OddWheels_SuperEdgeGraceful](https://drive.google.com/drive/folders/1Lcnp3pPoOpgdh2LFOlBy68Cc-IY4y59o).
