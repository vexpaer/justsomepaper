# Resolution of Four Open Problems on Finitely Generated AD-Rings

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

By Ximing Wang (with AI assistance). Provisional original result; see [priority and scope review](PRIORITY.md).

Source: Bousso, Diompy, Diatta and El Moussaouy, *Utilitas Mathematica* 129 (2026), 251–264, [DOI](https://doi.org/10.61091/um129-13).

For any field K, take the upper triangular ring with diagonals K and K[x] and off-diagonal bimodule the direct sum of K[x]/(x^(d+1)). The left regular module is SSH but not SH, while every finitely generated right module is SH. The opposite ring provides asymmetry and a cyclic SH-but-not-SSH module. The construction disproves triangular preservation and also non-symmetric trivial-extension preservation.

## Artifacts

The [original complete ZIP](Bousso_AD_Rings_Complete.zip) includes manuscript PDF and TeX, Python verification, and a self-contained Lean 4.36.0 project in lean4/. Gemini reports 14/14 jobs passed, 0 sorry, 0 custom axioms. Extract and run lake build in lean4/. CI and release are configured below.

[Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/bousso-ad-rings-lean.yml) · [CI-gated release](https://github.com/vexpaer/justsomepaper/releases/tag/bousso-ad-rings-v1.0.0).
